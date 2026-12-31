import RfcFormTcpSettle.Form
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.GeneralTake.Decode
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.RowBefore
import TcpLayer.Top.Join.RowTakenText

/-! # What a segment that IP hands up makes of the row of its connection

`rowArrival`: IP hands TCP an acknowledgment without options for the connection of an open row. The row after the call is the
row that `RowTaken` gives for the segment as the RFC decoder reads it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup TcpLayerTopInv
open TcpLayerFlow (OneConnection)
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)
open TcpTop (Enters arrivedFor)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A segment without an option area is read in one way. -/
theorem decode_plain {net : Network} {bs : Bytes} {seg : Segment} (accept : Received net bs (.accept seg))
    (plain : optionArea bs = []) :
    TcpProtoSpec.decode net bs = .ok seg ∧ seg.header.dataOffset = 5 ∧ seg.options = [] := by
  obtain ⟨long, short, low, high, good, header, data, options⟩ := accept
  rw [plain] at options
  obtain ⟨_, _, _⟩ := seg
  dsimp only at header data options
  cases options
  subst header data
  refine ⟨(TcpProtoSpec.Wire.decode_ok_iff ..).mpr ⟨long, short, low, high, good, [], by rw [plain, parseOptions], rfl⟩,
    ?_, rfl⟩
  have none_ := congrArg List.length plain
  have offset : headerLen bs = 4 * (parseHeader bs).dataOffset := rfl
  rw [optionArea, List.length_take, List.length_drop, offset, fixedHeaderLen, List.length_nil] at none_
  change (parseHeader bs).dataOffset = 5
  omega

variable (mem) in
/-- What the segment `seg`, in the octets `octets`, makes of the row `row`. -/
structure RowArrival (row : conn.Conn Bf Rn) (octets : Bytes) (seg : Segment)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (next : conn.Conn Bf Rn) : Prop where
  taken : RowTaken mem net bytes syns decoded row next
  matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port
  octets : octets = TcpSegmentRfc.tb bytes.val
  dec : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg
  made : arrive.seg_of decoded (Slice.len bytes) = ok sg
  read : ReadBare decoded sg seg bytes
  enters : syn_ignored sg.flags syns net = ok false

theorem rowArrival (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {b a}
    (run : (tcpTakes mem).arrive s now b = ok (a, s')) {src dst : Address} {x : SegmentIn}
    (reads : ∀ done, tcpReadingWithSettle.below done (.record b) = .host (.segment src dst x))
    {netR : Network} (over : network (arrivedFor src dst x.bytes) = some netR) {seg : Segment}
    (accept : Received netR x.bytes (.accept seg)) (plain : optionArea x.bytes = [])
    (ack : seg.header.flags.ack = true) (enters : Enters src x)
    (one : ∀ net sp dp, OneConnection mem s.rows net sp dp) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.incarnation.state)
    (pair : endsToPair row.incarnation.ends = arrivedFor src dst x.bytes)
    (timed : TcpLayerRowTimers.Timed (bufLaw laws) row) (open_ : row.incarnation.state ≠ .TimeWait) :
    ∃ net bytes syns decoded sg next, SlotSome mem s' i next ∧
      RowArrival mem row x.bytes seg net bytes syns decoded sg next := by
  match b with
  | .ProbeDue _ _ | .Upward (.Error _ _) => cases reads []
  | .Upward (.Transport proto dg) =>
    obtain ⟨srcA, dstA, net, bytes, syns, ce, x', addresses, netOf_, datagram, synsOf, ceOf, octets, -, group, valid,
      nets, below, -, -⟩ := arrive_transport_setup mem proto dg []
    obtain ⟨rfl, rfl, rfl⟩ : tcpToAddr srcA = src ∧ tcpToAddr dstA = dst ∧ x' = x := by
      have same := below.symm.trans (reads [])
      simpa using same
    have header := accept.2.2.2.2.2.1
    obtain ⟨arrives, notSyn⟩ := Bool.or_eq_false_iff.mp (enters (Arriving.mk _ (tcpToAddr dstA) x' seg).arrival header
      rfl rfl (.inr rfl))
    obtain rfl := Option.some.inj ((nets _ _).symm.trans over)
    have accept' : Received (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) (.accept seg) := by
      have := received_swap _ _ _ accept
      rw [octets] at this
      cases net <;> exact this
    obtain ⟨dec, five, none_⟩ := decode_plain accept' (by rw [octets] at plain; exact plain)
    obtain ⟨decoded, decode, -⟩ := TcpLayerGeneralTake.decode_received_accepts net bytes dec
    obtain ⟨sg, made, -⟩ := TcpEffect.seg_of_exists decoded (Slice.len bytes)
      (Slice.len_val _ ▸ (TcpLayerTopDataTake.decode_received_ok_bounds net bytes _ decode).2.2.2.1)
    have read := read_bare dec five none_ decode made
    have matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port :=
      (matchesPeerConn_iff_endsToPair row srcA dstA net _ _ netOf_).mpr ⟨four, by
        rw [← read.source, ← read.destination, header]; exact pair⟩
    have past : row.incarnation.state ≠ .Listen := fun is => by rw [is] at four; exact four
    -- The segment at a row for its connection.
    have takes {t : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
        (run : Tcp.arrive_ready mem t now (.Upward (.Transport proto dg)) = ok (a, s')) (slot : SlotSome mem t i row)
        (one : ∀ net sp dp, OneConnection mem t.rows net sp dp)
        (matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port)
        (timed : TcpLayerRowTimers.Timed (bufLaw laws) row)
        (past : row.incarnation.state ≠ .Listen) (open_ : row.incarnation.state ≠ .TimeWait) :
        ∃ next, SlotSome mem s' i next ∧ RowTaken mem net bytes syns decoded row next := by
      rw [TcpLayerTopCloseArriveUntaken.arrive_unicast_mtu_eq mem t now proto dg addresses netOf_ datagram synsOf ceOf
        (group ▸ arrives)] at run
      obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      refine row_taken laws decode (one _ _ _) slot matched (fun _ _ tick => ?_) take
      rcases TcpLayerRowTimers.ticked (runsLaw laws) timed tick with is | ⟨-, kept⟩
      · rw [is]; exact ⟨nofun, nofun⟩
      · exact kept.state ▸ ⟨past, open_⟩
    -- The timers of its row before it, when the segment may confirm a cookie.
    have before {bytes' ready t} (may : TcpEffect.MayOpen mem s (.Upward (.Transport proto dg)) dg.endpoints bytes')
        (run : Tcp.resets_before_answer mem s now dg.endpoints bytes' = ok (ready, t)) :
        Before mem t i row ready := by
      obtain ⟨_, _, ⟨⟩, -, datagram', -⟩ := may
      cases Library.ok_inj (datagram.symm.trans datagram')
      have long : fixedHeaderLen ≤ bytes.length := by simpa [TcpSegmentRfc.tb] using accept'.1
      obtain ⟨_, asks, opens⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
      obtain rfl := Bool.eq_false_iff.mpr fun yes => by
        have := (opens.mp yes).2.2.2
        rw [← octets, ← header, ack] at this
        cases this
      obtain ⟨_, _, ports, source, destination⟩ := TcpLayerTopHandshakeSpecs.portsOf_spec (bytes := bytes)
        (by simp only [fixedHeaderLen] at long; omega)
      obtain ⟨_, _, addresses', network, -⟩ := TcpEffect.typed_network dg
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (addresses.symm.trans addresses')
      exact row_before laws run asks long ports one slot ((matchesPeerConn_iff_endsToPair row srcA dstA _ _ _ network).mpr
        ⟨four, by rw [source, destination, ← octets]; exact pair⟩) timed past
    obtain ⟨next, there, taken⟩ : ∃ next, SlotSome mem s' i next ∧ RowTaken mem net bytes syns decoded row next := by
      cases TcpEffect.arrives_of_takes run with
      | plain run => exact takes run slot one matched timed past open_
      | after may first run =>
        obtain ⟨_, _, ⟨⟩, rfl, -⟩ := id may
        obtain ⟨_, c, tick, ⟨gone, _, there, held⟩ | ⟨live, -, there, one⟩⟩ := before may first
        · obtain ⟨next, last, kept⟩ := (ArriveSteps.arrive_ready laws .holders nofun (RowsKept.refl _) run).forth i _ there
          have held := (held.mono fun _ => False.elim).trans kept
          exact ⟨next, last, .closed (held.closed gone) fun none_ => held.drained gone
            ((TcpLayerRowTimers.ticked_leaves tick).empty none_)⟩
        · obtain ⟨timed, kept⟩ := (TcpLayerRowTimers.ticked (runsLaw laws) timed tick).resolve_left live
          obtain ⟨next, last, taken⟩ := takes run there one (matched.of_ends kept.state
            (congrArg (·.1) (TcpLayerRowTimers.ticked_leaves tick).rest)) timed (kept.state ▸ past) (kept.state ▸ open_)
          exact ⟨next, last, .again tick live taken⟩
      | left may first =>
        obtain ⟨_, _, ⟨⟩, rfl, -⟩ := id may
        obtain ⟨_, c, tick, ⟨gone, next, there, held⟩ | ⟨-, ⟨⟩, -⟩⟩ := before may first
        exact ⟨next, there, .closed (held.closed gone) fun none_ => held.drained gone
          ((TcpLayerRowTimers.ticked_leaves tick).empty none_)⟩
    refine ⟨net, bytes, syns, decoded, sg, next, there, taken, matched, octets, dec, made, read, ?_⟩
    obtain ⟨_, same, ignored⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg read.flags
    obtain rfl := Library.ok_inj (same.symm.trans synsOf)
    change (_ && (x'.facts.broadcastDestination || !x'.facts.sourceValid || unspecifiedSource (tcpToAddr srcA))) = _
      at notSyn
    rw [group, valid, ← netOf_source_of_network netOf_] at notSyn
    rw [ignored]
    cases net <;> exact congrArg ok notSyn

end TcpLayerTopJoin
