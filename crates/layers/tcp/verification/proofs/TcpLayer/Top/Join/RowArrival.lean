import RfcFormTcpSettle.Form
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.GeneralTake.Decode
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.RowTakenText

/-! # What a segment that IP hands up makes of the row of its connection

`rowArrival`: IP hands TCP an acknowledgment without options for the connection of an open row. The row after the call is the
row that `RowTaken` gives for the segment as the RFC decoder reads it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup TcpLayerTopInv
open TcpLayerFlow (OneConnection)
open TcpLayerTickRowForTake (TickRun)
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
    (other : ∀ now ticked, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now ticked →
      ticked.incarnation.state ≠ .Listen ∧ ticked.incarnation.state ≠ .TimeWait) :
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
    rw [TcpLayerTopHandshakeSpecs.arrive_of_ack datagram (by rw [← ack, header, octets]),
      TcpLayerTopCloseArriveUntaken.arrive_unicast_mtu_eq mem s now proto dg addresses netOf_
      datagram synsOf ceOf (group ▸ arrives)] at run
    obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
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
    obtain ⟨next, there, taken⟩ := row_taken laws decode (one _ _ _) slot matched other take
    refine ⟨net, bytes, syns, decoded, sg, next, there, taken, matched, octets, dec, made, read, ?_⟩
    obtain ⟨_, same, ignored⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg read.flags
    obtain rfl := Library.ok_inj (same.symm.trans synsOf)
    change (_ && (x'.facts.broadcastDestination || !x'.facts.sourceValid || unspecifiedSource (tcpToAddr srcA))) = _
      at notSyn
    rw [group, valid, ← netOf_source_of_network netOf_] at notSyn
    rw [ignored]
    cases net <;> exact congrArg ok notSyn

end TcpLayerTopJoin
