import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): a segment for a SYN-RECEIVED row when the reset ring is full

RFC 9293 §3.10.7.4 (fifth check, SYN-RECEIVED): an unacceptable ACK is
answered with a reset. When the host's reset ring is full and the row would
owe one (`Tcp.row_would_owe_reset`), `Tcp.take_general` leaves the segment
`Untaken` (`SynRecvFront.take_spec`): only the clock steps and the row's clock
moves to it. `ArriveObl`'s second disjunct holds: the host owes resets
(`OwesPrepare`), the segment is one only the control path reads
(by the selected row and parsed flags), and the log gains a clock tick.

* `row_would_owe_reset_now_spec`: `row_would_owe_reset` reads the row's
  state, flags and send positions, not its clock.
* `synRecv_arm_untaken`: the arm.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmOtherUntaken

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.row_would_owe_reset` is the same on two hosts whose slot `at_` holds
the same non-`SYN-SENT` row but for its clock. -/
theorem row_would_owe_reset_now_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) (at_ : Usize) (sg : arrive.Seg) (row : conn.Conn Bf Rn) (n : U64)
    (notSynSent : row.incarnation.state ≠ .SynSent)
    (h1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (h2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some { row with now := n })) :
    Tcp.row_would_owe_reset mem s' at_ sg = Tcp.row_would_owe_reset mem s at_ sg :=
  TcpLayerRowWouldOweReset.eq_of_incarnation mem sg h2 h1 notSynSent rfl

/-- Read the selected SYN-RECEIVED slot's native reset precheck. -/
theorem synRecv_row_would_owe_reset_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (sg : arrive.Seg)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (state : row.incarnation.state = .SynReceived)
    (bound : row.incarnation.send.una.val < 2 ^ 62) :
    ∃ b, Tcp.row_would_owe_reset mem s at_ sg = ok b ∧
      (b = true → (Flags.ofNat sg.flags.val).rst = false ∧
        (Flags.ofNat sg.flags.val).ack = true) := by
  have readRst := TcpLayerArrive.has_rst sg.flags
  have readAck := TcpLayerArrive.has_ack sg.flags
  cases rst : (Flags.ofNat sg.flags.val).rst
  · rw [rst] at readRst
    cases ack : (Flags.ofNat sg.flags.val).ack
    · rw [ack] at readAck
      exact ⟨false, TcpLayerRowWouldOweReset.of_run mem (.synReceivedNoAck read readRst state readAck),
        fun h => nomatch h⟩
    · rw [ack] at readAck
      obtain ⟨lifted, liftRun, _⟩ :=
        TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.incarnation.send.una sg.ack bound)
      obtain ⟨low, lowRun, _⟩ :=
        TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec row.incarnation.send.una row.incarnation.send.max_window)
      exact ⟨_, TcpLayerRowWouldOweReset.of_run mem (.synReceived read readRst state readAck liftRun lowRun),
        fun _ => ⟨rfl, rfl⟩⟩
  · rw [rst] at readRst
    exact ⟨false, TcpLayerRowWouldOweReset.of_run mem (.reset read readRst), fun h => nomatch h⟩

/-- A segment for a SYN-RECEIVED row that would owe a reset while the reset
ring is full: `Untaken`, and `ArriveObl` by its second disjunct. -/
theorem synRecv_arm_untaken_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed))
    (hwould : Tcp.row_would_owe_reset mem s2 at_ sg = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key cookieKey deviceMtu s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  -- The take leaves the segment `Untaken` with host `s2`.
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  obtain ⟨sfT, htk, hobsT⟩ := (F.take_spec hsr true present ecr hmarks (fun _ => hwould)).1 ⟨hfull, rfl⟩
  have harr := htake_arr .Untaken sfT htk
  -- The host owes resets.
  have hlen_eq : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
    have hv := congrArg UScalar.val hfull
    rw [Slice.len_val, F.owed_len, F.owed] at hv
    exact hv
  have howes_prep : (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) :=
    hprep (by rw [hlen_eq]; exact hRel.clock_inv.owed_cap_pos)
  -- Only the control path reads the segment.
  have hwould_s : Tcp.row_would_owe_reset mem s at_ sg = ok true := by
    rw [← row_would_owe_reset_now_spec mem s s2 at_ sg row eff
      (by change row.state ≠ .SynSent; rw [hsr]; exact conn.State.noConfusion) hrow_at F.at2]
    exact hwould
  have hctrl : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    obtain ⟨cs, reads, rows, _, _⟩ := hRel.witness
    have fourTuple : HasFourTuple row.state := by rw [hsr]; trivial
    obtain ⟨inc, last, rowMatches, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot fourTuple
    have current := TcpLayerTopHandshakeArriveDispatch.current_of_active_row reads last rowMatches
    have pair : (arrOf srcA dstA segIn seg).pair = inc.pair :=
      F.pair_eq.trans (rowMatches.pair_eq fourTuple)
    have bound : row.incarnation.send.una.val < 2 ^ 62 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have connected := (rows.slot_wf at_ row hslot).connected
      obtain ⟨_, _, unaNext, nextMax, maxLimit, _⟩ := connected fourTuple
      rw [← limit]
      exact unaNext.trans_lt (nextMax.trans_lt maxLimit)
    obtain ⟨b, run, flags⟩ := synRecv_row_would_owe_reset_spec mem s at_ row sg hrow_at hsr bound
    rw [hwould_s] at run
    obtain rfl := ok_inj run
    obtain ⟨noRst, hasAck⟩ := flags rfl
    have parsed : parseHeader segIn.bytes = seg.header := by
      rw [hbytes_eq]
      exact hrec_raw.2.2.2.2.2.1.symm
    have decodeFlags : seg.header.flags = Flags.ofNat sg.flags.val := by rw [hseg_hdr, F.sg_fields.2.2.1]
    have localAddr : inc.pair.localSocket.address = tcpToAddr dstA := by rw [← pair]; rfl
    have remoteAddr : inc.pair.remoteSocket.address = tcpToAddr srcA := by rw [← pair]; rfl
    have localPort : inc.pair.localSocket.port = (parseHeader segIn.bytes).dstPort := by rw [← pair, parsed]; rfl
    have remotePort : inc.pair.remoteSocket.port = (parseHeader segIn.bytes).srcPort := by rw [← pair, parsed]; rfl
    have phaseEq : phase inc.agreed inc.proto = .synReceived := by
      rw [rowMatches.phase_eq, rowPhase, hsr]
    exact ⟨cs, reads, Or.inr (Or.inr
      ⟨by rw [parsed, decodeFlags]; exact noRst, _, rowMatches.in_names, inc, inc.log, current, rowMatches.not_ended,
        localAddr, remoteAddr, localPort, remotePort,
        Or.inl ⟨Or.inr (Or.inl phaseEq), by rw [parsed, decodeFlags]; exact hasAck⟩⟩)⟩
  -- The log gains a clock tick; the host is `s` at clock `eff` with the row's clock moved.
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let ev : CallsEv Msg := .clockTick t
  have heff : eff.val = max s.clock.val (callTime now) := by rw [F.eff_eq, Nat.max_comm]
  obtain ⟨hRel1, hAt, hOT, reads1, rows1, nb1, due1⟩ := TcpLayerTopHandshakeSpecs.step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff ev hRel heff
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := eff } s2 at_
      { row with now := eff } :=
    { clock := F.clock2, owed := F.owed, owed_start := F.owed_start, owed_len := F.owed_len,
      key_eq := F.key_eq, generation := F.generation, turn := F.turn, deferred_mask := F.deferred_mask,
      deferred_at := F.deferred_at, count := F.count2, other := F.other2, at_row := F.at2,
      cookies := F.cookies2, cookie_ack_mtu := F.cookie_ack_mtu2, device_mtu := F.device_mtu2 }
  obtain ⟨hRel2, rows2, nb2, due2⟩ := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with
    hRel1 reads1 rows1 nb1 due1 hslot hup F.reports_owed F.advice_owed hle (Nat.le_refl _)
  exact ⟨.Done, sfT, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev],
    TcpLayerFlow.rowBumpAt_of_flowsObs hobsT
      ⟨hRel2, reads1, rows2, nb2, due2, F.count2, at_, row, eff, hslot, hle, F.other2, F.at2⟩,
    hAt, hOT⟩⟩


theorem synRecv_arm_untaken {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed))
    (hwould : Tcp.row_would_owe_reset mem s2 at_ sg = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (synRecv_arm_untaken_with F hRel hslot hsr hprep hfull hwould hrec_raw hseg_hdr hbytes_eq
      hbelow_eq htake_arr hreads hrows hnb hdue)

#print axioms synRecv_arm_untaken_with
#print axioms synRecv_arm_untaken

end TcpLayerTopHandshakeSynRecvArmOtherUntaken
