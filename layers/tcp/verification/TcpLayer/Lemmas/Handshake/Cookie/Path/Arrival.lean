import TcpLayer.Lemmas.Handshake.Cookie.Path.OpenNone
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Effect.Tcp.RowWouldOweReset

/-!
# The arrival `take_general` runs on the seated row

After `open_cookie_listener` seats the connection, `take_general` gives the
confirmation to the seated row in the same call (`TcpLayerCookieTake.take_general_seated_spec`):
the reset gate `row_would_owe_reset` first (read only when the owed ring is
full), then `arrive_row_with`.

* `seated_no_owed_reset`: the seated row would owe no reset for the
  confirmation (RFC 9293 §3.10.7.4: SEG.ACK = SND.NXT is past SND.UNA, not the
  unacceptable ACK that is answered with a reset), so a full owed ring does
  not refuse it.
* `seated_arrive_row_with`: on the seated row, at its own clock and with no
  timer due, `arrive_row_with` is the SYN-RECEIVED dispatch `arrive_open_with`.
* `seated_arrival`: the arrival answers `.None` and leaves the row ESTABLISHED.
* `seated_crossing_false`: no decision on the confirmation is a crossing
  <SYN,ACK> (it has no SYN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

variable {M Bf Rn Rw Ow : Type}

/-- The seated row would owe no reset for the confirmation: SEG.ACK lifts to
ISS+1, past SND.UNA = ISS. -/
theorem seated_no_owed_reset {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg) ends now 0#u32 = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
      ok (some (TcpEffect.cookieSynAckSent seatedRow sent))) :
    Tcp.row_would_owe_reset mem s at_ sg = ok false := by
  obtain ⟨st0, -, -, -, -, -, -, -, -, -, hiss0, hui0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
  generalize TcpEffect.cookieSynAckSent seatedRow sent = c at st0 hiss0 hui0 slot
  obtain ⟨fAck, -, fRst⟩ := TcpLayerCookieTag.ack_only_flags sg.flags bits
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hak : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hissv : c.incarnation.send.iss.val = 4294967296 + (sg.ack.val + 4294967296 - 1) % 4294967296 := by
    rw [hiss0, hcyc]
  have unaLt : c.incarnation.send.una.val < 2 ^ 62 := by
    rw [hui0, hissv]; omega
  obtain ⟨ack, hack, hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una sg.ack unaLt)
  obtain ⟨low, hlow, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.sub0_spec c.incarnation.send.una c.incarnation.send.max_window)
  have ackv : ack.val = c.incarnation.send.una.val + 1 := by
    rw [hackv, hui0, hissv]
    exact lifted_after_iss sg.ack.val hak
  have run := TcpLayerRowWouldOweReset.of_run mem (.synReceived slot
    (by rw [TcpLayerArrive.has_rst, fRst]) st0 (by rw [TcpLayerArrive.has_ack, fAck]) hack hlow)
  rw [run]
  unfold TcpLayerRowWouldOweReset.synReceivedAcceptable
  have past : ¬ (ack ≤ c.incarnation.send.una) := by
    intro h
    have : ack.val ≤ c.incarnation.send.una.val := h
    omega
  simp [past]

/-- On the seated row at its own clock, with no timer due, `arrive_row_with`
is `arrive_open_with` (the SYN-RECEIVED dispatch). -/
theorem seated_arrive_row_with {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (st : c.incarnation.state = .SynReceived) (clock : c.now = now)
    (hwake : ¬ (c.incarnation.timers.wake ≤ now ∧ c.incarnation.timers.wake < seq.FAR)) :
    arrive_row_with iR iM eR eM c key decoded sg bytes net sp dp ce twOffers now =
      arrive.Conn.arrive_open_with iR iM eR eM c decoded sg bytes ce twOffers := by
  rw [TcpLayerTopHandshakeSynRecvTake.arrive_row_with_synReceived_quiet_spec iR iM eR eM c key
    decoded sg bytes net sp dp ce twOffers now st hwake,
    TcpLayerTopHandshakeSynRecvTake.now_step_idem c now (by rw [clock])]

/-- **The arrival on the seated row** (RFC 9293 §3.10.7.4, SYN-RECEIVED, with
RCV.WND = 0): `arrive_row_with` at the row's clock answers no reply and
leaves the row ESTABLISHED; its run is `arrive_open_general_with` with the
SACK blocks and CE bit `arrive_open_with` reads. -/
theorem seated_arrival
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg) ends now 0#u32 = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    {c : conn.Conn Bf Rn} (hc : c = TcpEffect.cookieSynAckSent seatedRow sent)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hwake : ¬ (c.incarnation.timers.wake ≤ now ∧ c.incarnation.timers.wake < seq.FAR))
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {seg : Segment} (hseg : SegRel sg seg)
    (key : Std.Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) :
    ∃ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool)
      (c' : conn.Conn Bf Rn),
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c key decoded sg bytes net sp dp ce twOffers now =
        ok (.None, c') ∧
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ce twOffers = ok (.None, c') ∧
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' = ok (.None, c') ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) ∧
      c'.incarnation.state = .Established := by
  obtain ⟨st0, -, -, -, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
  obtain ⟨sack, sackLen, ce', c', select, ceIn, ceOn, run, established⟩ :=
    seated_open listening acceptSyn seatIss synAckEnd hc wf bits hseg decoded bytes hbytes ce twOffers
  have st : c.incarnation.state = .SynReceived := by rw [hc]; exact st0
  have clock : c.now = now := by rw [hc]; exact now0
  have dispatch := seated_arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c key decoded sg bytes net sp dp ce twOffers now st
    clock hwake
  exact ⟨sack, sackLen, ce', c', by rw [dispatch, select, run], by rw [select, run], run, ceIn, ceOn,
    established⟩

/-- No decision on the confirmation is a crossing <SYN,ACK>: it carries no
SYN. -/
theorem seated_crossing_false {sg : arrive.Seg} {seg : Segment} (hseg : SegRel sg seg)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK) (p : List Event) (y : Rx)
    (same : y.arrival.segment = seg) :
    crossingSynAck p y = false := by
  obtain ⟨-, fSyn, -⟩ := TcpLayerCookieTag.ack_only_flags sg.flags bits
  apply TcpLayerTopHandshakeSynRecvClassifyEnv.crossingSynAck_false_of_shape
  left
  show y.arrival.segment.header.flags.syn = false
  rw [same, hseg.flags]; exact fSyn

end TcpLayerCookieSeatedAck
