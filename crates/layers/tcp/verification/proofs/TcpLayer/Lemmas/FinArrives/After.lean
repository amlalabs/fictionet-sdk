import TcpLayer.Lemmas.FinArrives.Open
import TcpLayer.Lemmas.FinArrives.Ack
import TcpLayer.Lemmas.FinArrives.Fin
import TcpLayer.Lemmas.PureAck.RowStepsParts
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Output.StartWait

/-! # The row after a FIN in FIN-WAIT-2

`row_takes_fin`: `arrive_row_with_mtu` on a FIN-WAIT-2 row whose clock the tick moved up to
`clock` when behind it, with no timer due, for a FIN with ACK of SND.UNA at RCV.NXT, no text,
no options: the general path (`arrive_row_opens_general`, `general_takes_fin`), the text step
(`arrive_text_fin_wait_two`) and the FIN (`arrive_fin_fin_wait_two`). The row it answers is
`finTaken` of `windowed`, with `owes` raised: an ACK is owed. Nothing waits on it (`nothing_left`), so `start_wait`
leaves it alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck

set_option autoImplicit false

namespace TcpLayerFinArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- Control bits FIN and ACK, PSH aside: what `has` reads of them. -/
theorem fin_ack_bits {f : U8} (flags : f = 17#u8 ∨ f = 25#u8) :
    arrive.has f arrive.RST = ok false ∧ arrive.has f arrive.SYN = ok false ∧
    arrive.has f arrive.ACK = ok true ∧ arrive.has f arrive.URG = ok false ∧
    arrive.has f arrive.FIN = ok true ∧ arrive.has f arrive.CWR = ok false := by
  simp only [TcpLayerHas.has_eq, arrive.RST_eq, arrive.SYN_eq, arrive.ACK_eq, arrive.URG_eq,
    arrive.FIN_eq, arrive.CWR_eq]
  rcases flags with h | h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The row after `take_window`: the row with the window noted, with SND.WND, SND.WL1, SND.WL2,
the edge offered and `owes` set; by the code's test of the segment's age, the segment's window scaled at
RCV.NXT and SND.UNA, or the old ones. -/
theorem windowed_shape {B E : Type} (c : conn.Conn B E) (offered : U64) (window : U16) :
    ∃ (wnd wl1 wl2 taken edge : U64) (owes : Bool) (timers : conn.Timers), windowed c offered window =
      { noted c offered window with
        owes := owes
        incarnation.send := { (noted c offered window).incarnation.send with
          window := wnd, wl1 := wl1, wl2 := wl2, taken := taken, edge := edge }
        incarnation.timers := timers } ∧
      (TcpEffect.updateWindowNewer c c.incarnation.recv.next c.incarnation.send.una = true →
        wnd = offered ∧ wl1 = c.incarnation.recv.next ∧ wl2 = c.incarnation.send.una) ∧
      (TcpEffect.updateWindowNewer c c.incarnation.recv.next c.incarnation.send.una = false →
        wnd = c.incarnation.send.window ∧ wl1 = c.incarnation.send.wl1 ∧
          wl2 = c.incarnation.send.wl2) := by
  have same : TcpEffect.updateWindowNewer (noted c offered window) c.incarnation.recv.next
      c.incarnation.send.una = TcpEffect.updateWindowNewer c c.incarnation.recv.next
      c.incarnation.send.una := rfl
  unfold windowed TcpEffect.recordWindow
  cases newer : TcpEffect.updateWindowNewer c c.incarnation.recv.next c.incarnation.send.una
  · rw [same, newer]
    exact ⟨_, _, _, _, _, _, _, rfl, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩)⟩
  · rw [same, newer]
    exact ⟨_, _, _, _, _, _, _, rfl, (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => by cases h)⟩

/-- In FIN-WAIT-2 the text and our FIN are acknowledged: nothing is left to send. -/
theorem nothing_left {laws : TcpStorageLaws mem} {b : conn.Conn Bf Rn} (sound : WellFormedRow laws b)
    (state : b.state = .FinWait2) : b.send_buffer.len = 0#usize ∧ TcpEffect.finUnsent b = false := by
  obtain ⟨at_, sent, below⟩ := sound.ourFinAcked (Or.inl state)
  refine ⟨UScalar.eq_of_val_eq ((sound.finSent at_ sent).2 below), ?_⟩
  have fin : b.incarnation.send.fin = .Sent at_ := sent
  unfold TcpEffect.finUnsent
  rw [fin]
  exact decide_eq_false (Nat.not_le_of_lt (Nat.lt_of_lt_of_le below sound.unaNext))

/-- The row `arrive_row_with_mtu` answers for the FIN: `finTaken` of `windowed`, `owes` raised. -/
theorem row_takes_fin {mtu : U32} (laws : TcpStorageLaws mem) {b : conn.Conn Bf Rn}
    {key : Std.Array U8 32#usize} {micros : Std.U64} {d : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {bytes : Slice U8} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {twOffers : Bool}
    {clock : U64} {window : U16}
    (sound : WellFormedRow laws b) (plain : Plain b) (stamps : b.agreed.stamps = .Off)
    (idle : b.idle = .Off) (keepAlive : b.last_keep_alive = seq.FAR)
    (wake : clock.val < b.timers.wake.val) (state : b.state = .FinWait2)
    (room : b.recv.next.val < b.recv.edge.val) (sending : 0 < b.send.window.val)
    (sackLen : d.options.sack_len = 0#u8) (flags : sg.flags = 17#u8 ∨ sg.flags = 25#u8)
    (atSeq : seq.wire b.recv.next = ok sg.seq) (atAck : seq.wire b.send.una = ok sg.ack)
    (win : sg.window = window) (opened : 0 < window.val) (empty : sg.text = 0#usize) :
    ∃ (offered next : U64) (mask : U8) (timers : conn.Timers),
      offered.val = window.val * 2 ^ b.agreed.send_shift.val ∧
      arrive_row_with_mtu bR bM eR eM { b with now := rowTime b clock } key micros d sg bytes net sp dp
          false twOffers clock mtu =
        ok (.None, { finTaken (windowed { b with now := rowTime b clock } offered window)
          next mask timers with owes := true }) ∧
      FinTaken (windowed { b with now := rowTime b clock } offered window)
        (finTaken (windowed { b with now := rowTime b clock } offered window) next mask timers) := by
  set c : conn.Conn Bf Rn := { b with now := rowTime b clock } with hc
  obtain ⟨rst, syn, ack, urg, fin, cwr⟩ := fin_ack_bits flags
  obtain ⟨offered, shifted, offeredVal⟩ :=
    TcpLayerPureAck.RowStepsParts.scaled_exists window b.agreed.send_shift sound.shift
  have offeredOpen : offered ≠ 0#u64 := by
    intro zero
    have v : offered.val = 0 := by rw [zero]; rfl
    rw [offeredVal] at v
    exact absurd v (Nat.ne_of_gt (Nat.mul_pos opened (Nat.two_pow_pos _)))
  have shifted' : core.convert.num.FromU64U16.from sg.window <<< c.incarnation.agreed.send_shift =
      ok offered := by rw [win]; exact shifted
  have seqAt : seq.lift_seq c.incarnation.recv.next sg.seq = ok c.incarnation.recv.next :=
    TcpLayerPureAck.RowStepsParts.lift_next sound.recvLimit atSeq
  have ackAt : seq.lift_seq c.incarnation.send.una sg.ack = ok c.incarnation.send.una :=
    TcpLayerPureAck.RowStepsParts.lift_next (Nat.lt_of_le_of_lt sound.unaMax sound.maxLimit) atAck
  set w := windowed c offered window with hw
  have wState : w.incarnation.state = .FinWait2 := by
    rw [hw]; unfold windowed TcpEffect.recordWindow; split <;> exact state
  have wRecv : w.incarnation.recv = b.recv := by
    rw [hw]; unfold windowed TcpEffect.recordWindow; split <;> rfl
  have fresh : w.incarnation.recv.fin = false := by
    rw [wRecv]; exact sound.peerFinFresh (Or.inr (Or.inr (Or.inr state)))
  obtain ⟨a, finRun, taken⟩ := arrive_fin_fin_wait_two bR bM eR eM wState fresh
    (by rw [wRecv]; exact sound.recvLimit)
  obtain ⟨next, mask, timers, rfl⟩ := taken.shape
  have textRun : arrive.Conn.arrive_text bR bM eR eM w sg bytes =
      ok (finTaken w next mask timers) :=
    arrive_text_fin_wait_two bR bM eR eM wState (by rw [wRecv]; exact room)
      (by rw [wRecv]; exact sound.edgeLimit) syn urg fin empty (by rw [wRecv]; exact seqAt)
      finRun taken
  obtain ⟨u, unsent⟩ : ∃ u, conn.Conn.unsent bR bM eR eM (finTaken w next mask timers) = ok u := by
    rw [conn.Conn.unsent_eq]
    exact ⟨_, rfl⟩
  have owed : TcpEffect.moreOwed (finTaken w next mask timers) u = true := by
    unfold TcpEffect.moreOwed
    simp only [finTaken, Bool.true_or]
  refine ⟨offered, next, mask, timers, offeredVal, ?_, taken⟩
  rw [arrive_row_opens_general state idle stamps wake sackLen rst atSeq]
  have general := general_takes_fin bR bM eR eM (c := c) (sg := sg) (bytes := bytes)
    state idle keepAlive stamps plain.ecn.2.1 (sound.synAcked (Or.inr (Or.inl state))) sound.unaMax room
    (fun zero => by
      have v : b.send.window.val = 0 := by
        show c.incarnation.send.window.val = 0; rw [zero]; rfl
      omega)
    rst syn ack urg fin cwr empty seqAt ackAt shifted' offeredOpen (by rw [win]; exact textRun)
    (by simp [finTaken]) unsent
  have idle : TcpEffect.waitedRow { finTaken w next mask timers with owes := true } =
      { finTaken w next mask timers with owes := true } := by
    obtain ⟨text, sent⟩ := nothing_left sound state
    rw [hw]
    unfold windowed TcpEffect.recordWindow
    split <;> exact TcpEffect.waitedRow_idle text sent
  rw [general, owed]
  exact (TcpEffect.thenWaits_ok _ _).trans (congrArg (fun a => ok (arrive.Reply.None, a)) idle)

end TcpLayerFinArrives
