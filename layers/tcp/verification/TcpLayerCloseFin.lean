import TcpLayerSegmentFin

/-! # An accepted CLOSE queues a FIN, against `rfc/tcp`

RFC 9293 section 3.10.4:

     SYN-RECEIVED STATE

     *  If no SENDs have been issued and there is no pending data to send,
        then form a FIN segment and send it, and enter FIN-WAIT-1 state;
        otherwise, queue for processing after entering ESTABLISHED state.

     ESTABLISHED STATE

     *  Queue this until all preceding SENDs have been segmentized, then
        form a FIN segment and send it.  In any case, enter FIN-WAIT-1
        state.

     CLOSE-WAIT STATE

     *  Queue this request until all preceding SENDs have been
        segmentized; then send a FIN segment, enter LAST-ACK state.

`TcpLayerUser.calls_rfc` covers the CLOSEs the row refuses. This file covers
the ones it takes:

* `close_rfc`: a CLOSE the row takes in SYN-RECEIVED, ESTABLISHED or
  CLOSE-WAIT is one `rfc/tcp`'s `UserCallsStateOk` allows (a live
  connection, not closing); after it the row's FIN is queued, so the row
  reads against the log with the CLOSE exactly as `calls_rfc`,
  `send_after_close_rfc` and `fin_after_close_rfc` take it (the FIN is
  queued or sent exactly when the log has a CLOSE); the queued text and
  the send positions are kept, so the FIN goes after every octet queued
  before the CLOSE; and the state is the one the RFC names.
* `fin_queued_goes`: a row whose FIN is queued, in a synchronized state,
  with every queued octet sent, sends the FIN on its next pull: the plan is
  a segment at SND.NXT with the FIN bit and no text. With
  `TcpLayerSegmentFin.segment_fin_rfc` (a FIN goes only after every queued
  octet) this is "form a FIN segment and send it" once all preceding SENDs
  have been segmentized. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCloseFin

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The live connection of an endpoint log: OPENed (or reopened from
TIME-WAIT) and not ended (`TcpProtoSpec.connectionLive`). -/
local notation "LIVE " a:max tr:max =>
  (TcpProtoSpec.connectionLive a tr = true)

section close
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- RFC 9293 section 3.10.4 as `rfc/tcp` states it: a CLOSE the row takes in
SYN-RECEIVED, ESTABLISHED or CLOSE-WAIT is serviced where `UserCallsStateOk`
allows it (a live connection that is not closing), queues the FIN (the row's
FIN is `Queued`, so that, with the CLOSE entered in the log, the row's FIN
is queued or sent exactly when the log has a CLOSE), keeps the queued text
and the send positions (the FIN goes after them), and enters FIN-WAIT-1 from
ESTABLISHED, FIN-WAIT-1 from SYN-RECEIVED when nothing is queued and
SYN-RECEIVED otherwise ("queue for processing after entering ESTABLISHED
state"), and stays in CLOSE-WAIT until the FIN goes.

The row is read against the log as `TcpLayerUser.calls_rfc` reads it: a
row that is neither CLOSED nor LISTEN holds a live connection, not
listening (`heldR`), and a CLOSE in the log means the row's FIN is queued
or sent (`closeR`). -/
theorem close_rfc {M : Type} (c c' : conn.Conn B E) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry M)) (t : Nat)
    (hs : c.state = conn.State.SynReceived ∨ c.state = conn.State.Established ∨
      c.state = conn.State.CloseWait)
    (prior : TcpProtoSpec.UserCallsStateOk a tr)
    (heldR : c.state ≠ conn.State.Closed → c.state ≠ conn.State.Listen →
      LIVE a tr ∧ TcpProtoSpec.listening tr = false)
    (closeR : List.any tr TcpProtoSpec.Entry.closeCall = true → c.send.fin ≠ conn.Fin.None)
    (hclose : user.Conn.close iR iM eR eM c = ok (core.result.Result.Ok (), c')) :
    TcpProtoSpec.UserCallsStateOk a (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close]) ∧
    c'.send.fin = conn.Fin.Queued ∧
    (List.any (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close])
        TcpProtoSpec.Entry.closeCall = true ↔ c'.send.fin ≠ conn.Fin.None) ∧
    c'.send.buffer = c.send.buffer ∧ c'.send.una = c.send.una ∧ c'.send.next = c.send.next ∧
    c'.send.max = c.send.max ∧
    (c.state = conn.State.Established → c'.state = conn.State.FinWait1) ∧
    (c.state = conn.State.CloseWait → c'.state = conn.State.CloseWait) ∧
    (c.state = conn.State.SynReceived → c.send.buffer.len.val = 0 → c'.state = conn.State.FinWait1) ∧
    (c.state = conn.State.SynReceived → c.send.buffer.len.val ≠ 0 →
      c'.state = conn.State.SynReceived) := by
  have hnc : c.state ≠ conn.State.Closed := by rcases hs with h | h | h <;> rw [h] <;> simp
  have hnl : c.state ≠ conn.State.Listen := by rcases hs with h | h | h <;> rw [h] <;> simp
  unfold user.Conn.close at hclose
  obtain ⟨o, ho, hclose⟩ := bind_ok_inv hclose
  -- A CLOSE taken was not refused: no FIN was queued or sent before it.
  have hnone : c.send.fin = conn.Fin.None := by
    cases hf : c.send.fin with
    | None => rfl
    | Queued =>
      unfold user.Conn.close_refusal at ho
      simp [hf] at ho
      subst ho; simp at hclose
    | Sent _ =>
      unfold user.Conn.close_refusal at ho
      simp [hf] at ho
      subst ho; simp at hclose
  have hon : o = none := by
    unfold user.Conn.close_refusal at ho
    rcases hs with h | h | h <;> simp [hnone, h] at ho <;> exact ho.symm
  subst hon
  have hncl : List.any tr TcpProtoSpec.Entry.closeCall = false := by
    cases hc : List.any tr TcpProtoSpec.Entry.closeCall
    · rfl
    · exact absurd hnone (closeR hc)
  have hcall : TcpProtoSpec.UserCallsStateOk a
      (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close]) := by
    unfold TcpProtoSpec.UserCallsStateOk
    rw [TcpLayerUser.forall_snoc]
    refine ⟨prior, ?_⟩
    simp only
    refine ⟨(heldR hnc hnl).1, ?_⟩
    rw [hncl]; simp
  have hany : List.any (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close])
      TcpProtoSpec.Entry.closeCall = true := by
    simp [TcpProtoSpec.Entry.closeCall]
  simp only at hclose
  rcases hs with h | h | h
  · rw [h] at hclose
    simp only at hclose
    split at hclose
    · rename_i h0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
      refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], by simp [h],
        fun _ _ => rfl, fun _ hne => absurd (by rw [h0]; rfl) hne⟩
    · rename_i h0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
      refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], by simp [h],
        fun _ hz => absurd (by scalar_tac) h0, fun _ _ => rfl⟩
  · rw [h] at hclose
    simp only at hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h],
      by simp [h], by simp [h]⟩
  · rw [h] at hclose
    simp only at hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], fun _ => rfl,
      by simp [h], by simp [h]⟩

/-- RFC 9293 section 3.10.4, "then form a FIN segment and send it": a row in
a synchronized state (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK) whose FIN is queued and whose queued octets are all
sent (SND.NXT is past them) sends the FIN on its next pull: the plan is a
segment at SND.NXT with no text and the FIN bit. The pull is not one held
for another segment: the SYN,ACK not yet sent (SND.NXT = ISS), a fast
retransmit owed, or the ECN timer hold. -/
theorem fin_queued_goes (c : conn.Conn B E)
    (hst : c.state ≠ conn.State.Closed ∧ c.state ≠ conn.State.Listen ∧
      c.state ≠ conn.State.SynSent ∧ c.state ≠ conn.State.SynReceived ∧
      c.state ≠ conn.State.TimeWait)
    (hfin : c.send.fin = conn.Fin.Queued)
    (hsent : c.send.una.val + c.send.buffer.len.val ≤ c.send.next.val)
    (hiss : c.send.next ≠ c.send.iss)
    (hres : c.resend = conn.Resend.No)
    (hecn : (c.cold_mask &&& conn.COLD_TX) = 0#u8 ∨ c.ecn.timer_hold = false) :
    ∃ pl : output.Plan, output.Conn.plan iR iM eR eM c = ok (.Segment pl) ∧
      pl.flags.val.testBit 0 = true ∧ pl.seq = c.send.next ∧ pl.text.val = 0 := by
  have hu_any : ∀ X : conn.Conn B E, X.send = c.send → conn.Conn.unsent iR iM eR eM X = ok 0#u64 := by
    intro X hX
    unfold conn.Conn.unsent
    obtain ⟨s1, hs1, hs1v⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec X.send.next X.send.una)
    rw [hs1]; simp only [bind_ok, lift]
    obtain ⟨s2, hs2, hs2v⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.sub0_spec (UScalar.cast .U64 X.send.buffer.len) s1)
    rw [hs2]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hs2v, TcpLayerArrive.cast_usize_u64, hs1v, hX]; simp; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hst
  have hopen : output.Conn.plan_open iR iM eR eM c =
      ok (.Segment { seq := c.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    unfold output.Conn.plan_open output.Conn.plan_new
    simp only [hiss, ↓reduceIte, hres, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
    rw [hu_any { c with resend := conn.Resend.No } rfl]
    cases hk : c.keep_alive_owed <;> rcases hecn with he | he <;>
      simp [hk, he, hfin, output.Conn.fin_goes, lift]
  refine ⟨{ seq := c.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }, ?_, ?_, rfl, rfl⟩
  · unfold output.Conn.plan
    cases hs : c.state <;> simp_all
  · simp [arrive.ACK, arrive.FIN]

end close

end TcpLayerCloseFin

#print axioms TcpLayerCloseFin.close_rfc
#print axioms TcpLayerCloseFin.fin_queued_goes
