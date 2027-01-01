import TcpLayer.Effect.Arrive.AcceptAckTail
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Scoreboard

/-! # The stall clocks after the window update of an ACK

`accept_ack` restarts the stall when the send window was or becomes zero (RFC 9293 section 3.8.6.1),
once our SYN is acknowledged. Two open windows leave the clocks as they were, and so does an ACK before
our SYN is acknowledged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietResidual

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `take_window` keeps the stall clocks when the window it leaves is open, and with data in flight before
our SYN is acknowledged, but for the probe clock. -/
private theorem take_window_clocks {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    (d.send.window ≠ 0#u64 → d.retrans = x.retrans) ∧
    (x.send.una.val < x.send.max.val → x.send.una.val ≤ x.send.iss.val →
      { d.retrans with probe_since := seq.FAR } = { x.retrans with probe_since := seq.FAR }) := by
  obtain @⟨taken, window, rfl⟩ := (TcpEffect.take_window_effect iR iM eR eM x p u a w d).mp h
  obtain ⟨iss, una, max, retrans⟩ :
      (TcpEffect.recordWindow x p a w).send.iss = x.send.iss ∧
      (TcpEffect.recordWindow x p a w).send.una = x.send.una ∧
      (TcpEffect.recordWindow x p a w).send.max = x.send.max ∧
      (TcpEffect.recordWindow x p a w).retrans = x.retrans := by
    unfold TcpEffect.recordWindow; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨takenUna, takenMax, kept, early⟩ : taken.send.una = x.send.una ∧ taken.send.max = x.send.max ∧
      (taken.send.window ≠ 0#u64 → taken.retrans = x.retrans) ∧
      (x.send.una.val ≤ x.send.iss.val →
        { taken.retrans with probe_since := seq.FAR } = { x.retrans with probe_since := seq.FAR }) := by
    cases window with
    | matched run | shrunk_nonzero run =>
      cases ok_inj (run.symm.trans (TcpEffect.record_window_eq iR iM eR eM x p a w))
      exact ⟨una, max, fun _ => retrans, fun _ => by rw [← retrans]⟩
    | shrunk_zero run _ _ _ zwp =>
      cases ok_inj (run.symm.trans (TcpEffect.record_window_eq iR iM eR eM x p a w))
      cases (TcpEffect.zwp_acked_effect iR iM eR eM _ _).mp zwp with
      | beforeSyn _ refresh =>
        obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
        cases ok_inj (refreshed.symm.trans refresh)
        exact ⟨una, max, fun nonzero => absurd rfl nonzero, fun _ => by rw [← retrans]; rfl⟩
      | afterSyn acked refresh =>
        obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
        cases ok_inj (refreshed.symm.trans refresh)
        change (TcpEffect.recordWindow x p a w).send.iss.val <
          (TcpEffect.recordWindow x p a w).send.una.val at acked
        rw [iss, una] at acked
        exact ⟨una, max, fun nonzero => absurd rfl nonzero, fun unacked => absurd acked (Nat.not_lt.mpr unacked)⟩
  constructor
  · intro nonzero
    change (TcpEffect.closedSince u a x taken).retrans = _
    rw [TcpEffect.closedSince_open (self := x) (taken := taken) nonzero]
    exact kept nonzero
  · intro flight unacked
    have since : TcpEffect.closedSince u a x taken = taken :=
      TcpEffect.closedSince_of_not fun closed => flight.ne (congrArg UScalar.val
        (takenUna.symm.trans (closed.2.2.symm.trans takenMax)))
    change { (TcpEffect.closedSince u a x taken).retrans with probe_since := seq.FAR } = _
    rw [since]
    exact early unacked

/-- What `accept_ack` does to the stall clocks from its window update on, when the row stays. -/
theorem ack_tail_retrans {before entered taken probed last c2 : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : TcpEffect.AcceptAckWindow iR iM eR eM before entered seg ack offered taken)
    (probe : TcpEffect.AcceptAckZwp iR iM eR eM entered (TcpEffect.resendIntoClosed taken) probed)
    (idle : TcpEffect.AcceptAckIdle iR iM eR eM probed last)
    (after : arrive.Conn.after_ack iR iM eR eM last = ok (.Go, c2)) :
    (entered.send.una.val < entered.send.max.val → entered.send.iss.val < entered.send.una.val →
      (entered.send.window = 0#u64 ∨ c2.send.window = 0#u64) →
      c2.retrans.una_since = entered.now ∧ c2.retrans.probe_since = seq.FAR ∧
      c2.retrans.r1_advised = false) ∧
    (entered.send.window ≠ 0#u64 → c2.send.window ≠ 0#u64 → c2.retrans = entered.retrans) ∧
    (entered.send.una.val < entered.send.max.val → entered.send.una.val ≤ entered.send.iss.val →
      c2.retrans.una_since = entered.retrans.una_since ∧
      c2.retrans.r1_advised = entered.retrans.r1_advised ∧
      (c2.send.window = 0#u64 → c2.retrans.probe_since = seq.FAR)) := by
  obtain ⟨retrans, send⟩ := after_ack_go_rk after
  have idled : last.retrans = probed.retrans ∧ last.send = probed.send := by
    cases idle with
    | on _ arm =>
      rw [TcpEffect.arm_idle_eq] at arm
      cases ok_inj arm
      exact ⟨rfl, rfl⟩
    | off => exact ⟨rfl, rfl⟩
  have tail := TcpEffect.TailStep.of_window window
  have now : taken.now = entered.now := congrArg (·.now) tail.1
  have una : taken.send.una = entered.send.una := congrArg (·.send.una) tail.1
  have max : taken.send.max = entered.send.max := congrArg (·.send.max) tail.1
  have iss : taken.send.iss = entered.send.iss := congrArg (·.send.iss) tail.1
  obtain ⟨kept, early⟩ : (taken.send.window ≠ 0#u64 → taken.retrans = entered.retrans) ∧
      (entered.send.una.val < entered.send.max.val → entered.send.una.val ≤ entered.send.iss.val →
        { taken.retrans with probe_since := seq.FAR } = { entered.retrans with probe_since := seq.FAR }) := by
    cases window with
    | take _ _ _ run =>
      exact take_window_clocks (x := TcpEffect.acceptAckRxWindow entered seg.window) run
    | keep => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  rw [retrans, send, idled.1, idled.2]
  cases probe with
  | acked zero zwp =>
    have nonzero (old : entered.send.window ≠ 0#u64) (new : taken.send.window ≠ 0#u64) : False :=
      zero.elim old new
    cases (TcpEffect.zwp_acked_effect iR iM eR eM _ _).mp zwp with
    | beforeSyn unacked refresh =>
      obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      cases ok_inj (refreshed.symm.trans refresh)
      change taken.send.una.val ≤ taken.send.iss.val at unacked
      rw [una, iss] at unacked
      refine ⟨fun _ acked => absurd acked (Nat.not_lt.mpr unacked), fun old new => (nonzero old new).elim,
        fun flight _ => ?_⟩
      have same := early flight unacked
      exact ⟨congrArg (·.una_since) same, congrArg (·.r1_advised) same, fun _ => rfl⟩
    | afterSyn acked refresh =>
      obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      cases ok_inj (refreshed.symm.trans refresh)
      change taken.send.iss.val < taken.send.una.val at acked
      rw [una, iss] at acked
      refine ⟨fun flight _ _ => ⟨?_, rfl, rfl⟩, fun old new => (nonzero old new).elim,
        fun _ unacked => absurd acked (Nat.not_lt.mpr unacked)⟩
      change (if taken.send.max != taken.send.una then taken.now else taken.retrans.una_since) = _
      rw [ite_eq_left (bne_iff_ne.mpr fun same => ?_), now]
      rw [max, una] at same
      exact absurd flight (by rw [same]; exact Nat.lt_irrefl _)
  | keep nonzero =>
    refine ⟨fun _ _ zero => (zero.elim nonzero.1 nonzero.2).elim, fun _ _ => kept nonzero.2, fun _ _ => ?_⟩
    have same := kept nonzero.2
    exact ⟨congrArg (·.una_since) same, congrArg (·.r1_advised) same, fun zero => (nonzero.2 zero).elim⟩

end TcpLayerTopDataArriveQuietResidual
