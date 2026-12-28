import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.Arrive.HandleEce
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.SendingDataEnd
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ReportsAndUrgent

/-! # What the ACK stage's recovery steps keep (`RetKeep`)

`RetKeep x d`: the retransmission record, the clock, the state, SND.UNA,
SND.MAX, SND.WND, RCV.NXT and the ISS are the same in `d` as in `x`. `refresh_cold_mask`,
`handle_ece`, `clear_limited_transmit`, `init_recovery_budget`, `cap_successive_loss` and
`enter_sack_recovery` each keep them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietResidual

def RetKeep {B E : Type} (x d : conn.Conn B E) : Prop :=
  d.retrans = x.retrans ∧ d.now = x.now ∧ d.state = x.state ∧ d.send.una = x.send.una ∧
  d.send.max = x.send.max ∧ d.send.window = x.send.window ∧ d.recv.next = x.recv.next ∧
  d.send.iss = x.send.iss

theorem RetKeep.refl {B E : Type} (x : conn.Conn B E) : RetKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RetKeep.trans {B E : Type} {x y z : conn.Conn B E}
    (h1 : RetKeep x y) (h2 : RetKeep y z) : RetKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem refresh_cold_mask_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : RetKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem handle_ece_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) : RetKeep x d := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact RetKeep.refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · simp only [TcpEffect.hold_for_rto_eq, bind_ok, uncurry_apply_pair] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : RetKeep x x1 := by
        split at hx1
        · rewrite [conn.Conn.set_retransmit_eq] at hx1
          rw [← ok_inj hx1]; exact RetKeep.refl _
        · rw [← ok_inj hx1]; exact RetKeep.refl _
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
      exact h1.trans (show RetKeep x1 d from hkeep)
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
      exact hkeep

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem clear_limited_transmit_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : RetKeep x d := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  (rw [← ok_inj h]; exact RetKeep.refl _)

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem init_recovery_budget_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) : RetKeep x d := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem cap_successive_loss_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {una cwnd thresh : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cwnd thresh = ok d) : RetKeep x d := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact RetKeep.refl _
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]; exact RetKeep.refl _

theorem enter_sack_recovery_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {ece ended newSack : Bool}
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended newSack = ok d) : RetKeep x d := by
  match TcpEffect.enter_sack_recovery_to_run iR iM eR eM h with
  | .inRecovery _ => exact RetKeep.refl _
  | .beforeRecover _ dupStep _ _ =>
    obtain ⟨_, _, hs⟩ := dupStep.exists_shape
    rw [hs]; exact RetKeep.refl _
  | .noFlight _ _ _ _ => exact RetKeep.refl _
  | .noLostEdge _ dupStep _ _ _ _ _ _ =>
    obtain ⟨_, _, hs⟩ := dupStep.exists_shape
    rw [hs]; exact RetKeep.refl _
  | .entered (self1 := s1) (self2 := s2) (self4 := s4) (self5 := s5)
      _ dupStep _ _ _ _ _ _ _ _ capOk clearOk _ budgetOk refreshOk =>
    obtain ⟨_, _, hs⟩ := dupStep.exists_shape
    have k0 : RetKeep x s1 := by rw [hs]; exact RetKeep.refl _
    have k1a := cap_successive_loss_rk capOk
    have k1 : RetKeep s1 s2 := k1a
    have k2 : RetKeep s2 (TcpEffect.enterSackCapCwnd s1 s2 ece) := by
      unfold TcpEffect.enterSackCapCwnd
      split <;> exact RetKeep.refl _
    have k3 : RetKeep (TcpEffect.enterSackCapCwnd s1 s2 ece) s4 := clear_limited_transmit_rk clearOk
    have k4a := init_recovery_budget_rk budgetOk
    have k4 : RetKeep s4 s5 := k4a
    have k5a := refresh_cold_mask_rk refreshOk
    have k5 : RetKeep s5 d := k5a
    exact k0.trans (k1.trans (k2.trans (k3.trans (k4.trans k5))))

end TcpLayerTopDataArriveQuietResidual
