import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.DuplicateAck
import TcpLayer.Effect.Congestion.CubicDuplicateAck

/-! # TcpLayerTopDataGeneralGoReactCong: a duplicate ACK that starts no fast retransmit, from the code -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

/-! ## A duplicate ACK that starts no fast retransmit, from the code -/

section DuplicateQuiet

open TcpLayerArrive (bind_ok_inv ok_inj)

/-- A duplicate ACK that starts no fast retransmit: the duplicate count goes
up by one (saturating), cwnd grows by at most one SMSS in fast recovery and
not at all outside it, and nothing else in the congestion state changes. -/
def DupQuiet (od nw : congestion.Congestion) : Prop :=
  nw = { od with cwnd := nw.cwnd, duplicate_acks := nw.duplicate_acks } ∧
  nw.duplicate_acks.val = min (2 ^ 64 - 1) (od.duplicate_acks.val + 1) ∧
  nw.cwnd.val ≤ od.cwnd.val + od.mss.val ∧
  (od.recovery ≠ .Fast → nw.cwnd = od.cwnd) ∧
  nw.cwnd.val ≤ max od.cwnd.val 1073725440

private theorem sat_add_val' {a b c : U64}
    (h : lift (core.num.U64.saturating_add a b) = ok c) :
    c.val = min (UScalar.max .U64) (a.val + b.val) := by
  have heq := ok_inj h
  rw [← heq, core.num.U64.saturating_add_val_eq]

private theorem sat_one_val (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min (2 ^ 64 - 1) (a.val + 1) := by
  have hm : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  rw [core.num.U64.saturating_add_val_eq, hm]
  rfl

/-- The fast-recovery raise `min (cwnd + SMSS) LARGEST_WINDOW` (`congestion.rs`) never ends
below the old cwnd capped at LARGEST_WINDOW. -/
private theorem dup_raise_floor {cw ms i1 lw i3 : U64}
    (hi1 : lift (core.num.U64.saturating_add cw ms) = ok i1)
    (hlw : congestion.LARGEST_WINDOW = ok lw) (hi3 : seq.min64 i1 lw = ok i3) :
    min cw.val 1073725440 ≤ i3.val := by
  have hlw0 : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    exact congestion.LARGEST_WINDOW_eq
  rw [hlw0] at hlw
  have hlwv : lw.val = 1073725440 := by rw [← ok_inj hlw]; rfl
  have h1 := sat_add_val' hi1
  have h3 := TcpEffect.min64_val hi3
  have hcw : cw.val ≤ UScalar.max .U64 := by scalar_tac
  rw [h3, h1, hlwv]
  omega

/-- Reno's `duplicate_ack` when it answers no fast retransmit; cwnd does not fall below the old
cwnd capped at LARGEST_WINDOW. -/
theorem duplicate_ack_quiet {c c' : congestion.Congestion} {flight una next : U64}
    {res : conn.Resend}
    (h : congestion.duplicate_ack c flight una next = ok (c', res))
    (hres : res ≠ .First) : DupQuiet c c' ∧ min c.cwnd.val 1073725440 ≤ c'.cwnd.val := by
  cases (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mp h with
  | @inFast i3 inRecovery capped =>
    have := core.num.U64.saturating_add_val_eq c.cwnd c.mss
    have := TcpEffect.min64_val capped
    have hcw : c.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
    have hm : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hlw : (1073725440#u64 : U64).val = 1073725440 := rfl
    exact ⟨⟨rfl, sat_one_val _, by show i3.val ≤ c.cwnd.val + c.mss.val; omega,
      fun hn => absurd inRecovery hn, by show i3.val ≤ max c.cwnd.val 1073725440; omega⟩,
      dup_raise_floor rfl congestion.LARGEST_WINDOW_eq capped⟩
  | enterFast => exact absurd rfl hres
  | thirdUncovered _ third _ =>
    exact ⟨⟨rfl, by rw [← third]; exact sat_one_val _, Nat.le_add_right _ _, fun _ => rfl,
      Nat.le_max_left _ _⟩, Nat.min_le_left _ _⟩
  | countOnly _ _ =>
    exact ⟨⟨rfl, sat_one_val _, Nat.le_add_right _ _, fun _ => rfl, Nat.le_max_left _ _⟩,
      Nat.min_le_left _ _⟩

/-- CUBIC's `cubic_duplicate_ack` when it answers no fast retransmit; the
CUBIC state is kept. -/
theorem cubic_duplicate_ack_quiet {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {flight una next : U64} {res : conn.Resend}
    (h : congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', res))
    (hres : res ≠ .First) : DupQuiet c c' ∧ cb' = cb ∧ min c.cwnd.val 1073725440 ≤ c'.cwnd.val := by
  cases (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mp h with
  | @inFast i3 inRecovery capped =>
    have := core.num.U64.saturating_add_val_eq c.cwnd c.mss
    have := TcpEffect.min64_val capped
    have hcw : c.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
    have hm : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hlw : (1073725440#u64 : U64).val = 1073725440 := rfl
    exact ⟨⟨rfl, sat_one_val _, by show i3.val ≤ c.cwnd.val + c.mss.val; omega,
      fun hn => absurd inRecovery hn, by show i3.val ≤ max c.cwnd.val 1073725440; omega⟩, rfl,
      dup_raise_floor rfl congestion.LARGEST_WINDOW_eq capped⟩
  | enterFast => exact absurd rfl hres
  | thirdUncovered _ third _ =>
    exact ⟨⟨rfl, by rw [← third]; exact sat_one_val _, Nat.le_add_right _ _, fun _ => rfl,
      Nat.le_max_left _ _⟩, rfl, Nat.min_le_left _ _⟩
  | countOnly _ _ =>
    exact ⟨⟨rfl, sat_one_val _, Nat.le_add_right _ _, fun _ => rfl, Nat.le_max_left _ _⟩, rfl,
      Nat.min_le_left _ _⟩

end DuplicateQuiet

#print axioms duplicate_ack_quiet

#print axioms cubic_duplicate_ack_quiet

end TcpLayerTopDataGeneralGoReactCong
