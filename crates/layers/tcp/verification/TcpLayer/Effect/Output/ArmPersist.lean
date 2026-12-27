import TcpLayer.Effect.Output.Waits
import Library
import FictionetLayerTcp.Groups.output_Conn_arm_persist

/-! # `Conn::arm_persist`, the one place proofs read it

`arm_persist` sets or clears the persist timer: clears to `FAR` when data is
unacknowledged or neither text nor the FIN waits; copies the retransmit deadline
when ECN timer hold holds a due persist timer; arms at
`now.saturating_add persist_ms` when persist is `FAR` or due; and leaves `self`
unchanged otherwise.

`arm_persist_effect` states all five outcomes as `ArmPersistRun`. This is the
only file that unfolds `output.Conn.arm_persist`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Update only the persist timer of `self`. -/
abbrev withPersist (self : conn.Conn B E) (p : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      timers := { self.incarnation.timers with persist := p } } }

/-- What a run of `arm_persist` answers. -/
inductive ArmPersistRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | outstanding
      (unacked : self.incarnation.send.max ≠ self.incarnation.send.una) :
      ArmPersistRun self now (withPersist self seq.FAR)
  | cleared_empty {u : U64}
      (acked : self.incarnation.send.max = self.incarnation.send.una)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (none_waits : waitsWith self u = false) :
      ArmPersistRun self now (withPersist self seq.FAR)
  | ecn_hold {u : U64}
      (acked : self.incarnation.send.max = self.incarnation.send.una)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (waits : waitsWith self u = true)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok true)
      (hold : self.incarnation.ecn.timer_hold = true) :
      ArmPersistRun self now (withPersist self self.incarnation.timers.retransmit)
  | armed {u pms : U64} {due : Bool}
      (acked : self.incarnation.send.max = self.incarnation.send.una)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (waits : waitsWith self u = true)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok due)
      (not_hold : (self.incarnation.ecn.timer_hold && due) = false)
      (needs_arm : (decide (self.incarnation.timers.persist = seq.FAR) || due) = true)
      (pms_ok : output.Conn.persist_ms iR iM eR eM self = ok pms) :
      ArmPersistRun self now (withPersist self (core.num.U64.saturating_add now pms))
  | kept {u : U64} {due : Bool}
      (acked : self.incarnation.send.max = self.incarnation.send.una)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (waits : waitsWith self u = true)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok due)
      (not_hold : (self.incarnation.ecn.timer_hold && due) = false)
      (not_arm : (decide (self.incarnation.timers.persist = seq.FAR) || due) = false) :
      ArmPersistRun self now self

theorem arm_persist_to_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (h : output.Conn.arm_persist iR iM eR eM self now = ok out) :
    ArmPersistRun iR iM eR eM self now out := by
  unfold output.Conn.arm_persist at h
  by_cases acked : self.incarnation.send.max = self.incarnation.send.una
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr acked)] at h
    rw [← Library.ok_inj h]
    exact .outstanding acked
  rw [ite_eq_right (fun differ => bne_iff_ne.mp differ acked)] at h
  obtain ⟨w, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨unsent_ok⟩ := (waits_effect iR iM eR eM self w).mp hw
  split at h
  case isFalse none_waits =>
    rw [← Library.ok_inj h]
    exact .cleared_empty acked unsent_ok (Bool.eq_false_of_not_eq_true none_waits)
  rename_i waits
  obtain ⟨due, due_ok, h⟩ := Library.bind_ok_inv h
  split at h
  case isTrue hold =>
    rw [Bool.and_eq_true] at hold
    rw [← Library.ok_inj h]
    exact .ecn_hold acked unsent_ok waits (hold.2 ▸ due_ok) hold.1
  rename_i not_hold
  have not_hold := Bool.eq_false_of_not_eq_true not_hold
  split at h
  case isTrue needs_arm =>
    obtain ⟨pms, pms_ok, h⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h
    rw [← Library.ok_inj h]
    exact .armed acked unsent_ok waits due_ok not_hold needs_arm pms_ok
  case isFalse not_arm =>
    rw [← Library.ok_inj h]
    exact .kept acked unsent_ok waits due_ok not_hold (Bool.eq_false_of_not_eq_true not_arm)

theorem arm_persist_of_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : ArmPersistRun iR iM eR eM self now out) :
    output.Conn.arm_persist iR iM eR eM self now = ok out := by
  unfold output.Conn.arm_persist
  cases run with
  | outstanding unacked => rw [ite_eq_left (bne_iff_ne.mpr unacked)]
  | cleared_empty acked unsent_ok none_waits =>
    rw [ite_eq_right (fun differ => bne_iff_ne.mp differ acked), waits_of_unsent iR iM eR eM unsent_ok, bind_ok,
      none_waits]
    rfl
  | ecn_hold acked unsent_ok waits due_ok hold =>
    rw [ite_eq_right (fun differ => bne_iff_ne.mp differ acked), waits_of_unsent iR iM eR eM unsent_ok, bind_ok,
      waits, due_ok, bind_ok, hold]
    rfl
  | armed acked unsent_ok waits due_ok not_hold needs_arm pms_ok =>
    rw [ite_eq_right (fun differ => bne_iff_ne.mp differ acked), waits_of_unsent iR iM eR eM unsent_ok, bind_ok,
      waits, due_ok, bind_ok, not_hold, needs_arm, pms_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  | kept acked unsent_ok waits due_ok not_hold not_arm =>
    rw [ite_eq_right (fun differ => bne_iff_ne.mp differ acked), waits_of_unsent iR iM eR eM unsent_ok, bind_ok,
      waits, due_ok, bind_ok, not_hold, not_arm]
    rfl

/-- `ArmPersistRun` is deterministic. -/
theorem ArmPersistRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : ArmPersistRun iR iM eR eM self now r1)
    (h2 : ArmPersistRun iR iM eR eM self now r2) : r1 = r2 :=
  Library.ok_inj ((arm_persist_of_run iR iM eR eM h1).symm.trans (arm_persist_of_run iR iM eR eM h2))

/-- The effect lemma of `arm_persist`, the only proof that unfolds it. -/
theorem arm_persist_effect (self : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    output.Conn.arm_persist iR iM eR eM self now = ok out ↔
      ArmPersistRun iR iM eR eM self now out :=
  ⟨arm_persist_to_run iR iM eR eM, arm_persist_of_run iR iM eR eM⟩

end TcpEffect
