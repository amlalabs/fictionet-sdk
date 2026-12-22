import FictionetLayerTcp.Groups.output_SWS_OVERRIDE_MS
import TcpLayer.Effect.Output.Waits
import Library
import FictionetLayerTcp.Groups.output_Conn_arm_persist

/-! # `Conn::arm_persist`, the one place proofs read it

`arm_persist` sets or clears the persist timer: clears to `FAR` when data is
unacknowledged, ECN timer hold holds a nonzero window, or neither text nor the
FIN waits; copies the retransmit deadline when ECN timer hold holds a due
persist timer; arms at `now.saturating_add persist_ms` when persist is `FAR` or
due; and leaves `self` unchanged otherwise.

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

/-- Early-clear guard of `arm_persist`. -/
def armPersistClearGuard (self : conn.Conn B E) : Bool :=
  (self.incarnation.send.max != self.incarnation.send.una) ||
    (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))

/-- What a run of `arm_persist` answers. -/
inductive ArmPersistRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | cleared_guard
      (guard : armPersistClearGuard self = true) :
      ArmPersistRun self now (withPersist self seq.FAR)
  | cleared_empty {u : U64}
      (no_guard : armPersistClearGuard self = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (none_waits : waitsWith self u = false) :
      ArmPersistRun self now (withPersist self seq.FAR)
  | ecn_hold {u : U64}
      (no_guard : armPersistClearGuard self = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (waits : waitsWith self u = true)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok true)
      (hold : self.incarnation.ecn.timer_hold = true) :
      ArmPersistRun self now (withPersist self self.incarnation.timers.retransmit)
  | armed {u pms : U64} {due : Bool}
      (no_guard : armPersistClearGuard self = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (waits : waitsWith self u = true)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok due)
      (not_hold : (self.incarnation.ecn.timer_hold && due) = false)
      (needs_arm : (decide (self.incarnation.timers.persist = seq.FAR) || due) = true)
      (pms_ok : output.Conn.persist_ms iR iM eR eM self = ok pms) :
      ArmPersistRun self now (withPersist self (core.num.U64.saturating_add now pms))
  | kept {u : U64} {due : Bool}
      (no_guard : armPersistClearGuard self = false)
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
  cases hg : armPersistClearGuard self with
  | true =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = true := hg
    simp only [hg', ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .cleared_guard hg
  | false =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨w, hw, h1⟩ := Library.bind_ok_inv h
    obtain ⟨hu⟩ := (waits_effect iR iM eR eM self w).mp hw
    rename_i u
    rcases Bool.eq_false_or_eq_true (waitsWith self u) with hwaits | hwaits
    case inr =>
      simp only [hwaits, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact .cleared_empty hg hu hwaits
    case inl =>
      simp only [hwaits, ↓reduceIte] at h1
      obtain ⟨due, hdue, h2⟩ := Library.bind_ok_inv h1
      cases hhd : (self.incarnation.ecn.timer_hold && due) with
      | true =>
        simp only [hhd, ↓reduceIte, Result.ok.injEq] at h2
        subst h2
        simp only [Bool.and_eq_true] at hhd
        obtain ⟨hecn, hdt⟩ := hhd
        subst hdt
        exact .ecn_hold hg hu hwaits hdue hecn
      | false =>
        simp only [hhd, Bool.false_eq_true, ↓reduceIte] at h2
        cases harm : (decide (self.incarnation.timers.persist = seq.FAR) || due) with
        | true =>
          simp only [harm, ↓reduceIte] at h2
          obtain ⟨pms, hpms, h3⟩ := Library.bind_ok_inv h2
          simp only [lift, bind_ok, Result.ok.injEq] at h3
          subst h3
          exact .armed hg hu hwaits hdue hhd harm hpms
        | false =>
          simp only [harm, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
          subst h2
          exact .kept hg hu hwaits hdue hhd harm

theorem arm_persist_of_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : ArmPersistRun iR iM eR eM self now out) :
    output.Conn.arm_persist iR iM eR eM self now = ok out := by
  unfold output.Conn.arm_persist
  match run with
  | .cleared_guard (guard := hg) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = true := hg
    simp only [hg', ↓reduceIte]
  | .cleared_empty (no_guard := hg) (unsent_ok := hu) (none_waits := hw) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [waits_of_unsent iR iM eR eM hu, bind_ok]
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
  | .ecn_hold (no_guard := hg) (unsent_ok := hu) (waits := hu0) (due_ok := hdue)
      (hold := hecn) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [waits_of_unsent iR iM eR eM hu, bind_ok]
    simp only [hu0, ↓reduceIte]
    rw [hdue, bind_ok, hecn]
    simp only [Bool.and_true, ↓reduceIte]
  | .armed (no_guard := hg) (unsent_ok := hu) (waits := hu0) (due_ok := hdue)
      (not_hold := hhd) (needs_arm := harm) (pms_ok := hpms) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [waits_of_unsent iR iM eR eM hu, bind_ok]
    simp only [hu0, ↓reduceIte]
    rw [hdue, bind_ok]
    simp only [hhd, Bool.false_eq_true, ↓reduceIte, harm]
    rw [hpms, bind_ok]
    simp only [lift, bind_ok]
  | .kept (no_guard := hg) (unsent_ok := hu) (waits := hu0) (due_ok := hdue)
      (not_hold := hhd) (not_arm := harm) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [waits_of_unsent iR iM eR eM hu, bind_ok]
    simp only [hu0, ↓reduceIte]
    rw [hdue, bind_ok]
    simp only [hhd, Bool.false_eq_true, ↓reduceIte, harm]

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
