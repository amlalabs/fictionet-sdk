import FictionetLayerTcp.Groups.output_SWS_OVERRIDE_MS
import Library

/-! # `Conn::arm_persist`, the one place proofs read it

`arm_persist` sets or clears the persist timer: clears to `FAR` when data is
in flight, ECN timer hold holds a nonzero window, or nothing is unsent; copies
the retransmit deadline when ECN timer hold holds a due persist timer; arms at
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

/-- Early-clear guard of `arm_persist`. -/
def armPersistClearGuard (self : conn.Conn B E) : Bool :=
  (self.incarnation.send.max != self.incarnation.send.una) ||
    (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))

/-- What a run of `arm_persist` answers. -/
inductive ArmPersistRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | cleared_guard
      (guard : armPersistClearGuard self = true) :
      ArmPersistRun self now (withPersist self seq.FAR)
  | cleared_empty
      (no_guard : armPersistClearGuard self = false)
      (unsent_zero : conn.Conn.unsent iR iM eR eM self = ok 0#u64) :
      ArmPersistRun self now (withPersist self seq.FAR)
  | ecn_hold {u : U64}
      (no_guard : armPersistClearGuard self = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (unsent_pos : u ≠ 0#u64)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok true)
      (hold : self.incarnation.ecn.timer_hold = true) :
      ArmPersistRun self now (withPersist self self.incarnation.timers.retransmit)
  | armed {u pms : U64} {due : Bool}
      (no_guard : armPersistClearGuard self = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (unsent_pos : u ≠ 0#u64)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok due)
      (not_hold : (self.incarnation.ecn.timer_hold && due) = false)
      (needs_arm : (decide (self.incarnation.timers.persist = seq.FAR) || due) = true)
      (pms_ok : output.Conn.persist_ms iR iM eR eM self = ok pms) :
      ArmPersistRun self now (withPersist self (core.num.U64.saturating_add now pms))
  | kept {u : U64} {due : Bool}
      (no_guard : armPersistClearGuard self = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok u)
      (unsent_pos : u ≠ 0#u64)
      (due_ok : seq.reached self.incarnation.timers.persist now = ok due)
      (not_hold : (self.incarnation.ecn.timer_hold && due) = false)
      (not_arm : (decide (self.incarnation.timers.persist = seq.FAR) || due) = false) :
      ArmPersistRun self now self

/-- `ArmPersistRun` is deterministic. -/
theorem ArmPersistRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : ArmPersistRun iR iM eR eM self now r1)
    (h2 : ArmPersistRun iR iM eR eM self now r2) : r1 = r2 := by
  match h1, h2 with
  | .cleared_guard .., .cleared_guard .. => rfl
  | .cleared_guard .., .cleared_empty ..
  | .cleared_empty .., .cleared_guard .. => rfl
  | .cleared_guard (guard := hg), .ecn_hold (no_guard := hn) ..
  | .cleared_guard (guard := hg), .armed (no_guard := hn) ..
  | .cleared_guard (guard := hg), .kept (no_guard := hn) ..
  | .ecn_hold (no_guard := hn) .., .cleared_guard (guard := hg)
  | .armed (no_guard := hn) .., .cleared_guard (guard := hg)
  | .kept (no_guard := hn) .., .cleared_guard (guard := hg) =>
    rw [hg] at hn; cases hn
  | .cleared_empty .., .cleared_empty .. => rfl
  | .cleared_empty (unsent_zero := hu1) .., .ecn_hold (unsent_ok := hu2) (unsent_pos := hp) ..
  | .cleared_empty (unsent_zero := hu1) .., .armed (unsent_ok := hu2) (unsent_pos := hp) ..
  | .cleared_empty (unsent_zero := hu1) .., .kept (unsent_ok := hu2) (unsent_pos := hp) ..
  | .ecn_hold (unsent_ok := hu2) (unsent_pos := hp) .., .cleared_empty (unsent_zero := hu1) ..
  | .armed (unsent_ok := hu2) (unsent_pos := hp) .., .cleared_empty (unsent_zero := hu1) ..
  | .kept (unsent_ok := hu2) (unsent_pos := hp) .., .cleared_empty (unsent_zero := hu1) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    exact absurd hu2.symm hp
  | .ecn_hold .., .ecn_hold .. => rfl
  | .ecn_hold (due_ok := hd1) (hold := hh) .., .armed (due_ok := hd2) (not_hold := hnh) ..
  | .ecn_hold (due_ok := hd1) (hold := hh) .., .kept (due_ok := hd2) (not_hold := hnh) ..
  | .armed (due_ok := hd2) (not_hold := hnh) .., .ecn_hold (due_ok := hd1) (hold := hh) ..
  | .kept (due_ok := hd2) (not_hold := hnh) .., .ecn_hold (due_ok := hd1) (hold := hh) .. =>
    rw [hd1, Result.ok.injEq] at hd2
    subst hd2
    rw [hh] at hnh
    cases hnh
  | .armed (pms_ok := hp1) .., .armed (pms_ok := hp2) .. =>
    rw [hp1, Result.ok.injEq] at hp2
    subst hp2
    rfl
  | .armed (due_ok := hd1) (needs_arm := ha) .., .kept (due_ok := hd2) (not_arm := hna) ..
  | .kept (due_ok := hd2) (not_arm := hna) .., .armed (due_ok := hd1) (needs_arm := ha) .. =>
    rw [hd1, Result.ok.injEq] at hd2
    subst hd2
    rw [ha] at hna
    cases hna
  | .kept .., .kept .. => rfl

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
    obtain ⟨u, hu, h1⟩ := Library.bind_ok_inv h
    by_cases hu0 : u = 0#u64
    · subst hu0
      simp only [↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact .cleared_empty hg hu
    · simp only [hu0, ↓reduceIte] at h1
      obtain ⟨due, hdue, h2⟩ := Library.bind_ok_inv h1
      cases hhd : (self.incarnation.ecn.timer_hold && due) with
      | true =>
        simp only [hhd, ↓reduceIte, Result.ok.injEq] at h2
        subst h2
        simp only [Bool.and_eq_true] at hhd
        obtain ⟨hecn, hdt⟩ := hhd
        subst hdt
        exact .ecn_hold hg hu hu0 hdue hecn
      | false =>
        simp only [hhd, Bool.false_eq_true, ↓reduceIte] at h2
        cases harm : (decide (self.incarnation.timers.persist = seq.FAR) || due) with
        | true =>
          simp only [harm, ↓reduceIte] at h2
          obtain ⟨pms, hpms, h3⟩ := Library.bind_ok_inv h2
          simp only [lift, bind_ok, Result.ok.injEq] at h3
          subst h3
          exact .armed hg hu hu0 hdue hhd harm hpms
        | false =>
          simp only [harm, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
          subst h2
          exact .kept hg hu hu0 hdue hhd harm

theorem arm_persist_of_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : ArmPersistRun iR iM eR eM self now out) :
    output.Conn.arm_persist iR iM eR eM self now = ok out := by
  unfold output.Conn.arm_persist
  match run with
  | .cleared_guard (guard := hg) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = true := hg
    simp only [hg', ↓reduceIte]
  | .cleared_empty (no_guard := hg) (unsent_zero := hu) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [hu, bind_ok]
    simp only [↓reduceIte]
  | .ecn_hold (no_guard := hg) (unsent_ok := hu) (unsent_pos := hu0) (due_ok := hdue)
      (hold := hecn) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [hu, bind_ok]
    simp only [hu0, ↓reduceIte]
    rw [hdue, bind_ok, hecn]
    simp only [Bool.and_true, ↓reduceIte]
  | .armed (no_guard := hg) (unsent_ok := hu) (unsent_pos := hu0) (due_ok := hdue)
      (not_hold := hhd) (needs_arm := harm) (pms_ok := hpms) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [hu, bind_ok]
    simp only [hu0, ↓reduceIte]
    rw [hdue, bind_ok]
    simp only [hhd, Bool.false_eq_true, ↓reduceIte, harm]
    rw [hpms, bind_ok]
    simp only [lift, bind_ok]
  | .kept (no_guard := hg) (unsent_ok := hu) (unsent_pos := hu0) (due_ok := hdue)
      (not_hold := hhd) (not_arm := harm) =>
    have hg' : ((self.incarnation.send.max != self.incarnation.send.una) ||
        (self.incarnation.ecn.timer_hold && (self.incarnation.send.window != 0#u64))) = false := hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    rw [hu, bind_ok]
    simp only [hu0, ↓reduceIte]
    rw [hdue, bind_ok]
    simp only [hhd, Bool.false_eq_true, ↓reduceIte, harm]

/-- The effect lemma of `arm_persist`, the only proof that unfolds it. -/
theorem arm_persist_effect (self : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    output.Conn.arm_persist iR iM eR eM self now = ok out ↔
      ArmPersistRun iR iM eR eM self now out :=
  ⟨arm_persist_to_run iR iM eR eM, arm_persist_of_run iR iM eR eM⟩

end TcpEffect
