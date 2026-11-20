import DhcpClientTimer

/-! # The wake moment

`wakeOf` is the earliest clock reading at which the spec has a due timer
with no new input: `timerKind_isSome` says a timer is due exactly when the
clock has reached it. Every guard of `timerKind` depends on the state
but not on the clock, so no earlier reading has a due timer and every
later one does (RFC 2131 sections 4.1, 4.4.1 and 4.4.5).

`wake_spec`: the translated `wake` is `wakeOf` of the spec state. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient



/-- The earlier of two moments, either of which may be unset. -/
def soonest : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some x, none => some x
  | some x, some y => some (min x y)

theorem reached_soonest (now : Nat) (a b : Option Nat) :
    DhcpEngineSpec.reached now (soonest a b) = (DhcpEngineSpec.reached now a || DhcpEngineSpec.reached now b) := by
  cases a <;> cases b <;> simp [soonest, DhcpEngineSpec.reached]

theorem any_soonest (now : Nat) (a b : Option Nat) :
    (soonest a b).any (fun t => decide (t ≤ now)) =
      (a.any (fun t => decide (t ≤ now)) || b.any (fun t => decide (t ≤ now))) :=
  reached_soonest now a b

/-- The lease's deadlines `timerKind` acts on in the phase: expiry always,
T2 while BOUND or RENEWING, T1 while BOUND. -/
def leaseWake (s : DhcpEngineSpec.ClientState) : Option Nat :=
  match s.lease with
  | none => none
  | some l =>
    match s.phase with
    | .bound => soonest (soonest l.expires l.t2) l.t1
    | .renewing => soonest l.expires l.t2
    | _ => l.expires

/-- The moment an INFORM exchange gives up. -/
def informWake (s : DhcpEngineSpec.ClientState) : Option Nat :=
  match s.phase with
  | .informing => some (s.startedAt + 60000)
  | _ => none

/-- The choice and retransmission moments, with no candidate lease. -/
def idleWake (s : DhcpEngineSpec.ClientState) : Option Nat :=
  match s.phase with
  | .selecting => if s.offers.isEmpty then s.nextAt else soonest s.chooseAt s.nextAt
  | .bound => none
  | .informed => none
  | .stopped => none
  | _ => s.nextAt

/-- The earliest moment a timer is due with no new input. -/
def wakeOf (s : DhcpEngineSpec.ClientState) : Option Nat :=
  let w := soonest (leaseWake s) (informWake s)
  match s.candidate with
  | some x => soonest w x.lease.expires
  | none => soonest w (idleWake s)

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- A timer is due exactly when the clock has reached `wakeOf`. -/
theorem timerKind_isSome (c : DhcpEngineSpec.ClientConfig) (s : DhcpEngineSpec.ClientState) :
    (DhcpEngineSpec.timerKind c s).isSome = DhcpEngineSpec.reached s.now (wakeOf s) := by
  unfold wakeOf leaseWake informWake idleWake
  cases hl : s.lease with
  | none =>
    cases hc : s.candidate with
    | none =>
      cases hp : s.phase <;>
        simp only [reached_soonest] <;>
        simp [DhcpEngineSpec.timerKind, hl, hc, hp, DhcpEngineSpec.reached] <;>
        (try split_ifs) <;> simp_all [DhcpEngineSpec.reached, any_soonest]
    | some k =>
      cases hp : s.phase <;>
        simp only [reached_soonest] <;>
        simp [DhcpEngineSpec.timerKind, hl, hc, hp, DhcpEngineSpec.reached] <;>
        (try split_ifs) <;> simp_all [DhcpEngineSpec.reached, any_soonest]
  | some l =>
    cases hc : s.candidate with
    | none =>
      cases hp : s.phase <;>
        simp only [reached_soonest] <;>
        simp [DhcpEngineSpec.timerKind, hl, hc, hp, DhcpEngineSpec.reached] <;>
        (try split_ifs) <;> simp_all [DhcpEngineSpec.reached, any_soonest]
    | some k =>
      cases hp : s.phase <;>
        simp only [reached_soonest] <;>
        simp [DhcpEngineSpec.timerKind, hl, hc, hp, DhcpEngineSpec.reached] <;>
        (try split_ifs) <;> simp_all [DhcpEngineSpec.reached, any_soonest]

/-- So no timer is due before `wakeOf` and one is due from it on, whatever
the clock reads: the guards do not read the clock. -/
theorem due_iff (c : DhcpEngineSpec.ClientConfig) (s : DhcpEngineSpec.ClientState) (t : Nat) :
    (DhcpEngineSpec.timerKind c { s with now := t }).isSome ↔ ∃ w, wakeOf s = some w ∧ w ≤ t := by
  rw [timerKind_isSome]
  have : wakeOf { s with now := t } = wakeOf s := rfl
  rw [this]
  cases wakeOf s <;> simp [DhcpEngineSpec.reached]

theorem earliest_spec (x y : Option U64) :
    ∃ z, fictionet_core.Time.earliest x y = ok z ∧
      z.map (·.val) = soonest (x.map (·.val)) (y.map (·.val)) := by
  cases x with
  | none => exact ⟨_, rfl, by simp [soonest]⟩
  | some a =>
    cases y with
    | none => exact ⟨_, rfl, by simp [soonest]⟩
    | some b =>
      by_cases hab : a ≤ b
      · refine ⟨some a, by simp [fictionet_core.Time.earliest, hab], ?_⟩
        simp only [Option.map_some, soonest, Option.some.injEq]
        have : a.val ≤ b.val := hab
        omega
      · refine ⟨some b, by simp [fictionet_core.Time.earliest, hab], ?_⟩
        simp only [Option.map_some, soonest, Option.some.injEq]
        have : ¬ a.val ≤ b.val := hab
        omega

/-- A moment on the clock is the same value as a wake. -/
theorem moment_spec (x : Option U64) : moment x = ok x := by
  cases x <;> rfl

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig}

theorem lease_wake_spec {s : Client B OFFERS OUT} {xs : List (Output B)} :
    ∃ w, Client.lease_wake inst cl s = ok w ∧ w.map (·.val) = leaseWake (view msg s xs) := by
  unfold Client.lease_wake leaseWake
  simp only [moment_spec, bind_ok]
  cases hl : s.lease with
  | none => exact ⟨_, rfl, by simp [view, hl]⟩
  | some l =>
    cases hp : s.phase <;> simp only [view, hl, hp, phase, Option.map_some]
    case Bound =>
      obtain ⟨o, ho, hov⟩ := earliest_spec l.expires l.t2
      obtain ⟨w, hw, hwv⟩ := earliest_spec o l.t1
      exact ⟨w, by simp [ho, hw], by rw [hwv, hov]; rfl⟩
    case Renewing =>
      obtain ⟨w, hw, hwv⟩ := earliest_spec l.expires l.t2
      exact ⟨w, hw, by rw [hwv]; rfl⟩
    all_goals exact ⟨_, rfl, rfl⟩

theorem inform_wake_spec {s : Client B OFFERS OUT} {xs : List (Output B)}
    (hstart : s.started_at.val ≤ limit) :
    ∃ w, Client.inform_wake inst cl s = ok w ∧ w.map (·.val) = informWake (view msg s xs) := by
  unfold Client.inform_wake informWake
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.started_at) (y := 60000#u64)
    (by unfold limit at hstart; scalar_tac))
  cases hp : s.phase <;> simp [view, hp, phase, hi, hiv]

theorem idle_wake_spec {s : Client B OFFERS OUT} {xs : List (Output B)} (rows : OfferRows s) :
    ∃ w, Client.idle_wake inst cl s = ok w ∧ w.map (·.val) = idleWake (view msg s xs) := by
  have hlen := offers_length rows
  have hempty : ((offers s).map fun o => msg o.message).isEmpty =
      decide (s.offer_count.val = 0) := by
    rw [List.isEmpty_map, ← hlen]
    cases offers s <;> simp
  unfold Client.idle_wake idleWake
  simp only [moment_spec, bind_ok]
  cases hp : s.phase <;> simp only [view, hp, phase]
  case Selecting =>
    by_cases hz : s.offer_count.val = 0
    · have : ¬ s.offer_count > 0#usize := by scalar_tac
      simp [this, hempty, hz]
    · have : s.offer_count > 0#usize := by scalar_tac
      obtain ⟨w, hw, hwv⟩ := earliest_spec s.choose_at s.next_at
      exact ⟨w, by simp [this, hw], by simp [hwv, hempty, hz]⟩
  all_goals exact ⟨_, rfl, rfl⟩

/-- `wake` is `wakeOf` of the spec state: the earliest moment a timer is
due with no new input. -/
theorem wake_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hstart : s.started_at.val ≤ limit) :
    ∃ w, Client.wake inst cl s = ok w ∧ w.map (·.val) = wakeOf a := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  obtain ⟨o, ho, hov⟩ := lease_wake_spec (inst := inst) (cl := cl) (msg := msg) (s := s) (xs := xs)
  obtain ⟨o1, ho1, ho1v⟩ := inform_wake_spec (inst := inst) (cl := cl) (msg := msg) (xs := xs)
    hstart
  obtain ⟨w, hw, hwv⟩ := earliest_spec o o1
  unfold Client.wake wakeOf
  simp only [ho, ho1, hw, moment_spec, bind_ok]
  cases hc : s.candidate with
  | none =>
    obtain ⟨o2, ho2, ho2v⟩ := idle_wake_spec (inst := inst) (cl := cl) (msg := msg) (xs := xs)
      h.rows
    obtain ⟨z, hz, hzv⟩ := earliest_spec w o2
    refine ⟨z, by cases z <;> simp [ho2, hz], ?_⟩
    simp only [hzv, hwv, hov, ho1v, ho2v, view, hc, Option.map_none]
  | some k =>
    obtain ⟨z, hz, hzv⟩ := earliest_spec w k.expires
    refine ⟨z, by cases z <;> simp [hz], ?_⟩
    simp only [hzv, hwv, hov, ho1v, view, hc, Option.map_some, lease]

/-- With `wake_spec`: a timer is due exactly when the clock has reached the
moment `wake` gives. -/
theorem wake_due {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hstart : s.started_at.val ≤ limit) :
    ∃ w, Client.wake inst cl s = ok w ∧
      (DhcpEngineSpec.timerKind c a).isSome = DhcpEngineSpec.reached a.now (w.map (·.val)) := by
  obtain ⟨w, hw, hwv⟩ := wake_spec (inst := inst) (cl := cl) h hstart
  exact ⟨w, hw, by rw [hwv, timerKind_isSome]⟩

end Client

end DhcpClient

#print axioms DhcpClient.timerKind_isSome
#print axioms DhcpClient.due_iff
#print axioms DhcpClient.wake_spec
#print axioms DhcpClient.wake_due
