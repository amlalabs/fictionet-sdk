module

public import Http1ByteStream

public section

namespace HttpSpec.ByteStream

theorem evaluate_of_step {d e : Direction} {a : Action} {o : Result}
    (h : Step d a o e) : evaluate d a = some (o, e) := by
  cases h <;> simp_all [evaluate]

theorem step_of_evaluate {d e : Direction} {a : Action} {o : Result}
    (h : evaluate d a = some (o, e)) : Step d a o e := by
  cases a with
  | grant n =>
    simp only [evaluate] at h
    split at h
    · rename_i hp
      obtain ⟨hs, hf, hg, hn, hc, hl⟩ := hp
      cases h
      exact .grant d n hs hf hg hn hc hl
    · cases h
  | write l bs =>
    simp only [evaluate] at h
    split at h
    · cases h
    · rename_i token n hg
      split at h
      · cases h
      · rename_i he
        have he : token = l := by simpa using he
        subst token
        split at h
        · rename_i ht
          cases h
          exact .lateWrite d l n bs hg ht
        · rename_i ht
          have ht : d.sealed = false ∧ d.failure = none := by simpa using ht
          split at h
          · rename_i hb
            cases h
            exact .write d l n bs hg ht.1 ht.2 hb.1 hb.2
          · cases h
  | returnGrant l =>
    simp only [evaluate] at h
    split at h
    · cases h
    · rename_i token n hg
      split at h
      · rename_i he
        subst token
        cases h
        exact .returnGrant d l n hg
      · cases h
  | data n =>
    simp only [evaluate] at h
    split at h
    · rename_i hp
      obtain ⟨hf, he, hh, hn, hc, hl⟩ := hp
      cases h
      exact .data d n hf he hh hn hc hl
    · cases h
  | release l =>
    simp only [evaluate] at h
    split at h
    · cases h
    · rename_i token bs hh
      split at h
      · rename_i he
        subst token
        cases h
        exact .release d l bs hh
      · cases h
  | finish => cases h; exact .finish d
  | pollEnd =>
    simp only [evaluate] at h
    split at h
    · cases h
    · rename_i he
      have he : d.observedEnd = none := by simpa using he
      split at h
      · rename_i cause hf
        cases h
        exact .failedEnd d cause hf he
      · rename_i hf
        split at h
        · rename_i hp
          cases h
          exact .cleanEnd d hp.1 hf hp.2 he
        · cases h
  | fail cause =>
    simp only [evaluate] at h
    split at h
    · rename_i prior hf
      cases h
      exact .failAgain d cause prior hf
    · rename_i hf
      cases h
      exact .fail d cause hf

/-- A constructive witness that the provider obligations are satisfiable.
The reference includes ghost history; this is not the memory pipe refinement. -/
def reference (incarnation capacity : Nat) : Provider Direction where
  incarnation := incarnation
  capacity := capacity
  start := initial incarnation capacity
  call := evaluate
  relates := Eq

theorem reference_obligations (incarnation capacity : Nat) :
    Obligations (reference incarnation capacity) where
  start := rfl
  step := by
    intro st d a o st' hr hc
    change st = d at hr
    subst st
    exact ⟨st', step_of_evaluate hc, rfl⟩
  services := by
    intro st d a o d' hr hs
    change st = d at hr
    subst st
    exact ⟨o, d', d', evaluate_of_step hs, hs, rfl⟩

theorem initial_safe (incarnation capacity : Nat) : Safe (initial incarnation capacity) := by
  constructor <;> simp [initial, charged, heldBytes, promised]

theorem step_safe {d e : Direction} {a : Action} {o : Result}
    (hs : Safe d) (h : Step d a o e) : Safe e := by
  rcases hs with ⟨hb, hm, ha, hc, hg, hh, hd, hn⟩
  cases h <;> constructor <;>
    simp_all [charged, heldBytes, promised, fresh, List.append_assoc]
  all_goals try omega
  case grant.heldLease =>
    intro l bs hl
    have := (hh l bs hl).2.1
    omega
  case grant.distinct =>
    intro l n bs hl _ hheld
    subst l
    have := (hh _ _ hheld).2.1
    simp at this
  case data.grantLease =>
    intro l n hl
    have := (hg l n hl).2.1
    omega
  case data.heldLease =>
    constructor
    · omega
    · intro he
      simp_all
  case data.distinct =>
    intro l n hl he
    subst l
    have := (hg _ _ hl).2.1
    simp at this

theorem run_safe {d e : Direction} {xs : List (Action × Result)}
    (hs : Safe d) (h : Run d xs e) : Safe e := by
  induction h with
  | nil => exact hs
  | cons h _ ih => exact ih (step_safe hs h)

theorem delivered_prefix {d : Direction} (h : Safe d) : d.delivered <+: d.accepted := by
  exact ⟨d.pending ++ d.abandoned, by simpa [List.append_assoc] using h.bytes.symm⟩

theorem memory_bound {d e : Direction} {xs : List (Action × Result)}
    (h : Run (initial d.incarnation d.capacity) xs e) : charged e ≤ e.capacity :=
  (run_safe (initial_safe _ _) h).memory

theorem normal_end_complete {d : Direction} (h : Safe d)
    (he : d.observedEnd = some .normal) : d.accepted = d.delivered := (h.clean he).2

theorem step_capacity {d e : Direction} {a : Action} {o : Result}
    (h : Step d a o e) : e.capacity = d.capacity := by
  cases h <;> rfl

theorem step_incarnation {d e : Direction} {a : Action} {o : Result}
    (h : Step d a o e) : e.incarnation = d.incarnation := by
  cases h <;> rfl

theorem step_delivered {d e : Direction} {a : Action} {o : Result}
    (h : Step d a o e) : d.delivered <+: e.delivered := by
  cases h <;> simp [List.prefix_append]

theorem step_clean_end {d e : Direction} {a : Action} {o : Result}
    (h : Step d a o e) (he : d.observedEnd = some .normal) :
    e.observedEnd = some .normal := by
  cases h <;> simp_all

theorem release_preserves_trace {d e : Direction} {l : Lease} {o : Result}
    (h : Step d (.release l) o e) :
    e.accepted = d.accepted ∧ e.delivered = d.delivered ∧ e.observedEnd = d.observedEnd := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem release_once {d e : Direction} {l : Lease} {o : Result}
    (h : Step d (.release l) o e) : ¬ ∃ o' e', Step e (.release l) o' e' := by
  cases h
  rintro ⟨_, _, h⟩
  cases h
  contradiction

theorem grant_once {d e : Direction} {l : Lease} {o : Result}
    (h : Step d (.returnGrant l) o e) : ¬ ∃ o' e', Step e (.write l []) o' e' := by
  cases h
  rintro ⟨_, _, h⟩
  cases h <;> contradiction

theorem forward_isolation {p q : Pair} {a : Action} {o : Result}
    (ha : Directional a) (h : PairStep p true a o q) : q.reverse = p.reverse := by
  cases h with
  | forward => rfl
  | failure _ cause => exact False.elim (ha cause rfl)

theorem reverse_isolation {p q : Pair} {a : Action} {o : Result}
    (ha : Directional a) (h : PairStep p false a o q) : q.forward = p.forward := by
  cases h with
  | reverse => rfl
  | failure _ cause => exact False.elim (ha cause rfl)

theorem pair_memory {p q : Pair} {side : Bool} {a : Action} {o : Result}
    (hf : Safe p.forward) (hr : Safe p.reverse) (h : PairStep p side a o q) :
    charged q.forward + charged q.reverse ≤ p.forward.capacity + p.reverse.capacity := by
  cases h with
  | forward _ h =>
    have := (step_safe hf h).memory
    rw [step_capacity h] at this
    have := hr.memory
    dsimp only
    omega
  | reverse _ h =>
    have := (step_safe hr h).memory
    rw [step_capacity h] at this
    have := hf.memory
    dsimp only
    omega
  | failure _ _ h₁ h₂ =>
    have hfm := (step_safe hf h₁).memory
    have hrm := (step_safe hr h₂).memory
    rw [step_capacity h₁] at hfm
    rw [step_capacity h₂] at hrm
    exact Nat.add_le_add hfm hrm

theorem initial_pair_safe (incarnation forwardCapacity reverseCapacity : Nat) :
    PairSafe (initialPair incarnation forwardCapacity reverseCapacity) := by
  refine ⟨initial_safe _ _, initial_safe _ _, ?_⟩
  simp [initialPair, initial]

theorem pair_step_safe {p q : Pair} {side : Bool} {a : Action} {o : Result}
    (hs : PairSafe p) (h : PairStep p side a o q) : PairSafe q := by
  cases h with
  | forward _ h =>
    refine ⟨step_safe hs.forward h, hs.reverse, ?_⟩
    simpa only [step_incarnation h] using hs.separate
  | reverse _ h =>
    refine ⟨hs.forward, step_safe hs.reverse h, ?_⟩
    simpa only [step_incarnation h] using hs.separate
  | failure _ _ hf hr =>
    refine ⟨step_safe hs.forward hf, step_safe hs.reverse hr, ?_⟩
    simpa only [step_incarnation hf, step_incarnation hr] using hs.separate

theorem pair_run_safe {p q : Pair} {xs : List (Bool × Action × Result)}
    (hs : PairSafe p) (h : PairRun p xs q) : PairSafe q := by
  induction h with
  | nil => exact hs
  | cons h _ ih => exact ih (pair_step_safe hs h)

theorem pair_step_capacity {p q : Pair} {side : Bool} {a : Action} {o : Result}
    (h : PairStep p side a o q) :
    q.forward.capacity = p.forward.capacity ∧ q.reverse.capacity = p.reverse.capacity := by
  cases h with
  | forward _ h => exact ⟨step_capacity h, rfl⟩
  | reverse _ h => exact ⟨rfl, step_capacity h⟩
  | failure _ _ hf hr => exact ⟨step_capacity hf, step_capacity hr⟩

theorem pair_run_capacity {p q : Pair} {xs : List (Bool × Action × Result)}
    (h : PairRun p xs q) :
    q.forward.capacity = p.forward.capacity ∧ q.reverse.capacity = p.reverse.capacity := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    have hc := pair_step_capacity h
    exact ⟨ih.1.trans hc.1, ih.2.trans hc.2⟩

theorem pair_run_memory (incarnation forwardCapacity reverseCapacity : Nat)
    {q : Pair} {xs : List (Bool × Action × Result)}
    (h : PairRun (initialPair incarnation forwardCapacity reverseCapacity) xs q) :
    charged q.forward + charged q.reverse ≤ forwardCapacity + reverseCapacity := by
  have hs := pair_run_safe (initial_pair_safe incarnation forwardCapacity reverseCapacity) h
  have hm := Nat.add_le_add hs.forward.memory hs.reverse.memory
  have hc := pair_run_capacity h
  rw [hc.1, hc.2] at hm
  exact hm

theorem retired_releases_storage {d : Direction} (h : Retired d) : charged d = 0 := by
  rcases h with ⟨_, hp, hh, hg, _⟩
  simp [charged, heldBytes, promised, hp, hh, hg]

#print axioms step_safe
#print axioms evaluate_of_step
#print axioms step_of_evaluate
#print axioms reference_obligations
#print axioms run_safe
#print axioms delivered_prefix
#print axioms memory_bound
#print axioms normal_end_complete
#print axioms step_clean_end
#print axioms release_once
#print axioms forward_isolation
#print axioms reverse_isolation
#print axioms pair_memory
#print axioms pair_step_safe
#print axioms pair_run_safe
#print axioms pair_run_capacity
#print axioms pair_run_memory
#print axioms retired_releases_storage

end HttpSpec.ByteStream
