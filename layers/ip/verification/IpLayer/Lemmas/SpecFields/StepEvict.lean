import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6

/-! # `evictReasm4` and `evictReasm6` as `frag4` and `frag6` after the eviction (#438)

An eviction step from `q` is the step that takes a fragment of a new datagram from
`q.evict old`, the state with `old`'s reassembly removed, when every resource of `q` was
in use and `old` was begun earliest: `step_evict4_iff`, `step_evict6_iff`. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- `q` without the reassembly of `old`. -/
def State.evict (q : State) (old : Key) : State :=
  { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ old)) }

theorem filter_fresh_self {l : List (Key × Reassembly)} {k : Key} (fresh : ∀ r, (k, r) ∉ l) :
    l.filter (fun e => decide (e.1 ≠ k)) = l := by
  apply List.filter_eq_self.mpr
  intro e he
  have hne : e.1 ≠ k := fun h => fresh e.2 (by rw [← h]; exact he)
  simpa using hne

theorem evict_fresh {q : State} {old k : Key} (fresh : ∀ r, (k, r) ∉ q.reasm) :
    ∀ r, (k, r) ∉ (q.evict old).reasm :=
  fun r hm => fresh r (List.mem_filter.mp hm).1

/-- The conditions under which `old` gives way to the new datagram of key `k`. -/
structure EvictCond (q : State) (k old : Key) : Prop where
  fresh : ∀ r, (k, r) ∉ q.reasm
  full : q.slots ≤ q.reasm.length
  oldest : OldestUnfinished q old

/-- `evictReasm4` is `frag4` from `q.evict old` under `EvictCond`. -/
theorem step_evict4_iff {cfg : HostConfig} {ch : Choices} {q q' : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {old : Key} :
    Step cfg ch q (.evictReasm4 now p link old) q' ↔
      EvictCond q (Host.key4 p) old ∧ Step cfg ch (q.evict old) (.frag4 now p link) q' := by
  constructor
  · intro hs
    obtain ⟨hheld, hwf, hcl, had, hnw, hal, hfresh, hfull, hold, hnext⟩ := hs
    refine ⟨⟨hfresh, hfull, hold⟩, hheld, hwf, hcl, had, hnw, hal, _,
      Or.inl ⟨evict_fresh hfresh, rfl⟩, ?_⟩
    have hrest : (q.evict old).reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) =
        q.reasm.filter (fun e => decide (e.1 ≠ old)) := filter_fresh_self (evict_fresh hfresh)
    simp only [State.evict] at hrest ⊢
    rw [hrest]
    exact hnext
  · rintro ⟨⟨hfresh, hfull, hold⟩, hheld, hwf, hcl, had, hnw, hal, r', hentry, hnext⟩
    have hrest : (q.evict old).reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) =
        q.reasm.filter (fun e => decide (e.1 ≠ old)) := filter_fresh_self (evict_fresh hfresh)
    rcases hentry with ⟨_, rfl⟩ | ⟨r, hm, _⟩
    · refine ⟨hheld, hwf, hcl, had, hnw, hal, hfresh, hfull, hold, ?_⟩
      simp only [State.evict] at hrest hnext
      rw [hrest] at hnext
      exact hnext
    · exact absurd hm (evict_fresh hfresh r)

/-- `evictReasm6` is `frag6` from `q.evict old` under `EvictCond`. -/
theorem step_evict6_iff {cfg : HostConfig} {ch : Choices} {q q' : State} {now : Nat}
    {p : List UInt8} {group : Bool} {position field : Nat} {old : Key} :
    Step cfg ch q (.evictReasm6 now p group position field old) q' ↔
      EvictCond q (Key.v6 (source6 p) (destination6 p) (fragId p position)) old ∧
        Step cfg ch (q.evict old) (.frag6 now p group position field) q' := by
  constructor
  · intro hs
    obtain ⟨hheld, hwf, had, hwalk, hqueue, hfresh, hfull, hold, hnext⟩ := hs
    refine ⟨⟨hfresh, hfull, hold⟩, hheld, hwf, had, hwalk, hqueue, _,
      Or.inl ⟨evict_fresh hfresh, rfl⟩, ?_⟩
    have hrest : (q.evict old).reasm.filter
        (fun e => decide (e.1 ≠ Key.v6 (source6 p) (destination6 p) (fragId p position))) =
        q.reasm.filter (fun e => decide (e.1 ≠ old)) := filter_fresh_self (evict_fresh hfresh)
    simp only [State.evict] at hrest ⊢
    rw [hrest]
    exact hnext
  · rintro ⟨⟨hfresh, hfull, hold⟩, hheld, hwf, had, hwalk, hqueue, r', hentry, hnext⟩
    have hrest : (q.evict old).reasm.filter
        (fun e => decide (e.1 ≠ Key.v6 (source6 p) (destination6 p) (fragId p position))) =
        q.reasm.filter (fun e => decide (e.1 ≠ old)) := filter_fresh_self (evict_fresh hfresh)
    rcases hentry with ⟨_, rfl⟩ | ⟨r, hm, _⟩
    · refine ⟨hheld, hwf, had, hwalk, hqueue, hfresh, hfull, hold, ?_⟩
      simp only [State.evict] at hrest hnext
      rw [hrest] at hnext
      exact hnext
    · exact absurd hm (evict_fresh hfresh r)

/-- The event that takes an IPv4 fragment `p` in at `t`: `frag4`, or `evictReasm4` when it
takes the place of another reassembly. -/
def Frag4Ev (t : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (ev : Ev) : Prop :=
  ev = .frag4 t p link ∨ ∃ old, ev = .evictReasm4 t p link old

/-- The IPv6 form of `Frag4Ev`. -/
def Frag6Ev (t : Nat) (p : List UInt8) (group : Bool) (position field : Nat) (ev : Ev) : Prop :=
  ev = .frag6 t p group position field ∨ ∃ old, ev = .evictReasm6 t p group position field old

/-- What `whole` reads of an event that takes an IPv4 fragment in. -/
theorem Frag4Ev.io {cfg : HostConfig} {ch : Choices} {t : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {ev : Ev} (h : Frag4Ev t p link ev) :
    (whole cfg ch).below ev = [.input (.ipv4 p link)] ∧ (whole cfg ch).above ev = [] ∧
      (whole cfg ch).up ev = [] ∧ (whole cfg ch).down ev = [] ∧ (whole cfg ch).time ev = some t := by
  rcases h with rfl | ⟨old, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What `whole` reads of an event that takes an IPv6 fragment in. -/
theorem Frag6Ev.io {cfg : HostConfig} {ch : Choices} {t : Nat} {p : List UInt8} {group : Bool}
    {position field : Nat} {ev : Ev} (h : Frag6Ev t p group position field ev) :
    (whole cfg ch).below ev = [.input (.ipv6 p group)] ∧ (whole cfg ch).above ev = [] ∧
      (whole cfg ch).up ev = [] ∧ (whole cfg ch).down ev = [] ∧ (whole cfg ch).time ev = some t := by
  rcases h with rfl | ⟨old, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end FictionetSpec.Ip.Host.Whole
