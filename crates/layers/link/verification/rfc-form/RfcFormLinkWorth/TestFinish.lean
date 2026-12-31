import RfcFormLinkWorth.TestWitness

/-! # The test witness: the install, the finish with the deferral, and `Rfc.Worth` failing

From a state `Ready` reads (no address, nothing owed, no test solicitation
can go), IP installs `xLl` at 0 with a valid lifetime of one second
(`eInstall`). Every step of it ends in a state `Good` reads (`install_good`)
and one exists (`ex_install`). With the deferral at 1000 the log is finished
from 1001 by `age 1001` and the report going up (`with_deferral_finishes`);
without it no log the law offers is (`not_recoverable`). So the law fails for
every config of `TestCfg` with a log that ends `Ready` (`worth_fails_of`). -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace TestWitness

open Logs

variable {c : Config}

/-! ## With the deferral: finished from 1001 -/

/-- What the install leaves: stuck, and nothing else owed. -/
structure Good (c : Config) (q : State) : Prop where
  stuck : Stuck c q
  owed : q.arp.owed = []
  table : q.arp.table = []
  clock : q.arp.clock ≤ 1000
  cache : ∀ a en, q.nd.cache a = some en → en.reach = .stale
  routers : ∀ a, q.nd.routers a = none
  owedUp : q.nd.owedUp = []
  missed : q.nd.missedDeadline = false

/-- With `xLl` alone under test, nothing is overdue by 1000, nor at a time
the solicitation was moved to. -/
theorem not_overdue (hc : TestCfg c) {n : NdState} {T : Nat} (hown : n.own = [ox])
    (hst : n.started xLl = 0)
    (hdt : n.dadTimes xLl = []) (hdr : n.dadRefused xLl = none) (hrc : n.retransChangedAt = 0)
    (hns : n.owedNs = []) (hna : n.owedNa = [])
    (hca : ∀ a en, n.cache a = some en → en.reach = .stale)
    (hr : ∀ a, n.routers a = none)
    (hT : T ≤ 1000 ∨ n.Moved T 1000 (fun _ => True)) : ¬ n.Overdue c T := by
  rintro ⟨-, ⟨a, d, h, hor⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -⟩ | ⟨s, hs, -⟩ | ⟨a, d, h, -⟩⟩
  · obtain ⟨rfl, rfl⟩ := test_only hown h
    rcases hor with ⟨-, hlt, hnm⟩ | ⟨h1, -⟩
    · simp only [hdt, hst, hrc, NdState.dadRetryAt, hdr, List.getLast?_nil, hc.slack] at hlt hnm
      rcases hT with hT | hT
      · have hlt' : max (max 0 0) 0 + 1000 < T := hlt
        simp at hlt'
        omega
      · exact hnm hT
    · rw [hc.transmits] at h1
      exact absurd h1 (by decide)
  · have := hca a en h
    rcases hor with ⟨h1, -⟩ | ⟨h1 | h1, -⟩ <;> rw [this] at h1 <;> cases h1
  · rw [hns] at h; cases h
  · rw [hna] at hs; cases hs
  · rw [hr] at h; cases h

/-- The state the deferral at 1000 leaves: no address was assigned. -/
def qD (q : State) : State :=
  { q.at 1000 with nd := { q.nd.withDeferral 1000 false with missedDeadline := false } }

theorem step_deferred (hc : TestCfg c) {q : State} (h : Good c q) :
    Step c q (.deferred 1000) (qD q) := by
  have hs := h.stuck
  refine ⟨h.clock, false, missedAt_false h.missed (not_overdue hc hs.own hs.started hs.dadTimes
    hs.dadRefused hs.retransChangedAt hs.owedNs hs.owedNa h.cache h.routers (Or.inl (Nat.le_refl _))),
    false, ?_, rfl⟩
  constructor
  · intro hf; cases hf
  · rintro ⟨a, ha⟩
    simp [NdState.assignedUnicast, hs.own, ox] at ha

/-- The report of `xLl`'s valid lifetime ending. -/
def rep : StackBoundary.AddressReport := .invalid xLl.toList

/-- The state `age 1001` leaves after the deferral: `xLl` gone, its report
owed. -/
def qA (c : Config) (q : State) : State :=
  { (qD q).at 1001 with nd := { (qD q).nd with
      own := []
      owedNa := filterAssignedNa [] (qD q).nd.owedNa
      owedUp := pushOwedUp c.maxOwedUp (qD q).nd.owedUp ([rep].map Up.report)
      missedDeadline := false } }

theorem ages : Ages 1001 [ox] [] [rep] := ⟨rfl, rfl⟩

theorem step_age (hc : TestCfg c) {q : State} (h : Good c q) :
    Step c (qD q) (.age 1001 [] [rep]) (qA c q) := by
  have hs := h.stuck
  have hmoved : (qD q).nd.Moved 1001 1000 (fun _ => True) := ⟨false, rfl, Nat.le_refl _, trivial⟩
  have hown : (qD q).nd.own = [ox] := hs.own
  refine ⟨by show 1000 ≤ 1001; decide, ?_, false, missedAt_false rfl
    (not_overdue hc (n := (qD q).nd) hs.own hs.started hs.dadTimes hs.dadRefused
      hs.retransChangedAt hs.owedNs hs.owedNa h.cache h.routers (Or.inr hmoved)), rfl⟩
  rw [hown]
  exact ages

/-- The state once the report went up. -/
def qU (c : Config) (q : State) : State :=
  { qA c q with nd := { (qA c q).nd with owedUp := [] ++ [] } }

theorem step_up (hc : TestCfg c) {q : State} (h : Good c q) :
    Step c (qA c q) (.up (.report rep)) (qU c q) := by
  have queued : (qA c q).nd.owedUp = [.report rep] := by
    show pushOwedUp c.maxOwedUp q.nd.owedUp ([rep].map Up.report) = _
    rw [h.owedUp, hc.owedUp]
    rfl
  refine ⟨[], [], queued, ?_⟩
  simp [hc.owedUp, qU]

theorem done_up {q : State} (h : Good c q) : Done c (qU c q) := by
  have hs := h.stuck
  refine ⟨⟨h.owed, fun ea hea => ?_⟩, rfl, rfl, fun _ => ⟨?_, hs.owedNs, ?_, ?_, h.routers, ?_⟩⟩
  · have ht : (qU c q).arp.table = [] := h.table
    rw [ht] at hea
    cases hea
  · show filterAssignedNa [] q.nd.owedNa = []
    rw [hs.owedNa]
    rfl
  · intro o ho
    cases ho
  · intro a en hen
    exact Or.inr (h.cache a en hen)
  · exact ⟨rfl, rfl⟩

/-- The extension from 1001 that finishes the log with the deferral. -/
def extA : List Ev := [.age 1001 [] [rep], .up (.report rep)]

/-- With the deferral, `age 1001` and the report going up finish the log. -/
theorem with_deferral_finishes (hc : TestCfg c) {q : State} (h : Good c q) :
    Step c q (.deferred 1000) (qD q) ∧
    ∃ q', Rfc.Runs (fun x => x = qD q) (Step c) extA q' ∧ Done c q' :=
  ⟨step_deferred hc h, _,
    .snoc (.snoc (log := []) (.nil (init := fun x => x = qD q) rfl) (step_age hc h)) (step_up hc h),
    done_up h⟩

/-! ## The install -/

/-- Before the install: no address, nothing owed, the clock at 0, and no
test solicitation can go. -/
structure Ready (c : Config) (q : State) : Prop where
  own : q.nd.own = []
  enabled : q.nd.ipv6Disabled = false
  retransChangedAt : q.nd.retransChangedAt = 0
  deferrals : ∀ x, q.nd.deferrals x = none
  owedNs : q.nd.owedNs = []
  owedNa : q.nd.owedNa = []
  noTest : NoTest c q.nd.vars
  owed : q.arp.owed = []
  table : q.arp.table = []
  clock : q.arp.clock = 0
  cache : ∀ a en, q.nd.cache a = some en → en.reach = .stale
  routers : ∀ a, q.nd.routers a = none
  owedUp : q.nd.owedUp = []
  missed : q.nd.missedDeadline = false

theorem ready_not_overdue {q : State} (h : Ready c q) (T : Nat) : ¬ q.nd.Overdue c T := by
  rintro ⟨-, ⟨a, d, ht, -⟩ | ⟨a, en, hen, hor⟩ | ⟨a, act, hm, -⟩ | ⟨s, hs, -⟩ | ⟨a, d, hr, -⟩⟩
  · unfold NdState.test at ht; simp [h.own] at ht
  · have := h.cache a en hen
    rcases hor with ⟨h1, -⟩ | ⟨h1 | h1, -⟩ <;> rw [this] at h1 <;> cases h1
  · rw [h.owedNs] at hm; cases hm
  · rw [h.owedNa] at hs; cases hs
  · rw [h.routers] at hr; cases hr

/-- IP installs `xLl` at 0, valid for one second. -/
def eInstall : Ev := .request 0 (.install xLl.toList false none (some 1)) [ox] []

theorem install_good {q q' : State} (hq : Ready c q) (h : Step c q eInstall q') : Good c q' := by
  obtain ⟨-, m, hm, ⟨-, hown', -, -⟩ | ⟨-, -, nonce, -, -, rfl⟩⟩ := h
  · rw [hq.own] at hown'; cases hown'
  · have hm0 := missed_false hm hq.missed (ready_not_overdue hq 0)
    subst hm0
    refine ⟨⟨rfl, hq.enabled, ?_, ?_, ?_, hq.retransChangedAt, hq.deferrals, hq.owedNs, ?_,
      hq.noTest⟩, hq.owed, hq.table, Nat.zero_le _, hq.cache, hq.routers, ?_, rfl⟩
    · simp
    · simp
    · simp
    · simp [filterAssignedNa, hq.owedNa]
    · simp [hq.owedUp]

theorem ex_install (hc : TestCfg c) {q : State} (hq : Ready c q) : ∃ q', Step c q eInstall q' := by
  have h1 : missedAt c q.nd 0 false := missedAt_false hq.missed (ready_not_overdue hq 0)
  have h2 : AddressRequestAllowed c.transmits 0 q.nd.own
      (.install xLl.toList false none (some 1)) [ox] [] := by
    refine Or.inl ⟨xLl, rfl, by decide, by decide, by decide, ?_⟩
    simp [NeedsDad, hc.transmits, without, hq.own, ox, expiration, Host.lifetimeOf]
  refine ⟨_, Nat.le_of_eq hq.clock, false, h1, Or.inr ⟨h2, ?_,
    Exists.intro none ⟨fun v h => absurd h (by simp), fun _ => rfl, rfl⟩⟩⟩
  refine ⟨hq.enabled, ⟨xLl, rfl, by decide, by decide, by decide⟩, Or.inl hc.lifetimes, Or.inl ?_⟩
  rw [hc.room6]
  rfl

/-! ## `Rfc.Worth` fails -/

/-- **`Rfc.Worth` fails** for a config of `TestCfg` after a log `l₀` every
run of which ends `Ready`: the deferral at 1000 after the install lets the
log be finished from 1001, but no `es` the law allows does. -/
theorem worth_fails_of (hc : TestCfg c) {l₀ : List Ev}
    (hready : ∀ q, Rfc.Runs (fun q => q = State.initial c) (Step c) l₀ q → Ready c q)
    (hruns : ∃ q, Rfc.Runs (fun q => q = State.initial c) (Step c) l₀ q) : ¬ (rfc c).Worth := by
  rintro ⟨-, hw⟩
  have hgood : ∀ q, Rfc.Runs (fun q => q = State.initial c) (Step c) (l₀ ++ [eInstall]) q →
      Good c q := by
    intro q h
    obtain ⟨q0, h0, s1⟩ := runs_last h
    exact install_good (hready q0 h0) s1
  obtain ⟨q0, hrun0⟩ := hruns
  obtain ⟨q, s1⟩ := ex_install hc (hready q0 hrun0)
  have hrun : Rfc.Runs (fun q => q = State.initial c) (Step c) (l₀ ++ [eInstall]) q :=
    .snoc hrun0 s1
  obtain ⟨hstep, q', hext, hdone⟩ := with_deferral_finishes hc (hgood q hrun)
  have hrec : (rfc c).Recoverable ((l₀ ++ [eInstall]) ++ [.deferred 1000]) 1001 := by
    refine ⟨extA, ?_, ?_, q', runs_append (.snoc hrun hstep) hext, hdone⟩
    · intro e he
      simp only [extA, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [Rfc.Own, rfc, Rfc.ofSteps]
    · intro e he T hT
      simp only [extA, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp [rfc, Rfc.ofSteps] at hT
        omega
      · simp [rfc, Rfc.ofSteps] at hT
  obtain ⟨es, hes, hrec'⟩ :=
    hw (l₀ ++ [eInstall]) (.deferred 1000) 1000 1001 ⟨1000, rfl⟩ rfl (by decide) hrec
  exact not_recoverable_of (I := Inv c) (fun _ _ _ hi ha hs => step_inv hc hi ha hs)
    (fun _ hi => inv_not_done hi) (fun q h => Or.inr (hgood q h).stuck) es hes hrec'

end TestWitness
end Calls
end Link
