import RfcFormLinkWorth.Runs
import RfcFormLinkWorth.TestWitness

/-! # The log of the test witness, and `Rfc.Worth` failing

IP installs `xLl` at 0 with a valid lifetime of one second. Every run of
this log ends in a state `Good` reads (`l_good`), and one exists (`l_runs`).
With the deferral at 1000 the log is finished from 1001 by `age 1001` and
the report going up (`with_deferral_finishes`); without it no log the law
offers is (`not_recoverable`). So the law fails for `k bare mtu` whenever it
can send no test solicitation (`worth_fails`), on a bare IP medium
(`worth_fails_bare`) and on Ethernet with a starting link MTU of 0
(`worth_fails_mtu`). -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace TestWitness

open Logs

variable {bare : Bool} {mtu : Nat}

/-! ## Without the deferral -/

/-- Admissible steps from a stuck state never finish. -/
theorem runs_inv (hbad : NoTest bare mtu) {q q' : State} {xs : List Ev} (hq : Inv bare mtu q)
    (hadm : ∀ e ∈ xs, Admissible bare mtu e)
    (hr : Rfc.Runs (fun x => x = q) (Step (k bare mtu)) xs q') : Inv bare mtu q' := by
  induction hr with
  | nil h => subst h; exact hq
  | snoc r s ih =>
    exact step_inv hbad (ih fun e he => hadm e (List.mem_append_left _ he))
      (hadm _ (List.mem_append_right _ (List.mem_singleton_self _))) s

/-- Without the deferral, no log `l ++ es` the law offers can be finished
from 1001, when every run of `l` ends stuck. -/
theorem not_recoverable (hbad : NoTest bare mtu) {l : List Ev}
    (hl : ∀ q, Rfc.Runs (fun q => q = State.initial (k bare mtu)) (Step (k bare mtu)) l q →
      Stuck bare mtu q) (es : List Ev)
    (hes : ∀ e ∈ es, (rfc (k bare mtu)).Own e ∧
      (((rfc (k bare mtu)).time e = some 1000 ∧ (rfc (k bare mtu)).Waits (.deferred 1000) e) ∨
        ((rfc (k bare mtu)).time e = none ∧ (rfc (k bare mtu)).up e = [] ∧
          (rfc (k bare mtu)).down e = []))) :
    ¬ (rfc (k bare mtu)).Recoverable (l ++ es) 1001 := by
  rintro ⟨ext, hown, hfrom, q', hrun, hdone⟩
  rw [List.append_assoc] at hrun
  obtain ⟨q, hlq, hrest⟩ := runs_split hrun
  refine inv_not_done (runs_inv hbad (Or.inr (hl q hlq)) ?_ hrest) hdone
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨ho, h⟩ := hes e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · exact ⟨ho, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact ⟨ho, Or.inl h1⟩
  · refine ⟨hown e he, ?_⟩
    cases h : (rfc (k bare mtu)).time e with
    | none => exact Or.inl rfl
    | some T => exact Or.inr (Or.inl ⟨T, rfl, hfrom e he T h⟩)

/-! ## With the deferral: finished from 1001 -/

/-- What the install leaves: stuck, and nothing else owed. -/
structure Good (bare : Bool) (mtu : Nat) (q : State) : Prop where
  stuck : Stuck bare mtu q
  owed : q.arp.owed = []
  table : q.arp.table = []
  clock : q.arp.clock ≤ 1000
  cache : ∀ a, q.nd.cache a = none
  routers : ∀ a, q.nd.routers a = none
  owedUp : q.nd.owedUp = []
  missed : q.nd.missedDeadline = false

theorem missedAt_false {c : Config} {n : NdState} {T : Nat} (hmd : n.missedDeadline = false)
    (h : ¬ n.Overdue c T) : missedAt c n T false := by
  simp [missedAt, hmd, h]

theorem missed_false {c : Config} {n : NdState} {t : Nat} {m : Bool} (hm : missedAt c n t m)
    (hmd : n.missedDeadline = false) (h : ¬ n.Overdue c t) : m = false := by
  cases m
  · rfl
  · exact absurd (hm.mp rfl) (by simp [hmd, h])

/-- With `xLl` alone under test, nothing is overdue by 1000, nor at a time
the solicitation was moved to. -/
theorem not_overdue {n : NdState} {T : Nat} (hown : n.own = [ox]) (hst : n.started xLl = 0)
    (hdt : n.dadTimes xLl = []) (hdr : n.dadRefused xLl = none) (hrc : n.retransChangedAt = 0)
    (hns : n.owedNs = []) (hna : n.owedNa = []) (hc : ∀ a, n.cache a = none)
    (hr : ∀ a, n.routers a = none)
    (hT : T ≤ 1000 ∨ n.Moved T 1000 (fun _ => True)) : ¬ n.Overdue (k bare mtu) T := by
  rintro ⟨-, ⟨a, d, h, hor⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, hs, -⟩ | ⟨a, d, h, -⟩⟩
  · obtain ⟨rfl, rfl⟩ := test_only hown h
    rcases hor with ⟨-, hlt, hnm⟩ | ⟨h1, -⟩
    · simp only [hdt, hst, hrc, NdState.dadRetryAt, hdr, List.getLast?_nil] at hlt hnm
      rcases hT with hT | hT
      · have hlt' : max (max 0 0) 0 + 1000 < T := hlt
        simp at hlt'
        omega
      · exact hnm hT
    · exact absurd (show (0 : Nat) = 1 from h1) (by decide)
  · rw [hc] at h; cases h
  · rw [hns] at h; cases h
  · rw [hna] at hs; cases hs
  · rw [hr] at h; cases h

/-- The state the deferral at 1000 leaves: no address was assigned. -/
def qD (q : State) : State :=
  { q.at 1000 with nd := { q.nd.withDeferral 1000 false with missedDeadline := false } }

theorem step_deferred {q : State} (h : Good bare mtu q) :
    Step (k bare mtu) q (.deferred 1000) (qD q) := by
  have hs := h.stuck
  refine ⟨h.clock, false, missedAt_false h.missed (not_overdue hs.own hs.started hs.dadTimes
    hs.dadRefused hs.retransChangedAt hs.owedNs hs.owedNa h.cache h.routers (Or.inl (Nat.le_refl _))),
    false, ?_, rfl⟩
  constructor
  · intro hf; cases hf
  · rintro ⟨a, ha⟩
    simp [NdState.assigned, hs.own, ox] at ha

/-- The report of `xLl`'s valid lifetime ending. -/
def rep : StackBoundary.AddressReport := .invalid xLl.toList

/-- The state `age 1001` leaves after the deferral: `xLl` gone, its report
owed. -/
def qA (bare : Bool) (mtu : Nat) (q : State) : State :=
  { (qD q).at 1001 with nd := { (qD q).nd with
      own := []
      owedNa := filterAssignedNa [] (qD q).nd.owedNa
      owedUp := pushOwedUp (k bare mtu).maxOwedUp (qD q).nd.owedUp ([rep].map Up.report)
      missedDeadline := false } }

theorem ages : Ages 1001 [ox] [] [rep] := ⟨rfl, rfl⟩

theorem step_age {q : State} (h : Good bare mtu q) :
    Step (k bare mtu) (qD q) (.age 1001 [] [rep]) (qA bare mtu q) := by
  have hs := h.stuck
  have hmoved : (qD q).nd.Moved 1001 1000 (fun _ => True) := ⟨false, rfl, Nat.le_refl _, trivial⟩
  have hown : (qD q).nd.own = [ox] := hs.own
  refine ⟨by show 1000 ≤ 1001; decide, ?_, false, missedAt_false rfl
    (not_overdue (n := (qD q).nd) hs.own hs.started hs.dadTimes hs.dadRefused hs.retransChangedAt
      hs.owedNs hs.owedNa h.cache h.routers (Or.inr hmoved)), rfl⟩
  rw [hown]
  exact ages

/-- The state once the report went up. -/
def qU (bare : Bool) (mtu : Nat) (q : State) : State :=
  { qA bare mtu q with nd := { (qA bare mtu q).nd with owedUp := [] ++ [] } }

theorem step_up {q : State} (h : Good bare mtu q) :
    Step (k bare mtu) (qA bare mtu q) (.up (.report rep)) (qU bare mtu q) := by
  refine ⟨[], [], ?_, rfl⟩
  show pushOwedUp (k bare mtu).maxOwedUp q.nd.owedUp ([rep].map Up.report) = _
  rw [h.owedUp]
  rfl

theorem done_up {q : State} (h : Good bare mtu q) : Done (k bare mtu) (qU bare mtu q) := by
  have hs := h.stuck
  refine ⟨⟨h.owed, fun ea hea => ?_⟩, rfl, rfl, fun _ => ⟨?_, hs.owedNs, ?_, ?_, h.routers, ?_⟩⟩
  · have ht : (qU bare mtu q).arp.table = [] := h.table
    rw [ht] at hea
    cases hea
  · show filterAssignedNa [] q.nd.owedNa = []
    rw [hs.owedNa]
    rfl
  · intro o ho
    cases ho
  · intro a en hen
    have hc : (qU bare mtu q).nd.cache a = none := h.cache a
    rw [hc] at hen
    cases hen
  · exact ⟨rfl, rfl⟩

/-- The extension from 1001 that finishes the log with the deferral. -/
def extA : List Ev := [.age 1001 [] [rep], .up (.report rep)]

/-- With the deferral, `age 1001` and the report going up finish the log. -/
theorem with_deferral_finishes {q : State} (h : Good bare mtu q) :
    Step (k bare mtu) q (.deferred 1000) (qD q) ∧
    ∃ q', Rfc.Runs (fun x => x = qD q) (Step (k bare mtu)) extA q' ∧ Done (k bare mtu) q' :=
  ⟨step_deferred h, _,
    .snoc (.snoc (log := []) (.nil (init := fun x => x = qD q) rfl) (step_age h)) (step_up h),
    done_up h⟩

/-! ## The log -/

/-- IP installs `xLl` at 0, valid for one second. -/
def eInstall : Ev := .request 0 (.install xLl.toList false none (some 1)) [ox] []

/-- The log. -/
def l : List Ev := [eInstall]

theorem install_good {q' : State}
    (h : Step (k bare mtu) (State.initial (k bare mtu)) eInstall q') : Good bare mtu q' := by
  obtain ⟨-, m, hm, ⟨-, hown', -, -⟩ | ⟨-, -, nonce, -, -, rfl⟩⟩ := h
  · simp [State.initial] at hown'
  · have hm0 := missed_false hm rfl (Checks.initial_not_overdue (k bare mtu) 0)
    subst hm0
    refine ⟨⟨rfl, rfl, ?_, ?_, ?_, rfl, fun _ => rfl, rfl, ?_, rfl⟩, rfl, rfl, Nat.zero_le _,
      fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    · simp
    · simp
    · simp
    · simp [filterAssignedNa, State.initial]

/-- Every run of the log ends `Good`. -/
theorem l_good (q : State)
    (h : Rfc.Runs (fun q => q = State.initial (k bare mtu)) (Step (k bare mtu)) l q) :
    Good bare mtu q := by
  obtain ⟨q0, h0, s1⟩ := runs_last (xs := []) h
  have := runs_nil h0
  subst this
  exact install_good s1

theorem ex_install : ∃ q', Step (k bare mtu) (State.initial (k bare mtu)) eInstall q' := by
  have h1 : missedAt (k bare mtu) (State.initial (k bare mtu)).nd 0 false :=
    missedAt_false rfl (Checks.initial_not_overdue (k bare mtu) 0)
  have h2 : AddressRequestAllowed (k bare mtu).transmits 0 (State.initial (k bare mtu)).nd.own
      (.install xLl.toList false none (some 1)) [ox] [] := by
    refine Or.inl ⟨xLl, rfl, by decide, by decide, by decide, ?_⟩
    simp [NeedsDad, k, Checks.x, without, State.initial, ox, expiration, Host.lifetimeOf]
  refine ⟨_, Nat.le_refl _, false, h1, Or.inr ⟨h2, ?_,
    Exists.intro none ⟨fun v h => absurd h (by simp), fun _ => rfl, rfl⟩⟩⟩
  exact ⟨rfl, ⟨xLl, rfl, by decide, by decide, by decide⟩, Or.inl rfl, Or.inl rfl⟩

/-- A run of the log exists. -/
theorem l_runs : ∃ q, Rfc.Runs (fun q => q = State.initial (k bare mtu)) (Step (k bare mtu)) l q := by
  obtain ⟨q1, s1⟩ := ex_install (bare := bare) (mtu := mtu)
  exact ⟨q1, .snoc (log := []) (.nil (init := fun q => q = State.initial (k bare mtu)) rfl) s1⟩

/-! ## `Rfc.Worth` fails -/

/-- **`link_worth` is false as typed.** For a config `k bare mtu` that can
send no test solicitation, the deferral at 1000 after `l` lets the log be
finished from 1001, but no `es` the law allows does. -/
theorem worth_fails (hbad : NoTest bare mtu) : ¬ (rfc (k bare mtu)).Worth := by
  rintro ⟨-, hw⟩
  obtain ⟨q, hrun⟩ := l_runs (bare := bare) (mtu := mtu)
  obtain ⟨hstep, q', hext, hdone⟩ := with_deferral_finishes (l_good q hrun)
  have hrec : (rfc (k bare mtu)).Recoverable (l ++ [.deferred 1000]) 1001 := by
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
  obtain ⟨es, hes, hrec'⟩ := hw l (.deferred 1000) 1000 1001 ⟨1000, rfl⟩ rfl (by decide) hrec
  exact not_recoverable hbad (fun q h => (l_good q h).stuck) es hes hrec'

/-- On a bare IP medium with one test solicitation. -/
theorem worth_fails_bare : ¬ (rfc (k true 1500)).Worth := worth_fails (Or.inl rfl)

/-- On Ethernet, starting with a link MTU of 0. -/
theorem worth_fails_mtu : ¬ (rfc (k false 0)).Worth := worth_fails (Or.inr (Or.inl (by decide)))

/-- On Ethernet, starting with a link MTU of 1501 on a device that carries
1500. -/
theorem worth_fails_over : ¬ (rfc (k false 1501)).Worth := worth_fails (Or.inr (Or.inr (by decide)))

/-- So `link_worth`'s statement, with its premise met, is false. -/
theorem link_worth_statement_false :
    ¬ ∀ c : Config, (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) → (rfc c).Worth :=
  fun h => worth_fails_bare (h (k true 1500) (k_premise true 1500))

/-- Nor does requiring Ethernet repair it. -/
theorem link_worth_statement_false_on_ethernet :
    ¬ ∀ c : Config, c.bareIp = false → (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) →
      (rfc c).Worth :=
  fun h => worth_fails_mtu (h (k false 0) rfl (k_premise false 0))

/-- Nor does a test that is on Ethernet with a link MTU of at least 1280
(the premise of `RULING_LINK_WORTH_RESTATE`): the link MTU may still be
above the device MTU. -/
theorem link_worth_statement_false_with_test_premise :
    ¬ ∀ c : Config, (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) →
      (c.transmits ≠ 0 → c.bareIp = false ∧ minLinkMtu ≤ c.vars₀.linkMtu) → (rfc c).Worth :=
  fun h => worth_fails_over (h (k false 1501) (k_premise false 1501)
    (fun _ => ⟨rfl, show 1280 ≤ 1501 by decide⟩))

end TestWitness
end Calls
end Link
