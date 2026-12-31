import RfcFormLinkWorth.AnycastWitness

/-! # The log of the anycast witness, and `Rfc.Worth` failing with no address test

IP installs the anycast address `xLl` at 0, valid for one second, and takes
its report; Y's solicitation arrives in an Ethernet frame at 0. Every run of
this log ends in a state `P3` reads (`l_good`), and one exists (`l_runs`).
With the deferral at 1000 the log is finished from 1001 by `age 1001` and
the report going up (`with_deferral_finishes`); without it no log the law
offers is. So the law fails for `ka` (`worth_fails_anycast`), and the link
MTU premise of `link_worth` cannot be put under `transmits ≠ 0`
(`link_worth_needs_mtu_without_test`). -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace AnycastWitness

open Logs

/-! ## The events -/

def repA : StackBoundary.AddressReport := .assigned xLl.toList

/-- IP installs the anycast address `xLl` at 0, valid for one second. -/
def eInstall : Ev := .request 0 (.install xLl.toList true none (some 1)) [oa] [repA]
/-- Its report goes up. -/
def eUp : Ev := .up (.report repA)

/-- Y's solicitation in an IPv6 packet and an Ethernet frame to X. -/
def nsHeader : Bytes := [0x60, 0, 0, 0, 0, 32, 58, 255] ++ yLl.toList ++ xLl.toList
def nsFrame : Request := ⟨xMac, yMac, none, .typed etherTypeIPv6 (nsHeader ++ ns1)⟩
def nsF : Frame := ⟨xMac, yMac, none, .typed etherTypeIPv6 (nsHeader ++ ns1)⟩

def eNs : Ev :=
  .nd (Model.frame nsFrame) nsF 0 nsIp1 ns1 (.accept (.ns xLl) [.sourceLinkAddr yMac.toList]) false false

/-- The log. -/
def l : List Ev := [eInstall, eUp, eNs]

/-! ## Facts about a state holding `xLl` alone -/

theorem slla_y : slla [.sourceLinkAddr yMac.toList] = some yMac := by decide

theorem test_none {n : NdState} (hown : n.own = [oa]) (a : Ip6) : n.test a = none := by
  unfold NdState.test; simp [hown, oa]

theorem assigned_iff {n : NdState} (hown : n.own = [oa]) (a : Ip6) : n.assigned a = (xLl == a) := by
  simp [NdState.assigned, hown, oa]

/-- Y's solicitation of `xLl`, accepted: Y's entry learned, `s1` owed. -/
theorem accepts_ns {n n' : NdState} (hown : n.own = [oa]) :
    Accepts ka n 0 nsIp1 ns1 (.ns xLl) [.sourceLinkAddr yMac.toList] n' false ↔
      n' = { n.setObservedEntry 0 yLl (nsLearn yLl (some yMac) (n.cache yLl)) false with
        owedNa := n.owedNa ++ [s1] } := by
  have ha : n.assigned xLl = true := by rw [assigned_iff hown]; decide
  simp only [Accepts, test_none hown, ha, NdState.WithObservation, NdState.observe, ↓reduceIte,
    Bool.false_eq_true, false_implies, true_and]
  simp only [ka, Checks.x, nsIp1, Bool.false_eq_true, ↓reduceIte, slla_y, s1]

/-- Nothing is overdue at `T` while every owed advertisement past its window
was moved there. -/
theorem not_overdue {n : NdState} {T : Nat} (hown : n.own = [oa]) (hns : n.owedNs = [])
    (hr : ∀ a, n.routers a = none) (hc : ∀ a en, n.cache a = some en → en.reach = .stale)
    (hna : ∀ s ∈ n.owedNa, s.received + maxAnycastDelayTime < T →
      n.Moved T (s.received + maxAnycastDelayTime) (fun _ => True)) :
    ¬ n.Overdue ka T := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -⟩ | ⟨s, hs, -, -, hlt, hnm⟩ | ⟨a, d, h, -⟩⟩
  · unfold NdState.test at h; simp [hown, oa] at h
  · have := hc a en h
    rcases hor with ⟨h1, -⟩ | ⟨h1 | h1, -⟩ <;> rw [this] at h1 <;> cases h1
  · rw [hns] at h; cases h
  · exact hnm (hna s hs hlt)
  · rw [hr] at h; cases h

/-! ## Every run of the log ends `P3` -/

/-- What every state of the log keeps. -/
def Base (q : State) : Prop :=
  q.arp.owed = [] ∧ q.arp.table = [] ∧ q.nd.own = [oa] ∧ q.nd.owedNs = [] ∧
  (∀ a, q.nd.routers a = none) ∧ q.nd.missedDeadline = false ∧ q.nd.ipv6Disabled = false ∧
  (∀ x, q.nd.deferrals x = none) ∧ q.nd.vars = ka.vars₀

def P1 (q : State) : Prop :=
  Base q ∧ q.arp.clock = 0 ∧ q.nd.owedUp = [.report repA] ∧ q.nd.owedNa = [] ∧ ∀ a, q.nd.cache a = none

def P2 (q : State) : Prop :=
  Base q ∧ q.arp.clock = 0 ∧ q.nd.owedUp = [] ∧ q.nd.owedNa = [] ∧ ∀ a, q.nd.cache a = none

def P3 (q : State) : Prop :=
  Base q ∧ q.arp.clock = 0 ∧ q.nd.owedUp = [] ∧ q.nd.owedNa = [s1] ∧
    q.nd.cache yLl = some ⟨.stale, some yMac, false⟩ ∧ ∀ a, a ≠ yLl → q.nd.cache a = none

theorem install_p1 {q' : State} (h : Step ka (State.initial ka) eInstall q') : P1 q' := by
  obtain ⟨-, m, hm, ⟨-, hown', -, -⟩ | ⟨-, -, nonce, -, -, rfl⟩⟩ := h
  · simp [State.initial] at hown'
  · have hm0 := missed_false hm rfl (Checks.initial_not_overdue ka 0)
    subst hm0
    refine ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, ?_, fun _ => rfl, rfl⟩, rfl, ?_, ?_, fun _ => rfl⟩
    · show decide (ka.deviceMtu < minLinkMtu) = false
      decide
    · simp [ka, Checks.x, State.initial]
    · simp [filterAssignedNa, State.initial]

theorem up_p2 {q q' : State} (hq : P1 q) (h : Step ka q eUp q') : P2 q' := by
  obtain ⟨hb, hclk, hup, hna, hc⟩ := hq
  obtain ⟨pre, post, hpp, rfl⟩ := h
  rw [hup] at hpp
  have hnil : pre ++ post = [] := by
    rcases pre with _ | ⟨x, pre⟩
    · simp at hpp; simp [hpp]
    · simp at hpp
  exact ⟨hb, hclk, hnil, hna, hc⟩

theorem ns_p3 {q q' : State} (hq : P2 q) (h : Step ka q eNs q') : P3 q' := by
  obtain ⟨hb, hclk, hup, hna, hc⟩ := hq
  obtain ⟨ho, ht, hown, hns, hr, hmd, hdis, hdef, hv⟩ := hb
  obtain ⟨-, -, -, -, -, m, hm, n', hacc, -, hq'⟩ := h
  have hm0 : m = false := missed_false hm hmd
    (not_overdue hown hns hr (fun a en h => by rw [hc] at h; cases h) (by rw [hna]; simp))
  subst hm0
  rw [accepts_ns hown] at hacc
  subst hacc
  simp only at hq'
  subst hq'
  have hyu : ¬ yLl = unspecified := by decide
  refine ⟨⟨ho, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [State.at, NdState.setObservedEntry, NdState.setEntry, hown, hns, hr, hmd, hdis, hdef, hv,
      hup, hna, hc, nsLearn, s1, hyu]

/-- Every run of the log ends `P3`. -/
theorem l_good (q : State) (h : Rfc.Runs (fun q => q = State.initial ka) (Step ka) l q) : P3 q := by
  obtain ⟨q2, h2, s3⟩ := runs_last (xs := [eInstall, eUp]) h
  obtain ⟨q1, h1, s2⟩ := runs_last (xs := [eInstall]) h2
  obtain ⟨q0, h0, s1⟩ := runs_last (xs := []) h1
  have := runs_nil h0
  subst this
  exact ns_p3 (up_p2 (install_p1 s1) s2) s3

/-! ## A run of the log exists -/

theorem ex_install : ∃ q', Step ka (State.initial ka) eInstall q' := by
  have h1 : missedAt ka (State.initial ka).nd 0 false :=
    missedAt_false rfl (Checks.initial_not_overdue ka 0)
  have h2 : AddressRequestAllowed ka.transmits 0 (State.initial ka).nd.own
      (.install xLl.toList true none (some 1)) [oa] [repA] := by
    refine Or.inl ⟨xLl, rfl, by decide, by decide, by decide, ?_⟩
    simp [NeedsDad, ka, Checks.x, without, State.initial, oa, expiration, Host.lifetimeOf, repA]
  refine ⟨_, Nat.le_refl _, false, h1, Or.inr ⟨h2, ?_,
    Exists.intro none ⟨fun v h => absurd h (by simp), fun _ => rfl, rfl⟩⟩⟩
  refine ⟨?_, ⟨xLl, rfl, by decide, by decide, by decide⟩, Or.inl rfl, Or.inl rfl⟩
  show decide (ka.deviceMtu < minLinkMtu) = false
  decide

theorem ex_up {q : State} (hq : P1 q) : ∃ q', Step ka q eUp q' :=
  ⟨_, [], [], hq.2.2.1, rfl⟩

/-- Y's solicitation decodes from its frame. -/
theorem carries1 : CarriesNd (Model.frame nsFrame) nsF nsIp1 ns1 := by
  refine ⟨⟨.envelope, true, Or.inl (by decide +kernel)⟩, (fun _ tagged => nomatch tagged), _, rfl, ?_, by decide +kernel⟩
  refine ⟨nsHeader, ns1, none, by decide +kernel, by decide, by decide, by decide +kernel, by decide,
    by decide, by decide, ?_, by decide +kernel, rfl⟩
  exact .upper true

/-- Y's solicitation of `xLl` with its link address option. -/
theorem ns_encodes1 : Encodes senderY .none (.ns xLl) [yLinkOpt] nsIp1 ns1 := by
  refine ⟨senderY_wellFormed, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, by decide +kernel, ?_, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals decide +kernel
  · intro o m
    simp only [List.mem_singleton] at m; subst m
    refine ⟨?_, ?_⟩
    · unfold optionSenderOk; decide
    · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | decide +kernel

theorem interpret_y : interpret yLinkOpt = .sourceLinkAddr yMac.toList := by decide

theorem rx_wellFormed {n : NdState} (hown : n.own = [oa]) (t : Nat) : (n.rx ka t).WellFormed := by
  refine ⟨fun a h => ?_, fun a h => ?_⟩
  · simp only [NdState.rx, assigned_iff hown, NdState.tentative, test_none hown, Option.isSome_none,
      Bool.or_false, beq_iff_eq] at h
    subst h
    decide
  · simp [NdState.rx, NdState.tentative, test_none hown] at h

theorem receives_ns {n : NdState} (hown : n.own = [oa]) (t : Nat) :
    Nd.Receives (n.rx ka t) nsIp1 ns1 (.accept (.ns xLl) [interpret yLinkOpt]) := by
  have hwf := rx_wellFormed hown t
  have hv := ns_encodes1.valid hwf (by simp [Admits, NdState.rx, assigned_iff hown])
  refine ⟨hwf, ?_⟩
  split
  · rename_i h; simp [NdState.rx] at h
  · refine Or.inr ⟨_, hv, Or.inl ⟨fun _ => false, ⟨fun _ h => absurd h (by simp), ?_⟩⟩⟩
    have hu1 : ∀ b, (Body.ns xLl).kind.uses.contains (Option'.sourceLinkAddr b).type = true :=
      fun _ => rfl
    have hu2y : unusableOnEthernet (Option'.sourceLinkAddr yMac.toList) = false := by decide
    simp only [usedOptions, List.map_cons, List.map_nil, interpret_y, List.filter_cons,
      List.filter_nil, hu1, hu2y, mustIgnore, ↓reduceIte, Bool.not_false, Bool.and_true]

theorem ex_ns {q : State} (hq : P2 q) : ∃ q', Step ka q eNs q' := by
  obtain ⟨⟨-, -, hown, hns, hr, hmd, hdis, -, -⟩, hclk, -, hna, hc⟩ := hq
  have hrec : ka.station.recog.Recognizes xMac := Or.inr (Or.inl rfl)
  have hid : Identifies q.nd.own (fun _ => false) nsIp1.dst := by
    rw [hown]; exact Or.inr (Or.inl ⟨oa, by simp, rfl, rfl⟩)
  have hnot : ¬ q.nd.Overdue ka 0 :=
    not_overdue hown hns hr (fun a en h => by rw [hc] at h; cases h) (by rw [hna]; simp)
  refine ⟨_, Nat.le_of_eq hclk, rfl, carries1, hrec, ?_, false, missedAt_false hmd hnot, _,
    (accepts_ns hown).mpr rfl, ?_, rfl⟩
  · split
    · simp only [ka, Checks.x, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← interpret_y]
      exact receives_ns hown 0
    · rename_i hcond
      exact absurd ⟨hdis, hid, by decide, by decide⟩ hcond
  · simp [NdState.setObservedEntry, NdState.setEntry, hdis]

/-- A run of the log exists. -/
theorem l_runs : ∃ q, Rfc.Runs (fun q => q = State.initial ka) (Step ka) l q := by
  obtain ⟨q1, s1⟩ := ex_install
  have p1 := install_p1 s1
  obtain ⟨q2, s2⟩ := ex_up p1
  have p2 := up_p2 p1 s2
  obtain ⟨q3, s3⟩ := ex_ns p2
  exact ⟨q3, .snoc (.snoc (.snoc (log := []) (.nil (init := fun q => q = State.initial ka) rfl) s1) s2) s3⟩

/-! ## With the deferral: finished from 1001 -/

theorem p3_stuck {q : State} (h : P3 q) : Stuck q := by
  obtain ⟨⟨-, -, hown, hns, -, -, hdis, hdef, hv⟩, -, -, hna, hcy, -⟩ := h
  exact ⟨by rw [hna]; simp, hown, hcy, hdis, hdef, hns, by rw [hv]; show 0 < 1280; decide⟩

theorem p3_stale {q : State} (h : P3 q) : ∀ a en, q.nd.cache a = some en → en.reach = .stale := by
  intro a en hen
  by_cases ha : a = yLl
  · subst ha; rw [h.2.2.2.2.1] at hen; cases hen; rfl
  · rw [h.2.2.2.2.2 a ha] at hen; cases hen

/-- The state the deferral at 1000 leaves: no unicast address was assigned. -/
def qD (q : State) : State :=
  { q.at 1000 with nd := { q.nd.withDeferral 1000 false with missedDeadline := false } }

theorem step_deferred {q : State} (h : P3 q) : Step ka q (.deferred 1000) (qD q) := by
  have hst := p3_stale h
  obtain ⟨⟨-, -, hown, hns, hr, hmd, -, -, -⟩, hclk, -, hna, -, -⟩ := h
  refine ⟨by rw [hclk]; decide, false, missedAt_false hmd (not_overdue hown hns hr hst ?_),
    false, ?_, rfl⟩
  · intro s hs hlt
    rw [hna] at hs
    simp only [List.mem_singleton] at hs
    subst hs
    simp [s1, maxAnycastDelayTime] at hlt
  · constructor
    · intro hf; cases hf
    · rintro ⟨a, ha⟩
      simp [NdState.assignedUnicast, hown, oa] at ha

/-- The report of `xLl`'s valid lifetime ending. -/
def rep : StackBoundary.AddressReport := .invalid xLl.toList

/-- The state `age 1001` leaves after the deferral: `xLl` gone, and with it
the advertisement; its report owed. -/
def qA (q : State) : State :=
  { (qD q).at 1001 with nd := { (qD q).nd with
      own := []
      owedNa := filterAssignedNa [] (qD q).nd.owedNa
      owedUp := pushOwedUp ka.maxOwedUp (qD q).nd.owedUp ([rep].map Up.report)
      missedDeadline := false } }

theorem ages : Ages 1001 [oa] [] [rep] := ⟨rfl, rfl⟩

theorem step_age {q : State} (h : P3 q) : Step ka (qD q) (.age 1001 [] [rep]) (qA q) := by
  have hst := p3_stale h
  obtain ⟨⟨-, -, hown, hns, hr, -, -, -, -⟩, -, -, hna, -, -⟩ := h
  have hown' : (qD q).nd.own = [oa] := hown
  refine ⟨by show 1000 ≤ 1001; decide, ?_, false, missedAt_false rfl
    (not_overdue (n := (qD q).nd) hown hns hr hst ?_), rfl⟩
  · rw [hown']
    exact ages
  · intro s hs _
    have hs' : s ∈ q.nd.owedNa := hs
    rw [hna] at hs'
    simp only [List.mem_singleton] at hs'
    subst hs'
    exact ⟨false, rfl, by decide, trivial⟩

/-- The state once the report went up. -/
def qU (q : State) : State :=
  { qA q with nd := { (qA q).nd with owedUp := [] ++ [] } }

theorem step_up {q : State} (h : P3 q) : Step ka (qA q) (.up (.report rep)) (qU q) := by
  refine ⟨[], [], ?_, rfl⟩
  show pushOwedUp ka.maxOwedUp q.nd.owedUp ([rep].map Up.report) = _
  rw [h.2.2.1]
  rfl

theorem done_up {q : State} (h : P3 q) : Done ka (qU q) := by
  have hst := p3_stale h
  obtain ⟨⟨ho, ht, -, hns, hr, -, -, -, -⟩, -, -, -, -, -⟩ := h
  refine ⟨⟨ho, fun ea hea => ?_⟩, rfl, rfl, fun _ => ⟨?_, hns, ?_, ?_, hr, ?_⟩⟩
  · have ht' : (qU q).arp.table = [] := ht
    rw [ht'] at hea
    cases hea
  · show filterAssignedNa [] q.nd.owedNa = []
    simp [filterAssignedNa]
  · intro o ho'
    cases ho'
  · intro a en hen
    exact Or.inr (hst a en hen)
  · exact ⟨rfl, rfl⟩

/-- The extension from 1001 that finishes the log with the deferral. -/
def extA : List Ev := [.age 1001 [] [rep], .up (.report rep)]

/-! ## `Rfc.Worth` fails -/

/-- **`Rfc.Worth` fails for `ka`**, which tests no address. -/
theorem worth_fails_anycast : ¬ (rfc ka).Worth := by
  rintro ⟨-, hw⟩
  obtain ⟨q, hrun⟩ := l_runs
  have hg := l_good q hrun
  have hrec : (rfc ka).Recoverable (l ++ [.deferred 1000]) 1001 := by
    refine ⟨extA, ?_, ?_, _, runs_append (.snoc hrun (step_deferred hg))
      (.snoc (.snoc (log := []) (.nil (init := fun x => x = qD q) rfl) (step_age hg)) (step_up hg)),
      done_up hg⟩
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
  exact not_recoverable_of (I := Inv) (fun _ _ _ hi ha hs => step_inv hi ha hs)
    (fun _ hi => inv_not_done hi) (fun q h => Or.inr (p3_stuck (l_good q h))) es hes hrec'

/-- So `link_worth`'s link MTU premise cannot be put under `transmits ≠ 0`:
with it there, the statement is false for `ka`, which tests no address and
meets the other premises. -/
theorem link_worth_needs_mtu_without_test :
    ¬ ∀ c : Config, (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) →
      (c.bareIp = true → c.transmits = 0) →
      (c.transmits ≠ 0 → minLinkMtu ≤ c.deviceMtu →
        minLinkMtu ≤ c.vars₀.linkMtu ∧ c.vars₀.linkMtu ≤ c.deviceMtu) →
      (c.configuredMtuBound = true ∨ maxEthernetMtu ≤ c.deviceMtu) → (rfc c).Worth :=
  fun h => worth_fails_anycast (h ka (Or.inl (show 1 ≤ 1000 by decide)) (fun _ => rfl)
    (fun h0 => absurd rfl h0) (Or.inr (Nat.le_refl _)))

end AnycastWitness
end Calls
end Link
