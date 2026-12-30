import LinkLayer.Lemmas.Progress.OwnTest
import LinkLayer.Top.AssignedKept
import LinkLayer.Top.Form.BareIp.Rel

/-! # A link that tests no address tells IP of each one

On bare IP the rules learn no neighbour and no router, and each address is assigned as it is asked for (`Idle`). So what
waits for IP is a report that an address is assigned, one for each request at most, and nothing but the pull that hands it
up takes it away (`bare_passed`). With a place for each request every address taken is told (`Passed.own`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress LinkLayerBareIp
open _root_.Link.Calls (NdState Up State Step Ev StepOwn pushOwedUp)
open _root_.Link.Nd (Ip6)
open _root_.Link.Nd.Host (OwnAddress)

set_option autoImplicit false

namespace LinkLayerForm

variable {c c₀ : _root_.Link.Calls.Config} {q q' : State} {l more : List LinkConfigEv} {cs cs' : LinkConfigState} {a : Ip6}

/-- A link that tests no address: bare IP, with a place for sixteen notices to IP. -/
structure Untested (c : _root_.Link.Calls.Config) : Prop where
  bare : c.bareIp = true
  transmits : c.transmits = 0
  lifetimes : c.supportsLifetimes = false
  places : c.maxOwedUp = some 16

/-- No neighbour and no router is known, and each address is assigned for good. -/
structure Idle (n : NdState) : Prop where
  cache : ∀ a, n.cache a = none
  routers : ∀ a, n.routers a = none
  own : ∀ o ∈ n.own, o.status = .assigned false ∧ o.validUntil = none ∧ o.preferredUntil = none

/-- The two have the same neighbours, routers and addresses. -/
private structure Alike (n n' : NdState) : Prop where
  cache : n'.cache = n.cache := by rfl
  routers : n'.routers = n.routers := by rfl
  own : n'.own = n.own := by rfl

private theorem Idle.alike {n n' : NdState} (idle : Idle n) (alike : Alike n n') : Idle n' :=
  ⟨by rw [alike.cache]; exact idle.cache, by rw [alike.routers]; exact idle.routers, by rw [alike.own]; exact idle.own⟩

private theorem Idle.untested {n : NdState} (idle : Idle n) {d} : n.test a ≠ some d := fun test => by
  obtain ⟨_, here, -, status⟩ := mem_of_test test
  cases (idle.own _ here).1.symm.trans status

private theorem Idle.ages {n : NdState} (idle : Idle n) {t : Nat} {own reports} (ages : _root_.Link.Nd.Host.Ages t n.own own reports) :
    own = n.own ∧ reports = [] := by
  have still : ∀ o ∈ n.own, _root_.Link.Nd.Host.age t o = (some o, none) := fun o here => by
    obtain ⟨status, valid, preferred⟩ := idle.own o here
    simp [_root_.Link.Nd.Host.age, _root_.Link.Nd.Host.addressState, _root_.Link.Nd.alive, status, valid, preferred]
  rw [ages.1, ages.2]
  constructor
  · rw [List.filterMap_congr fun o here => congrArg Prod.fst (still o here)]; simp
  · rw [List.filterMap_congr fun o here => congrArg Prod.snd (still o here)]; simp

/-- **An event that is no request** changes only what waits for IP, and that only by a pull. -/
private theorem quiet_step (config : Untested c) (idle : Idle q.nd) {e : Ev} (step : Step c q e q')
    (other : ∀ t rq own reports, e ≠ .request t rq own reports) : Alike q.nd q'.nd ∧
      (q'.nd.owedUp = q.nd.owedUp ∨
        ∃ u router pre post, e = .up u router ∧ q.nd.owedUp = pre ++ u :: post ∧ q'.nd.owedUp = pre ++ post) := by
  have bare := config.bare
  cases e with
  | arpResolutionFailed | ipv6DisabledDrop | nd | na | ns | dadNs | rs | resolve | send6 => simp [Step, bare] at step
  | station => obtain ⟨_, _, -, -, rfl, -⟩ := step; exact ⟨{}, .inl rfl⟩
  | tick => obtain ⟨-, _, -, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | dropUnresolvedNa => obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | expireUnresolvedAnycastNa => obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | retargetNa => obtain ⟨-, -, _, _, -, -, -, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | nsUnsendable => obtain ⟨-, -, -, -, _, -, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | nsEnds => obtain ⟨-, -, -, -, -, -, _, -, _, known, -⟩ := step; cases (idle.cache _).symm.trans known
  | dadEnd => obtain ⟨-, _, test, -⟩ := step; exact absurd test idle.untested
  | nud t a ev router =>
    obtain ⟨-, timer, -, _, -, -, rfl⟩ := step
    have none_ : _root_.Link.Nd.Host.nudStep (q.nd.cache a) ev = (none, []) := by
      rw [idle.cache]; rcases timer with rfl | rfl | ⟨rfl, -⟩ <;> rfl
    refine ⟨⟨?_, ?_, ?_⟩, .inl ?_⟩ <;>
      simp only [NdState.afterNud, NdState.passesRouter, NdState.passedNud, NdState.applyNud, none_] <;>
      cases ev <;> simp [NdState.act, NdState.setEntry, funext idle.cache]
  | collect => obtain ⟨-, -, _, _, known, -⟩ := step; cases (idle.cache _).symm.trans known
  | evict t claim a =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes, idle.cache, reduceCtorEq, false_and, exists_false, false_or, true_and] at step <;>
      (obtain ⟨-, rfl⟩ := step; exact ⟨{}, .inl rfl⟩)
  | collectDest => subst step; exact ⟨{}, .inl rfl⟩
  | collectRouter => obtain ⟨-, ⟨_, _, -, -, -, live, -⟩, -⟩ := step; simp [idle.routers] at live
  | routerExpires => obtain ⟨-, _, known, -⟩ := step; cases (idle.routers _).symm.trans known
  | age =>
    obtain ⟨-, ages, _, -, rfl⟩ := step
    obtain ⟨own, rfl⟩ := idle.ages ages
    exact ⟨{ own }, .inl (by simp)⟩
  | address4 asked => cases asked <;> dsimp only [Step] at step <;> (try split at step) <;> (subst step; exact ⟨{}, .inl rfl⟩)
  | request => exact absurd rfl (other _ _ _ _)
  | confirm t asked =>
    obtain ⟨-, _, -, ⟨a, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · refine ⟨⟨?_, ?_, ?_⟩, .inl ?_⟩ <;>
        simp [funext idle.cache, _root_.Link.Nd.Host.nudStep, _root_.Link.Nd.Host.Confirm.event, NdState.act,
          NdState.setObservedEntry, NdState.setEntry]
    · exact ⟨{}, .inl rfl⟩
  | queryReport | queryParameters | sendRefused => obtain ⟨-, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | deviceRefusedSend => subst step; exact ⟨{}, .inl rfl⟩
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => cases (step : q' = q); exact ⟨{}, .inl rfl⟩
    | _ => simp [Step, StepOwn, bare] at step
  | deferred => obtain ⟨-, _, -, _, -, rfl⟩ := step; exact ⟨{}, .inl rfl⟩
  | up u router =>
    obtain ⟨pre, post, owed, step⟩ := step
    simp only [bare, Bool.true_eq_false, false_and, ↓reduceIte] at step
    subst step
    exact ⟨{}, .inr ⟨u, router, pre, post, rfl, owed, rfl⟩⟩
  | bareIpIn | bareIpOut => obtain ⟨-, rfl, -⟩ := step; exact ⟨{}, .inl rfl⟩

/-- What the events between `n` and `n'` do, that hand `told` up and make `asked` requests. -/
structure Passed (n : NdState) (told : List Up) (asked : Nat) (n' : NdState) : Prop where
  idle : Idle n'
  few : n'.owedUp.length ≤ n.owedUp.length + asked
  waits : ∀ u ∈ n.owedUp, u ∈ told ++ n'.owedUp
  plain : ∀ report, .report report ∈ told ++ n'.owedUp → .report report ∈ n.owedUp ∨ ∃ address, report = .assigned address
  own : n.owedUp.length + asked ≤ 16 → ∀ o ∈ n'.own, o ∈ n.own ∨ toldAssigned o.address ∈ told ++ n'.owedUp

private theorem Passed.still {n n' : NdState} {told : List Up} {asked : Nat} (idle : Idle n) (alike : Alike n n')
    (reports : ∀ report, .report report ∈ told → .report report ∈ n.owedUp) (owed : n'.owedUp = n.owedUp := by rfl) :
    Passed n told asked n' where
  idle := idle.alike alike
  few := by rw [owed]; exact Nat.le_add_right _ _
  waits _ here := List.mem_append_right _ (by rwa [owed])
  plain _ here := .inl ((List.mem_append.mp here).elim (reports _) (owed ▸ ·))
  own _ _ here := .inl (alike.own ▸ here)

private theorem Passed.trans {n m n' : NdState} {told told' : List Up} {asked asked' : Nat} (first : Passed n told asked m)
    (last : Passed m told' asked' n') : Passed n (told ++ told') (asked + asked') n' where
  idle := last.idle
  few := by have := first.few; have := last.few; omega
  waits u here := by
    rw [List.append_assoc]
    exact (List.mem_append.mp (first.waits u here)).elim (List.mem_append_left _) fun here =>
      List.mem_append_right _ (last.waits u here)
  plain report here := by
    rw [List.append_assoc] at here
    refine (List.mem_append.mp here).elim (fun here => first.plain _ (List.mem_append_left _ here)) fun here => ?_
    exact (last.plain _ here).elim (fun here => first.plain _ (List.mem_append_right _ here)) .inr
  own room o here := by
    rw [List.append_assoc]
    have := first.few
    rcases last.own (by omega) o here with here | told
    · refine (first.own (by omega) o here).imp_right fun told => ?_
      exact (List.mem_append.mp told).elim (List.mem_append_left _) fun here => List.mem_append_right _ (last.waits _ here)
    · exact .inr (List.mem_append_right _ told)

/-- An address asked for is assigned at once and reported so, and one given up is gone. -/
private theorem allowed_own (idle : Idle q.nd) {t : Nat} {rq own reports}
    (allowed : _root_.Link.Nd.Host.AddressRequestAllowed 0 t q.nd.own rq own reports)
    (untimed : ∀ a anycast preferred valid, rq = .install a anycast preferred valid → preferred = none ∧ valid = none) :
    (∀ o ∈ own, o.status = .assigned false ∧ o.validUntil = none ∧ o.preferredUntil = none) ∧
      (∀ o ∈ own, o ∈ q.nd.own ∨ .assigned o.address.toList ∈ reports) ∧
      reports.length ≤ 1 ∧ ∀ report ∈ reports, ∃ address, report = .assigned address := by
  cases rq with
  | install a anycast preferred valid =>
    obtain ⟨rfl, rfl⟩ := untimed _ _ _ _ rfl
    rcases allowed with ⟨_, rfl, -, -, -, made⟩ | ⟨-, rfl, rfl⟩
    · simp only [_root_.Link.Nd.Host.NeedsDad, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at made
      obtain ⟨rfl, rfl⟩ := made
      simp only [List.mem_append, List.mem_singleton]
      refine ⟨?_, ?_, Nat.le_refl _, fun _ is => ⟨_, is⟩⟩
      · rintro o (here | rfl)
        exacts [idle.own o (List.mem_filter.mp here).1, ⟨rfl, rfl, rfl⟩]
      · rintro o (here | rfl)
        exacts [.inl (List.mem_filter.mp here).1, .inr rfl]
    · exact ⟨idle.own, fun _ => .inl, Nat.zero_le _, nofun⟩
  | withdraw a =>
    rcases allowed with ⟨_, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨fun o here => idle.own o (List.mem_filter.mp here).1, fun _ here => .inl (List.mem_filter.mp here).1, Nat.zero_le _, nofun⟩
    · exact ⟨idle.own, fun _ => .inl, Nat.zero_le _, nofun⟩

private theorem request_step (config : Untested c) (idle : Idle q.nd) {t rq own reports} {told : List Up}
    (step : Step c q (.request t rq own reports) q') (none_ : ∀ report, .report report ∉ told) :
    Passed q.nd told 1 q'.nd := by
  obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨allowed, rule, _, -, -, rfl⟩⟩ := step
  · exact .still idle {} fun _ here => (none_ _ here).elim
  rw [config.transmits] at allowed
  obtain ⟨good, own, few, plain⟩ := allowed_own idle allowed fun _ _ _ _ is => by
    subst is
    simpa [config.lifetimes] using rule.2.2.1
  simp only [config.places, Option.any_some, decide_eq_true_eq]
  constructor
  case idle => exact ⟨idle.cache, idle.routers, good⟩
  case few => dsimp only; split <;> simp; omega
  case waits =>
    intro u here
    dsimp only; split <;> simp [here]
  case plain =>
    intro report here
    refine (List.mem_append.mp here).elim (fun here => (none_ _ here).elim) fun here => ?_
    dsimp only at here
    split at here
    · exact .inl here
    · refine (List.mem_append.mp here).imp_right fun here => ?_
      obtain ⟨_, told, is⟩ := List.mem_map.mp here
      cases is
      exact plain _ told
  case own =>
    intro room o here
    refine (own o here).imp_right fun reported => List.mem_append_right _ ?_
    dsimp only
    rw [ite_eq_right (by omega)]
    exact List.mem_append_right _ (List.mem_map_of_mem reported)

private theorem normal_step (config : Untested c) (idle : Idle q.nd) {e : Ev} (step : Step c q e q') :
    Passed q.nd ((_root_.Link.Calls.rfc c₀).up e) (if (LinkConfigEv.normal e).request6.isSome then 1 else 0) q'.nd := by
  by_cases request : ∃ t rq own reports, e = .request t rq own reports
  · obtain ⟨_, _, _, _, rfl⟩ := request
    exact request_step config idle step (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  obtain ⟨alike, owed | ⟨_, _, _, _, rfl, owed, left⟩⟩ := quiet_step config idle step
    fun _ _ _ _ is => request ⟨_, _, _, _, is⟩
  · exact .still idle alike (fun _ => up_owed step) owed
  constructor
  case idle => exact idle.alike alike
  case few => rw [owed, left]; simp only [List.length_append, List.length_cons]; omega
  case waits =>
    intro u here
    rw [owed] at here
    change u ∈ [_] ++ _
    rw [left]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at here ⊢
    tauto
  case plain =>
    intro report here
    refine .inl ((List.mem_append.mp here).elim (up_owed step) fun here => ?_)
    rw [left] at here
    rw [owed]
    exact (List.mem_append.mp here).elim (List.mem_append_left _) fun here => List.mem_append_right _ (.tail _ here)
  case own => exact fun _ _ here => .inl (alike.own ▸ here)

private theorem config_step (config : Untested c₀) (idle : Idle cs.state.nd) {ev : LinkConfigEv} (step : LinkConfigStep c₀ cs ev cs') :
    Passed cs.state.nd ((linkConfigRfc c₀).up ev) (if ev.request6.isSome then 1 else 0) cs'.state.nd := by
  have now : Untested (effectiveConfig c₀ cs) := ⟨config.bare, config.transmits, config.lifetimes, config.places⟩
  cases ev with
  | normal e => exact normal_step (c₀ := c₀) now idle step.1
  | directRequest6 => exact request_step now idle step.1 fun _ => List.not_mem_nil
  | directAddress4 =>
    obtain ⟨alike, owed | ⟨_, _, _, _, no, -⟩⟩ := quiet_step now idle step.1 nofun
    · exact .still idle alike nofun owed
    · cases no
  | directSetIpv4Broadcasts | directSetAddress => rw [step]; exact .still idle {} nofun
  | directLearn4 => rw [step.2]; exact .still idle {} nofun

/-- **What the events `more` do**, on a link that tests no address. -/
theorem bare_passed (config : Untested c₀) (idle : Idle cs.state.nd)
    (runs : Machines.Rfc.Runs (· = cs) (LinkConfigStep c₀) more cs') :
    Passed cs.state.nd (more.flatMap (linkConfigRfc c₀).up) (more.countP (·.request6.isSome)) cs'.state.nd := by
  induction runs with
  | nil same => subst same; exact .still idle {} nofun
  | snoc _ step ih =>
    rw [List.flatMap_append, List.countP_append, List.flatMap_singleton, List.countP_singleton]
    exact ih.trans (config_step config ih.idle step)

/-- A new link knows nobody and has no address. -/
theorem idle_init : Idle (linkConfigInit c₀).state.nd := ⟨fun _ => rfl, fun _ => rfl, nofun⟩

variable {lm : _root_.Link.Calls.LinkMemory} {ahead : Prop} {s : lm.State} {h : LinkCrossed}

/-- Where nothing waits in the link, nothing does in its rules. -/
theorem BareIpLogRel.none_waits (rel : BareIpLogRel ahead c₀ s l h) (none_ : s.owed_up_len = 0#usize)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs) : cs.state.nd.owedUp = [] := by
  obtain ⟨_, runs', _, inv, _⟩ := rel
  have same := (linkConfigRuns_agree runs runs').2.owedUp_perm
  rw [inv.owed_up_eq, none_] at same
  exact same.eq_nil

/-- An address is the one whose octets a report has. -/
theorem eq_of_octets {a b : U128} (same : (ip6Of a).toList = bytes16 b) : a = b := bytes16_inj ((ip6Of_toList a).symm.trans same)

/-- The addresses of the link are those of its rules. -/
theorem BareIpLogRel.own6_iff (rel : BareIpLogRel ahead c₀ s l h)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs) {a : U128} :
    a ∈ (givenOwn s).map (·.address) ↔ ∃ own ∈ cs.state.nd.own, own.address = ip6Of a := by
  obtain ⟨_, runs', reads⟩ := rel.reads
  rw [(linkConfigRuns_agree runs runs').2.own_eq, ← List.mem_map, reads.own6, List.mem_map, List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨congrArg ip6Of, ip6Of_inj⟩

#print axioms bare_passed
#print axioms BareIpLogRel.own6_iff
#print axioms BareIpLogRel.none_waits

end LinkLayerForm
