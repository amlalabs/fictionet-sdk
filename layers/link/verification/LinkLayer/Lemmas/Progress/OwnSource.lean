import LinkLayer.Lemmas.Progress.OwnNodup

/-! # Where an IPv6 address of the interface comes from

`Named q a`: the address `a` is the interface's, or was and is a duplicate. Only a request to take `a`
makes it so, and a request to give it up ends it. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- `a` is an address of the interface, or one found a duplicate. -/
def Named (q : _root_.Link.Calls.State) (a : Ip6) : Prop :=
  a ∈ q.nd.own.map (·.address) ∨ a ∈ q.dups.map Prod.fst

/-- `n'` has no address that `n` has not. -/
def OwnFrom (n n' : _root_.Link.Calls.NdState) : Prop :=
  ∀ a ∈ n'.own.map (·.address), a ∈ n.own.map (·.address)

private theorem OwnFrom.of_own {n n' : _root_.Link.Calls.NdState} (same : n'.own = n.own) : OwnFrom n n' := by
  intro a found; rwa [same] at found

private theorem ownFrom_ends {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState} {a : Ip6}
    {v : DadVerdict} (ends : n.Ends c a v n') : OwnFrom n n' := by
  obtain ⟨own', reports, ⟨disabled, -, -, verdict⟩, rfl⟩ := ends
  have sub : (own'.map (·.address)).Sublist (n.own.map (·.address)) := by
    cases v with
    | pending => rw [verdict]
    | unique =>
      rw [verdict, List.map_map]
      have : ((fun o : OwnAddress => o.address) ∘ fun o =>
          if o.address = a then { o with status := .assigned false } else o) = (·.address) := by
        funext o; simp only [Function.comp]; split <;> rfl
      rw [this]
    | duplicate => rw [verdict]; exact without_sublist _ _
  intro b found
  dsimp only at found
  split at found
  · exact sub.subset (((List.filter_sublist).map _).subset found)
  · exact sub.subset found

private theorem ownFrom_accepts {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState} {t : Nat}
    {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'} {declined : Bool} {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) : OwnFrom n n' := by
  have observed : ∀ (a : Ip6) (e : Option Entry) (d : Bool), (n.observe t a e d).own = n.own :=
    fun a e d => _root_.Link.Calls.NdState.observe_own n t a e d
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]; exact .of_own rfl
          · exact ownFrom_ends h
        · split at h
          · rw [h]; intro a found; rwa [setTest_addresses] at found
          · intro a found
            have := ownFrom_ends h a found
            rwa [setTest_addresses] at this
    · split at h
      · obtain ⟨-, h⟩ := h
        repeat' split at h
        all_goals rw [h]; exact .of_own (observed _ _ _)
      · split at h
        · exact h.elim
        · rw [h]; exact .of_own rfl
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact ownFrom_ends h
      · split at h
        · rw [h]; exact .of_own rfl
        · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged h; rw [h]; exact .of_own rfl
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    rcases h with ⟨-, -, -, -, h⟩ | ⟨-, -, h⟩ <;>
      (obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h; rw [h]; exact .of_own (observed _ _ _))
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]
    exact .of_own (observed _ _ _)
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]; exact .of_own rfl

private theorem tentative_mem {n : _root_.Link.Calls.NdState} {a : Ip6} (tentative : n.tentative a = true) :
    a ∈ n.own.map (·.address) := by
  obtain ⟨d, test⟩ := Option.isSome_iff_exists.mp tentative
  obtain ⟨o, member, same, _⟩ := mem_of_test test
  exact List.mem_map.mpr ⟨o, member, same⟩

/-- A duplicate found by a received packet was an address under test. -/
private theorem dups_from {q : _root_.Link.Calls.State} {target a : Ip6} {left lost dis : Bool}
    (found : a ∈ (if (q.nd.tentative target && left && lost) = true then
      if q.dups.any (fun p => p.1 == target) then q.dups else q.dups ++ [(target, dis)]
      else q.dups).map Prod.fst) : Named q a := by
  split at found
  next test =>
    split at found
    · exact .inr found
    · rw [List.map_append] at found
      rcases List.mem_append.mp found with old | new
      · exact .inr old
      · cases List.mem_singleton.mp new
        exact .inl (tentative_mem (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1)
  · exact .inr found

private theorem Named.sub {q q' : _root_.Link.Calls.State} (own : OwnFrom q.nd q'.nd) (dups : q'.dups = q.dups)
    {a : Ip6} : Named q' a → Named q a := by
  rintro (found | found)
  · exact .inl (own a found)
  · exact .inr (dups ▸ found)

/-- The events that are no request for an address name none. -/
theorem named_of_step {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (other : ∀ t rq own reports, e ≠ .request t rq own reports)
    {a : Ip6} : Named q' a → Named q a := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact id
  | deferred t =>
    obtain ⟨-, m, -, src, -, rfl⟩ := hstep
    exact id
  | tick t =>
    obtain ⟨-, m, -, rfl⟩ := hstep
    exact id
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    exact id
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      exact id
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      rintro (found | found)
      · exact .inl (ownFrom_accepts hacc _ found)
      · dsimp only at found
        cases body with
        | ns _ | na _ _ _ _ => exact dups_from found
        | ra _ _ _ _ _ _ | redirect _ _ | rs => exact .inr found
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | ns t target act _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | nsUnsendable t target act =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    refine Named.sub ?_ ?_
    · exact fun a found => by rwa [setTest_addresses] at found
    · rfl
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hends := hstep.ends
    obtain rfl := hstep.next
    refine Named.sub ?_ ?_
    · exact fun a found => ownFrom_ends hends a found
    · rfl
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | nud t a ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    refine Named.sub (.of_own ?_) ?_
    swap; · rfl
    unfold _root_.Link.Calls.NdState.applyNud
    dsimp only
    split
    · rfl
    · split <;> split <;> rfl
  | resolve t a =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split
      · exact id
      · exact id
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      split
      · exact id
      · exact id
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | evict t cl a =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hb := hstep.body
    cases cl with
    | peer =>
      obtain ⟨_, _, _, _, _, rfl⟩ := hb
      exact id
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact id
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact id
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact id
  | collectDest _ =>
    subst hstep
    exact id
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact id
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact id
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hages := hstep.ages
    obtain rfl := hstep.next
    obtain ⟨rfl, -⟩ := hages
    refine Named.sub ?_ ?_
    · exact fun a found => (ages_sublist _ _).subset found
    · rfl
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split
      · exact id
      · exact id
    | withdraw _ =>
      subst hstep
      exact id
  | request t _ _ _ =>
    exact absurd rfl (other _ _ _ _)
  | confirm t cf =>
    obtain ⟨-, m, -, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact id
    · exact id
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    exact id
  | deviceRefusedSend _ _ _ =>
    subst hstep
    exact id
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      obtain rfl := hstep.next
      exact id
    | keep => subst hstep; exact id
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact named_of_step hstep (by simp)
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    exact id
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact id
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

/-- A request names the address it asks to take, and ends the name of the one it gives up. -/
theorem named_of_request {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest} {own : List OwnAddress} {reports : List StackBoundary.AddressReport}
    (step : _root_.Link.Calls.Step c q (.request t rq own reports) q') {a : Ip6} (named : Named q' a) :
    match rq with
    | .install b .. => a.toList = b ∨ Named q a
    | .withdraw b => a.toList ≠ b ∧ Named q a := by
  obtain ⟨-, m, -, ⟨refused, -, -, rfl⟩ | ⟨allowed, -, nonce, -, -, rfl⟩⟩ := step
  · cases rq with
    | install => exact .inr named
    | withdraw => exact refused.elim
  · cases rq with
    | install b anycast preferred valid =>
      rcases named with found | found
      · rcases allowed with ⟨addr, same, -, -, -, h⟩ | ⟨-, rfl, -⟩
        · split at h <;>
          · obtain ⟨rfl, -⟩ := h
            rw [List.map_append] at found
            rcases List.mem_append.mp found with old | new
            · exact .inr (.inl ((without_sublist _ _).subset old))
            · cases List.mem_singleton.mp new
              exact .inl same
        · exact .inr (.inl found)
      · exact .inr (.inr (((List.filter_sublist).map _).subset found))
    | withdraw b =>
      rcases named with found | found
      · rcases allowed with ⟨addr, same, rfl, -⟩ | ⟨none_, rfl, -⟩
        · refine ⟨fun eq => ?_, .inl ((without_sublist _ _).subset found)⟩
          have : a = addr := Vector.toList_inj.mp (eq.trans same.symm)
          exact not_mem_without _ _ (this ▸ found)
        · exact ⟨fun eq => none_ ⟨a, eq⟩, .inl found⟩
      · refine ⟨?_, .inr (((List.filter_sublist).map _).subset found)⟩
        obtain ⟨d, member, rfl⟩ := List.mem_map.mp found
        have := (List.mem_filter.mp member).2
        simpa using this

end LinkLayerProgress
