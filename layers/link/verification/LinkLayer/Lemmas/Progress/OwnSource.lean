import LinkLayer.Lemmas.Progress.OwnNodup

/-! # Where an IPv6 address of the interface comes from

`Named q a`: the address `a` is the interface's, or was and is a duplicate. Only a request to take `a`
makes it so, and a request to give it up ends it. An address is an anycast address only when it was
asked for as one. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- `a` is an address of the interface, or one found a duplicate. -/
def Named (q : _root_.Link.Calls.State) (a : Ip6) : Prop :=
  a ∈ q.nd.own.map (·.address) ∨ a ∈ q.dups.map Prod.fst

/-- An address of the interface, and whether it is an anycast address. -/
def addressKind (o : OwnAddress) : Ip6 × Bool := (o.address, o.anycast)

/-- No address of the interface has a lifetime that ends. -/
def Untimed (n : _root_.Link.Calls.NdState) : Prop := ∀ o ∈ n.own, o.validUntil = none

/-- The addresses of `n'` are those of `n`: `n'` has no other, nor one as an anycast address that was none. While
IPv6 is on and no lifetime ends, each address of `n` stays, but one in `lost`. -/
structure OwnFrom (n n' : _root_.Link.Calls.NdState) (lost : Ip6 → Prop := fun _ => False) : Prop where
  source : ∀ p ∈ n'.own.map addressKind, p ∈ n.own.map addressKind
  on : n'.ipv6Disabled = false → n.ipv6Disabled = false
  stays : n'.ipv6Disabled = false → Untimed n → Untimed n' ∧
    ∀ a ∈ n.own.map (·.address), a ∈ n'.own.map (·.address) ∨ lost a

variable {n m n' : _root_.Link.Calls.NdState} {lost : Ip6 → Prop}

theorem OwnFrom.address (from_ : OwnFrom n n' lost) {a : Ip6}
    (found : a ∈ n'.own.map (·.address)) : a ∈ n.own.map (·.address) := by
  obtain ⟨o, member, rfl⟩ := List.mem_map.mp found
  obtain ⟨o', member', same⟩ := List.mem_map.mp (from_.source _ (List.mem_map_of_mem member))
  exact List.mem_map.mpr ⟨o', member', congrArg Prod.fst same⟩

private theorem OwnFrom.trans (first : OwnFrom n m) (next : OwnFrom m n' lost) : OwnFrom n n' lost where
  source p found := first.source p (next.source p found)
  on off := first.on (next.on off)
  stays off untimed := by
    obtain ⟨mid, kept⟩ := first.stays (next.on off) untimed
    obtain ⟨last, kept'⟩ := next.stays off mid
    exact ⟨last, fun a member => kept' a ((kept a member).resolve_right id)⟩

private theorem OwnFrom.imp {more : Ip6 → Prop} (from_ : OwnFrom n n' lost) (weaker : ∀ a, lost a → more a) :
    OwnFrom n n' more :=
  { from_ with stays := fun on untimed =>
      ⟨(from_.stays on untimed).1, fun a member => ((from_.stays on untimed).2 a member).imp id (weaker a)⟩ }

/-- Each address keeps its place, its kind and its lifetime. -/
private theorem OwnFrom.of_map {f : OwnAddress → OwnAddress} (own : n'.own = n.own.map f)
    (same : ∀ o, addressKind (f o) = addressKind o ∧ (f o).validUntil = o.validUntil)
    (off : n'.ipv6Disabled = n.ipv6Disabled) : OwnFrom n n' lost where
  source p found := by
    rw [own, List.map_map] at found
    obtain ⟨o, member, rfl⟩ := List.mem_map.mp found
    exact List.mem_map.mpr ⟨o, member, (same o).1.symm⟩
  on on_ := off ▸ on_
  stays _ untimed := by
    rw [Untimed, own]
    refine ⟨fun o member => ?_, fun a member => .inl ?_⟩
    · obtain ⟨o, there, rfl⟩ := List.mem_map.mp member
      exact (same o).2.trans (untimed o there)
    · obtain ⟨o, there, rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨f o, List.mem_map_of_mem there, congrArg Prod.fst (same o).1⟩

private theorem OwnFrom.of_own (own : n'.own = n.own) (off : n'.ipv6Disabled = n.ipv6Disabled) : OwnFrom n n' lost :=
  .of_map (f := id) (by rw [own, List.map_id]) (fun _ => ⟨rfl, rfl⟩) off

private theorem setTest_from (n : _root_.Link.Calls.NdState) (a : Ip6) (d : Dad) : OwnFrom n (n.setTest a d) lost := by
  refine .of_map rfl (fun o => ?_) rfl
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem ages_from {now : Nat} {reports : List StackBoundary.AddressReport}
    (ages : Ages now n.own n'.own reports) (off : n'.ipv6Disabled = n.ipv6Disabled) : OwnFrom n n' where
  source p found := by
    obtain ⟨o', member, rfl⟩ := List.mem_map.mp found
    rw [ages.1] at member
    obtain ⟨o, member, aged⟩ := List.mem_filterMap.mp member
    refine List.mem_map.mpr ⟨o, member, ?_⟩
    unfold age at aged
    split at aged <;> (try cases aged) <;> rfl
  on on_ := off ▸ on_
  stays _ untimed := by
    have aged : ∀ o ∈ n.own, ∃ o', (age now o).1 = some o' ∧ o'.address = o.address ∧ o'.validUntil = none := by
      intro o member
      have never := untimed o member
      have valid : addressState now o.validUntil o.preferredUntil ≠ .invalid := by
        simp only [addressState, never]; cases alive now o.preferredUntil <;> simp [alive]
      unfold age
      split
      · exact absurd ‹_› valid
      all_goals exact ⟨_, rfl, rfl, never⟩
    rw [Untimed, ages.1]
    refine ⟨fun o' member => ?_, fun a member => .inl ?_⟩
    · obtain ⟨o, member, eq⟩ := List.mem_filterMap.mp member
      obtain ⟨_, eq', _, never⟩ := aged o member
      cases eq.symm.trans eq'
      exact never
    · obtain ⟨o, there, rfl⟩ := List.mem_map.mp member
      obtain ⟨o', eq, named, _⟩ := aged o there
      exact List.mem_map.mpr ⟨o', List.mem_filterMap.mpr ⟨o, there, eq⟩, named⟩

private theorem ownFrom_ends {c : _root_.Link.Calls.Config} {a : Ip6} {v : DadVerdict} (ends : n.Ends c a v n') :
    OwnFrom n n' fun b => b = a ∧ v = .duplicate := by
  obtain ⟨own', reports, ⟨disabled, -, -, verdict⟩, rfl⟩ := ends
  have ended : OwnFrom n { n with own := own' } fun b => b = a ∧ v = .duplicate := by
    cases v with
    | pending => exact .of_own verdict rfl
    | unique => exact .of_map verdict (fun o => by split <;> exact ⟨rfl, rfl⟩) rfl
    | duplicate =>
      subst verdict
      refine ⟨((List.filter_sublist).map _).subset, id, fun _ untimed =>
        ⟨fun o member => untimed o (List.mem_filter.mp member).1, fun b member => ?_⟩⟩
      obtain ⟨o, there, rfl⟩ := List.mem_map.mp member
      by_cases same : o.address = a
      · exact .inr ⟨same, rfl⟩
      · exact .inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨there, by simpa using same⟩))
  refine ⟨fun p found => ended.source p ?_, fun on => (Bool.or_eq_false_iff.mp on).1, fun on untimed => ?_⟩
  · dsimp only at found
    split at found
    · exact ((List.filter_sublist).map _).subset found
    · exact found
  · dsimp only at on
    have kept := ended.stays (Bool.or_eq_false_iff.mp on).1 untimed
    unfold Untimed at kept ⊢
    dsimp only at kept ⊢
    rw [ite_eq_right (by rw [on]; exact Bool.false_ne_true)]
    exact kept

private theorem tentative_of_test {a : Ip6} {d : Dad} (test : n.test a = some d) : n.tentative a = true := by
  rw [_root_.Link.Calls.NdState.tentative, test]; rfl

/-- The address a message may find a duplicate: the target of a solicitation or an advertisement. -/
private def Targets (body : Body) (a : Ip6) : Prop :=
  body = .ns a ∨ ∃ router solicited override, body = .na router solicited override a

private theorem ownFrom_accepts {c : _root_.Link.Calls.Config} {t : Nat}
    {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'} {declined : Bool} {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) :
    OwnFrom n n' fun a => Targets body a ∧ n.tentative a = true := by
  have observed : ∀ (a : Ip6) (e : Option Entry) (d : Bool), (n.observe t a e d).own = n.own :=
    fun a e d => _root_.Link.Calls.NdState.observe_own n t a e d
  have still : ∀ (a : Ip6) (e : Option Entry) (d : Bool), (n.observe t a e d).ipv6Disabled = n.ipv6Disabled :=
    fun _ _ d => by cases d <;> rfl
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]; exact .of_own rfl rfl
          · exact (ownFrom_ends h).imp (by rintro _ ⟨rfl, -⟩; exact ⟨.inl rfl, tentative_of_test ‹_›⟩)
        · split at h
          · rw [h]; exact setTest_from _ _ _
          · exact ((setTest_from _ _ _).trans (ownFrom_ends h)).imp
              (by rintro _ ⟨rfl, -⟩; exact ⟨.inl rfl, tentative_of_test ‹_›⟩)
    · split at h
      · obtain ⟨-, h⟩ := h
        repeat' split at h
        all_goals rw [h]; exact .of_own (observed _ _ _) (still _ _ _)
      · split at h
        · exact h.elim
        · rw [h]; exact .of_own rfl rfl
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact (ownFrom_ends h).imp (by rintro _ ⟨rfl, -⟩; exact ⟨.inr ⟨_, _, _, rfl⟩, tentative_of_test ‹_›⟩)
      · split at h
        · rw [h]; exact .of_own rfl rfl
        · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged h; rw [h]; exact .of_own rfl rfl
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    rcases h with ⟨-, -, -, -, h⟩ | ⟨-, -, h⟩ <;>
      (obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h; rw [h]; exact .of_own (observed _ _ _) (still _ _ _))
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]
    exact .of_own (observed _ _ _) (still _ _ _)
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]; exact .of_own rfl rfl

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

/-- An address that the interface lost to a test is on the list of duplicates. -/
private theorem dups_of_lost {q : _root_.Link.Calls.State} {n' : _root_.Link.Calls.NdState} {a : Ip6} {dis : Bool}
    (tentative : q.nd.tentative a = true) (gone : a ∉ n'.own.map (·.address)) :
    a ∈ (if (q.nd.tentative a && !n'.tentative a && !n'.assigned a) = true then
      if q.dups.any (fun p => p.1 == a) then q.dups else q.dups ++ [(a, dis)]
      else q.dups).map Prod.fst := by
  have untested : n'.tentative a = false := Bool.eq_false_iff.mpr fun is => gone (tentative_mem is)
  have unassigned : n'.assigned a = false := Bool.eq_false_iff.mpr fun is => by
    obtain ⟨o, member, same⟩ := List.any_eq_true.mp is
    exact gone (List.mem_map.mpr ⟨o, member, by simpa using (Bool.and_eq_true_iff.mp same).1⟩)
  rw [tentative, untested, unassigned]
  change a ∈ (if q.dups.any (fun p => p.1 == a) = true then q.dups else q.dups ++ [(a, dis)]).map Prod.fst
  split
  next listed =>
    obtain ⟨p, member, same⟩ := List.any_eq_true.mp listed
    exact List.mem_map.mpr ⟨p, member, by simpa using same⟩
  · simp

private theorem dups_stay {q : _root_.Link.Calls.State} {target a : Ip6} {left lost dis : Bool}
    (found : a ∈ q.dups.map Prod.fst) :
    a ∈ (if (q.nd.tentative target && left && lost) = true then
      if q.dups.any (fun p => p.1 == target) then q.dups else q.dups ++ [(target, dis)]
      else q.dups).map Prod.fst := by
  split
  · split
    · exact found
    · rw [List.map_append]; exact List.mem_append_left _ found
  · exact found

/-- The IPv6 addresses of `q'` come from `q`, and each of `q` stays or is found a duplicate. Only a request about an
IPv4 address changes those. -/
structure OwnedFrom (q : _root_.Link.Calls.State) (e : _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  own : OwnFrom q.nd q'.nd fun a => a ∈ q'.dups.map Prod.fst
  dups : ∀ a ∈ q'.dups.map Prod.fst, Named q a
  dups_stay : ∀ a ∈ q.dups.map Prod.fst, a ∈ q'.dups.map Prod.fst
  addrs4 : (∀ rq, e ≠ .address4 rq) → q'.addrs4 = q.addrs4

private theorem from_of_own {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} (own : OwnFrom q.nd q'.nd)
    (dups : q'.dups = q.dups := by rfl)
    (addrs4 : (∀ rq, e ≠ .address4 rq) → q'.addrs4 = q.addrs4 := by exact fun _ => rfl) : OwnedFrom q e q' :=
  ⟨own.imp nofun, fun _ found => .inr (dups ▸ found), fun _ found => dups ▸ found, addrs4⟩

private theorem unchanged {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (own : q'.nd.own = q.nd.own := by rfl) (off : q'.nd.ipv6Disabled = q.nd.ipv6Disabled := by rfl)
    (dups : q'.dups = q.dups := by rfl)
    (addrs4 : (∀ rq, e ≠ .address4 rq) → q'.addrs4 = q.addrs4 := by exact fun _ => rfl) : OwnedFrom q e q' :=
  from_of_own (.of_own own off) dups addrs4

/-- The events that are no request for an address give none, and find no duplicate but of one there was. -/
theorem owned_of_step {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (other : ∀ t rq own reports, e ≠ .request t rq own reports) :
    OwnedFrom q e q' := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact unchanged
  | deferred t =>
    obtain ⟨-, m, -, src, -, rfl⟩ := hstep
    exact unchanged
  | tick t =>
    obtain ⟨-, m, -, rfl⟩ := hstep
    exact unchanged
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    exact unchanged
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      exact unchanged
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      have own := ownFrom_accepts hacc
      cases body with
      | ns _ | na _ _ _ _ =>
        refine ⟨⟨own.source, own.on, fun on untimed => ?_⟩, fun _ => dups_from, fun _ => dups_stay, fun _ => rfl⟩
        obtain ⟨last, kept⟩ := own.stays on untimed
        refine ⟨last, fun a member => or_iff_not_imp_left.mpr fun gone => ?_⟩
        obtain ⟨targets, tentative⟩ := (kept a member).resolve_left gone
        rcases targets with eq | ⟨_, _, _, eq⟩ <;> cases eq
        exact dups_of_lost tentative gone
      | ra _ _ _ _ _ _ | redirect _ _ | rs =>
        have stays := own.imp (more := fun _ => False) fun _ lost => by rcases lost.1 with eq | ⟨_, _, _, eq⟩ <;> cases eq
        exact from_of_own ⟨stays.source, stays.on, stays.stays⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | ns t target act _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | nsUnsendable t target act =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | nsEnds t target =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact from_of_own ((setTest_from _ _ _).trans (.of_own rfl rfl))
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hends := hstep.ends
    obtain rfl := hstep.next
    exact from_of_own (((ownFrom_ends hends).imp (more := fun _ => False) fun _ lost => nomatch lost.2).trans
      (.of_own rfl rfl))
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | nud t a ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    refine unchanged ?_ ?_ <;>
    · unfold _root_.Link.Calls.NdState.applyNud
      dsimp only
      split
      · rfl
      · split <;> split <;> rfl
  | resolve t a =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split
      · exact unchanged
      · exact unchanged
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      split
      · exact unchanged
      · exact unchanged
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | evict t cl a =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hb := hstep.body
    cases cl with
    | peer =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact unchanged
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact unchanged
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact unchanged
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact unchanged
  | collectDest _ =>
    subst hstep
    exact unchanged
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact unchanged
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact unchanged
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hages := hstep.ages
    obtain rfl := hstep.next
    exact from_of_own (ages_from hages rfl)
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split
      · exact unchanged (addrs4 := fun other => absurd rfl (other _))
      · exact unchanged
    | withdraw _ =>
      subst hstep
      exact unchanged (addrs4 := fun other => absurd rfl (other _))
  | request t _ _ _ =>
    exact absurd rfl (other _ _ _ _)
  | confirm t cf =>
    obtain ⟨-, m, -, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · exact unchanged
    · exact unchanged
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    exact unchanged
  | deviceRefusedSend _ _ _ =>
    subst hstep
    exact unchanged
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      obtain rfl := hstep.next
      exact unchanged
    | keep => subst hstep; exact unchanged
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      have from_ := owned_of_step hstep (by simp)
      exact { from_ with addrs4 := fun _ => from_.addrs4 nofun }
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    exact unchanged
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact unchanged
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

/-- The events that are no request for an address name none. -/
theorem named_of_step {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (other : ∀ t rq own reports, e ≠ .request t rq own reports)
    {a : Ip6} (named : Named q' a) : Named q a := by
  have from_ := owned_of_step hstep other
  exact named.elim (fun found => .inl (from_.own.address found)) (from_.dups a)

/-- While IPv6 is on and no lifetime ends, such an event leaves every name. -/
theorem named_stays {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (other : ∀ t rq own reports, e ≠ .request t rq own reports)
    (on : q'.nd.ipv6Disabled = false) (untimed : Untimed q.nd) {a : Ip6} (named : Named q a) : Named q' a :=
  have from_ := owned_of_step hstep other
  named.elim ((from_.own.stays on untimed).2 a) fun found => .inr (from_.dups_stay a found)

/-- A request makes an address an anycast address only by asking for one. -/
theorem given_of_request {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest} {own : List OwnAddress} {reports : List StackBoundary.AddressReport}
    (step : _root_.Link.Calls.Step c q (.request t rq own reports) q') {p : Ip6 × Bool}
    (found : p ∈ q'.nd.own.map addressKind) :
    (∃ b preferred valid, rq = .install b p.2 preferred valid) ∨ p ∈ q.nd.own.map addressKind := by
  obtain ⟨-, m, -, ⟨refused, -, -, rfl⟩ | ⟨allowed, -, nonce, -, -, rfl⟩⟩ := step
  · exact .inr found
  · cases rq with
    | install b anycast preferred valid =>
      rcases allowed with ⟨addr, same, -, -, -, h⟩ | ⟨-, rfl, -⟩
      · split at h <;>
        · obtain ⟨rfl, -⟩ := h
          rw [List.map_append] at found
          rcases List.mem_append.mp found with old | new
          · exact .inr (((List.filter_sublist).map _).subset old)
          · cases List.mem_singleton.mp new
            exact .inl ⟨b, preferred, valid, rfl⟩
      · exact .inr found
    | withdraw b =>
      rcases allowed with ⟨addr, same, rfl, -⟩ | ⟨none_, rfl, -⟩
      · exact .inr (((List.filter_sublist).map _).subset found)
      · exact .inr found

/-- A request names the address it asks to take, if IPv6 is on, and ends the name of the one it gives up. -/
theorem named_of_request {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest} {own : List OwnAddress} {reports : List StackBoundary.AddressReport}
    (step : _root_.Link.Calls.Step c q (.request t rq own reports) q') {a : Ip6} (named : Named q' a) :
    match rq with
    | .install b .. => (a.toList = b ∧ q.nd.ipv6Disabled = false) ∨ Named q a
    | .withdraw b => a.toList ≠ b ∧ Named q a := by
  obtain ⟨-, m, -, ⟨refused, -, -, rfl⟩ | ⟨allowed, taken, nonce, -, -, rfl⟩⟩ := step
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
              exact .inl ⟨same, taken.1⟩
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

/-- A request leaves IPv6 on or off. -/
theorem ipv6Disabled_of_request {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest} {own : List OwnAddress} {reports : List StackBoundary.AddressReport}
    (step : _root_.Link.Calls.Step c q (.request t rq own reports) q') : q'.nd.ipv6Disabled = q.nd.ipv6Disabled := by
  obtain ⟨-, m, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step <;> rfl

end LinkLayerProgress
