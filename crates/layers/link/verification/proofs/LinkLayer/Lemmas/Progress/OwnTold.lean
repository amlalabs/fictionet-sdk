import LinkLayer.Lemmas.Progress.OwnSource

/-! # What an event has wait for IP, and which assigned addresses it keeps

An event adds a failed next hop, the link's parameters, or a report to what waits for IP (`Notice`). It reports an address
as assigned only when the address is. An assigned IPv6 address whose lifetime does not end stays assigned until a request
gives it up or asks for it again. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open _root_.Link.Calls (NdState Up State Ev Step Accepts EvictClaim StepOwn pushOwedUp)

set_option autoImplicit false

namespace LinkLayerProgress

variable {c : _root_.Link.Calls.Config} {n n' : NdState} {a : Ip6} {u : Up}

theorem assigned_iff : n.assigned a = true ↔ ∃ o ∈ n.own, o.address = a ∧ ∃ deprecated, o.status = .assigned deprecated := by
  simp only [NdState.assigned, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases o.status <;> simp

/-- What an event may add to what waits for IP, when it leaves the interface as `n`. -/
def Notice (n : NdState) : Up → Prop
  | .report (.assigned address) => ∃ a : Ip6, a.toList = address ∧ n.assigned a = true
  | .report _ | .parameters _ | .unreachable .. => True
  | _ => False

/-- A notice that is no report. -/
private def Other (u : Up) : Prop := (∃ hop silent, u = .unreachable hop silent) ∨ ∃ told, u = .parameters told

private theorem Other.notice (other : Other u) : Notice n u := by
  rcases other with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial

/-- The change from `n` to `n'` keeps each assigned address, if none is held twice and none has a lifetime that ends, and
adds only notices to what waits for IP. It gives none a lifetime that ends. -/
structure Tells (n n' : NdState) : Prop where
  untimed : Untimed n → Untimed n'
  kept : OwnNodup n → Untimed n → ∀ a, n.assigned a = true → n'.assigned a = true
  owed : ∀ u ∈ n'.owedUp, u ∈ n.owedUp ∨ Notice n' u

private theorem Tells.of_own (own : n'.own = n.own) (owed : ∀ u ∈ n'.owedUp, u ∈ n.owedUp ∨ Other u) : Tells n n' :=
  ⟨fun old => by rwa [Untimed, own], fun _ _ a assigned => by rwa [NdState.assigned, own], fun u here => (owed u here).imp_right Other.notice⟩

private theorem Tells.still (own : n'.own = n.own := by rfl) (owed : n'.owedUp = n.owedUp := by rfl) : Tells n n' :=
  .of_own own fun _ here => .inl (owed ▸ here)

private theorem Tells.failed {hop : List UInt8} {silent : Bool} (own : n'.own = n.own := by rfl)
    (owed : n'.owedUp = n.owedUp ++ [.unreachable hop silent] := by rfl) : Tells n n' :=
  .of_own own fun _ here => (List.mem_append.mp (owed ▸ here)).imp_right fun new => .inl ⟨_, _, List.mem_singleton.mp new⟩

/-- A change to neither. -/
private theorem Tells.unread {m : NdState} (tells : Tells n m) (own : n'.own = m.own := by rfl)
    (owed : n'.owedUp = m.owedUp := by rfl) : Tells n n' := by
  have still : ∀ a, n'.assigned a = m.assigned a := fun a => by rw [NdState.assigned, own]; rfl
  refine ⟨fun old => by rw [Untimed, own]; exact tells.untimed old,
    fun once untimed a assigned => still a ▸ tells.kept once untimed a assigned, fun u here =>
    (tells.owed u (owed ▸ here)).imp_right fun notice => ?_⟩
  unfold Notice at notice ⊢
  simpa only [still] using notice

private theorem mem_push {cap : Option Nat} {owed more : List Up} (here : u ∈ pushOwedUp cap owed more) :
    u ∈ owed ∨ u ∈ more := by
  unfold pushOwedUp at here
  split at here
  exacts [.inl here, List.mem_append.mp here]

private theorem tell_owed {cap : Option Nat} {router : Option Ip6} (here : u ∈ (n.tell cap router).owedUp) :
    u ∈ n.owedUp ∨ Other u := by
  unfold NdState.tell at here
  split at here
  · exact .inl here
  · exact (List.mem_append.mp here).imp_right fun new => .inr ⟨_, List.mem_singleton.mp new⟩

private theorem changed_tells {m : NdState} {cap : Option Nat} {router : Option Ip6}
    (changed : m.RoutersChanged cap router n') (own : m.own = n.own := by rfl)
    (owed : m.owedUp = n.owedUp := by rfl) : Tells n n' := by
  obtain ⟨-, rfl⟩ := changed
  split
  · exact .still own owed
  · exact .of_own ((NdState.tell_own ..).trans own) fun _ here => owed ▸ tell_owed here

private theorem act_owed {actions : List Action} {cap : Option Nat} (here : u ∈ (n.act a actions cap).owedUp) :
    u ∈ n.owedUp ∨ Other u := by
  refine (mem_push here).imp_right fun new => ?_
  split at new
  · exact .inl ⟨_, _, List.mem_singleton.mp new⟩
  · exact (List.not_mem_nil new).elim

private theorem afterNud_tells (n : NdState) (t : Nat) (a : Ip6) (ev : Event) (router : Option Ip6) :
    Tells n (n.afterNud c t a ev router) := by
  have applied : ∀ cap hold, (n.applyNud cap hold t a ev).own = n.own ∧
      ∀ u ∈ (n.applyNud cap hold t a ev).owedUp, u ∈ n.owedUp ∨ Other u := by
    intro cap hold
    unfold NdState.applyNud
    dsimp only
    split
    · exact ⟨rfl, fun _ => .inl⟩
    · split <;> split <;> exact ⟨rfl, fun _ here => act_owed (n := n.setEntry ..) here⟩
  have passed : (n.passedNud c t a ev).own = n.own ∧ ∀ u ∈ (n.passedNud c t a ev).owedUp, u ∈ n.owedUp ∨ Other u := by
    unfold NdState.passedNud
    dsimp only
    split <;> exact applied _ _
  unfold NdState.afterNud
  dsimp only
  split
  · exact .of_own ((NdState.tell_own ..).trans passed.1) fun u here => (tell_owed here).elim (passed.2 u) .inr
  · exact .of_own passed.1 passed.2

private theorem ends_tells {v : DadVerdict} (ends : n.Ends c a v n') (tested : ∃ d, n.test a = some d) : Tells n n' := by
  obtain ⟨own, reports, ⟨disabled, -, rfl, verdict⟩, rfl⟩ := ends
  have stays {b : Ip6} (assigned : ∃ o ∈ own, o.address = b ∧ ∃ deprecated, o.status = .assigned deprecated) :
      NdState.assigned { n with own := if (n.ipv6Disabled || (v.report a disabled).toList.any fun
          | .duplicate _ d => d | _ => false) = true then own.filter (fun o => match o.status with
            | .assigned _ => true | .tentative _ => false) else own } b = true := by
    obtain ⟨o, here, same, _, status⟩ := assigned
    refine assigned_iff.mpr ⟨o, ?_, same, _, status⟩
    dsimp only
    split
    · exact List.mem_filter.mpr ⟨here, by rw [status]⟩
    · exact here
  obtain ⟨d, test⟩ := tested
  obtain ⟨o, there, same, tentative⟩ := mem_of_test test
  refine ⟨fun old o here => ?_, fun once _ b assigned => stays ?_, fun u here => (mem_push here).imp_right fun new => ?_⟩
  · have inside : o ∈ own := by dsimp only at here; split at here; exacts [(List.mem_filter.mp here).1, here]
    clear here
    cases v <;> dsimp only at verdict <;> subst verdict
    · exact old o inside
    · exact old o (List.mem_filter.mp inside).1
    · obtain ⟨_, there, rfl⟩ := List.mem_map.mp inside
      have never := old _ there
      split <;> exact never
  · obtain ⟨o', here, same', deprecated, status⟩ := assigned_iff.mp assigned
    have other : o'.address ≠ a := fun eq => by
      have := once
      obtain rfl : o' = o := List.inj_on_of_nodup_map once here there (eq.trans same.symm)
      rw [status] at tentative
      cases tentative
    cases v with
    | pending => exact verdict ▸ ⟨o', here, same', _, status⟩
    | unique => exact verdict ▸ ⟨o', List.mem_map.mpr ⟨o', here, ite_eq_right other⟩, same', _, status⟩
    | duplicate => exact verdict ▸ ⟨o', List.mem_filter.mpr ⟨here, by simpa using other⟩, same', _, status⟩
  · obtain ⟨report, told, rfl⟩ := List.mem_map.mp new
    cases v with
    | pending => cases told
    | duplicate => cases List.mem_singleton.mp told; trivial
    | unique =>
      cases List.mem_singleton.mp told
      exact ⟨a, rfl, stays (verdict ▸ ⟨_, List.mem_map_of_mem there, by rw [ite_eq_left same]; exact ⟨same, _, rfl⟩⟩)⟩

private theorem setTest_tells (n : NdState) (a : Ip6) (d : Dad) : Tells n (n.setTest a d) := by
  refine ⟨fun old o here => ?_, fun _ _ b assigned => ?_, fun _ here => .inl here⟩
  · obtain ⟨_, there, rfl⟩ := List.mem_map.mp here
    have never := old _ there
    split <;> [split; skip] <;> exact never
  obtain ⟨o, here, same, _, status⟩ := assigned_iff.mp assigned
  refine assigned_iff.mpr ⟨o, List.mem_map.mpr ⟨o, here, ?_⟩, same, _, status⟩
  rw [status]
  split <;> rfl

private theorem Tells.after_test {d : Dad} (next : Tells (n.setTest a d) n') : Tells n n' where
  untimed old := next.untimed ((setTest_tells n a d).untimed old)
  kept once untimed b assigned :=
    next.kept (ownNodup_setTest once _ _) ((setTest_tells n a d).untimed untimed) b
      ((setTest_tells n a d).kept once untimed b assigned)
  owed := next.owed

private theorem observe_own_owed (n : NdState) (t : Nat) (a : Ip6) (entry : Option Entry) (declined : Bool) :
    (n.observe t a entry declined).own = n.own ∧ (n.observe t a entry declined).owedUp = n.owedUp := by
  cases declined <;> exact ⟨rfl, rfl⟩

private theorem accepts_tells {t : Nat} {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'}
    {declined : Bool} {selected : Option Ip6} (accepts : Accepts c n t ip icmp body os n' declined selected) :
    Tells n n' := by
  have observed (a entry) := observe_own_owed n t a entry declined
  cases body with
  | ns target =>
    simp only [Accepts, NdState.WithObservation] at accepts
    split at accepts
    next d test =>
      split at accepts
      · exact accepts.elim
      · split at accepts <;> split at accepts
        · exact accepts ▸ .still
        · exact ends_tells accepts ⟨d, test⟩
        · exact accepts ▸ setTest_tells ..
        · exact (ends_tells accepts ⟨_, by rw [test_setTest_self, test]; rfl⟩).after_test
    · split at accepts
      · obtain ⟨-, accepts⟩ := accepts
        repeat' split at accepts
        all_goals exact accepts ▸ .still (observed ..).1 (observed ..).2
      · split at accepts
        · exact accepts.elim
        · exact accepts ▸ .still
  | na router solicited override target =>
    simp only [Accepts] at accepts
    split at accepts
    · exact accepts.elim
    · split at accepts
      next d test => exact ends_tells accepts ⟨d, test⟩
      · split at accepts
        · exact accepts ▸ .still
        · split at accepts
          · obtain ⟨-, rfl⟩ := accepts
            split
            · exact .of_own rfl fun _ here => act_owed (n := n.setObservedEntry ..) here
            · exact .of_own (NdState.tell_own ..) fun _ here =>
                (tell_owed here).elim (act_owed (n := n.setObservedEntry ..)) .inr
          · exact accepts ▸ .of_own rfl fun _ here => act_owed (n := n.setObservedEntry ..) here
  | ra hop managed other lifetime reachable retrans =>
    simp only [Accepts, NdState.WithObservation] at accepts
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := accepts <;> split <;> first
      | exact .still (observed ..).1 (observed ..).2
      | exact .of_own ((NdState.tell_own ..).trans (observed ..).1) fun _ here =>
          (tell_owed here).imp_left fun here => (observed ..).2 ▸ here
  | redirect target destination =>
    obtain ⟨-, rfl⟩ := accepts
    exact .still (observed ..).1 (observed ..).2
  | rs =>
    simp only [Accepts] at accepts
    split at accepts
    · exact accepts.elim
    · exact accepts ▸ .still

private theorem ages_tells {now : Nat} {reports : List StackBoundary.AddressReport} (ages : Ages now n.own n'.own reports)
    {cap : Option Nat} (owed : n'.owedUp = pushOwedUp cap n.owedUp (reports.map Up.report)) : Tells n n' where
  untimed old o here := by
    rw [ages.1] at here
    obtain ⟨before, there, aged⟩ := List.mem_filterMap.mp here
    have never := old before there
    unfold age at aged
    split at aged <;> cases aged <;> exact never
  kept _ untimed a assigned := by
    obtain ⟨o, here, same, d, status⟩ := assigned_iff.mp assigned
    have never := untimed o here
    refine assigned_iff.mpr ?_
    rw [ages.1]
    have aged : ∃ o', (age now o).1 = some o' ∧ o'.address = a ∧ ∃ d, o'.status = .assigned d := by
      unfold age
      rw [status, addressState, never]
      cases alive now o.preferredUntil <;> cases d <;> simp [alive, same, status]
    obtain ⟨o', eq, named⟩ := aged
    exact ⟨o', List.mem_filterMap.mpr ⟨o, here, eq⟩, named⟩
  owed u here := by
    rw [owed] at here
    refine (mem_push here).imp_right fun new => ?_
    obtain ⟨report, told, rfl⟩ := List.mem_map.mp new
    rw [ages.2] at told
    obtain ⟨o, -, told⟩ := List.mem_filterMap.mp told
    unfold age at told
    split at told <;> cases told <;> trivial

/-- **An event that is no request for an address** keeps each assigned address, and adds only notices. -/
theorem tells_of_step {q q' : State} {e : Ev} (step : Step c q e q')
    (other : ∀ t rq own reports, e ≠ .request t rq own reports) : Tells q.nd q'.nd := by
  cases e with
  | nd b f t ip icmp out disables declined router =>
    obtain ⟨-, -, -, -, -, m, -, step⟩ := step
    cases out with
    | accept body os =>
      obtain ⟨_, accepts, -, rfl⟩ := step
      exact (accepts_tells accepts).unread
    | discard =>
      dsimp only at step
      split at step
      · exact step.elim
      · obtain ⟨-, rfl⟩ := step; exact .still
    | routerRedirect => cases step
  | arpResolutionFailed =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := step
    exact .failed
  | dadNs t _ _ _ _ _ _ =>
    obtain ⟨d, _, sent⟩ := LinkStep.dadNs_iff.mp step
    rw [sent.next]
    exact (setTest_tells q.nd _ ⟨d.sent + 1, d.received⟩).unread
  | dadEnd =>
    obtain ⟨d, _, _, ended⟩ := LinkStep.dadEnd_iff.mp step
    rw [ended.next]
    exact (ends_tells ended.ends ⟨d, ended.test_eq⟩).unread
  | nud t a ev router =>
    obtain ⟨-, -, -, _, -, -, rfl⟩ := step
    exact (afterNud_tells q.nd t a ev router).unread
  | resolve t a =>
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    refine .of_own rfl fun _ here => ?_
    dsimp only at here
    exact act_owed here
  | send6 =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, step⟩ := step
    dsimp only at step
    split_ifs at step <;> first
      | (subst step; exact .still)
      | (obtain ⟨_, _, -, -, -, -, rfl⟩ := step
         refine .of_own rfl fun _ here => ?_
         dsimp only at here
         exact act_owed here)
  | evict t claim =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    cases claim <;> simp only [EvictClaim.Removes] at step <;> casesm* _ ∨ _, _ ∧ _, ∃ _, _ <;> subst_vars <;>
      first | exact .still | exact .failed
  | nsEnds =>
    obtain ⟨_, _, ended⟩ := LinkStep.nsEnds_iff.mp step
    rw [ended.next]
    refine .of_own rfl fun _ here => (List.mem_append.mp here).imp_right fun new => ?_
    split at new
    · exact .inl ⟨_, _, List.mem_singleton.mp new⟩
    · cases new
  | collectRouter => obtain ⟨-, -, _, -, _, changed, rfl⟩ := step; exact changed_tells changed
  | routerExpires =>
    obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step
    exact changed_tells changed
  | age => obtain ⟨-, ages, _, -, rfl⟩ := step; exact ages_tells ages rfl
  | request => exact absurd rfl (other _ _ _ _)
  | confirm =>
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · refine .of_own rfl fun _ here => ?_
      dsimp only at here
      exact act_owed here
    · exact .still
  | up =>
    obtain ⟨pre, post, owed, step⟩ := step
    have rest : ∀ u ∈ pre ++ post, u ∈ q.nd.owedUp := by rw [owed]; simp only [List.mem_append]; grind
    dsimp only at step
    split_ifs at step
    · obtain ⟨-, rfl⟩ := step; exact .of_own rfl fun u here => .inl (rest u here)
    · obtain ⟨-, rfl⟩ := step; exact .of_own (NdState.tell_own ..) fun u here => (tell_owed here).imp_left (rest u)
    · exact step ▸ .of_own rfl fun u here => .inl (rest u here)
  | address4 rq => cases rq <;> dsimp only [Step] at step <;> (try split at step) <;> exact step ▸ .still
  | deviceRefusedOwn f dropped =>
    cases dropped <;> dsimp only [Step, StepOwn] at step <;> (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars <;> exact .still
  | _ => dsimp only [Step] at step; try casesm* _ ∧ _, ∃ _, _
         subst_vars; exact .still

/-! ## A request for an address -/

section

variable {q q' : State} {t : Nat} {rq : StackBoundary.AddressRequest} {own : List OwnAddress}
  {reports : List StackBoundary.AddressReport}

/-- A request adds only notices. -/
theorem request_owed (step : Step c q (.request t rq own reports) q') :
    ∀ u ∈ q'.nd.owedUp, u ∈ q.nd.owedUp ∨ Notice q'.nd u := by
  obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨allowed, -, _, -, -, rfl⟩⟩ := step
  · exact fun _ => .inl
  intro u here
  refine (mem_push (cap := c.maxOwedUp) here).imp_right fun new => ?_
  obtain ⟨report, told, rfl⟩ := List.mem_map.mp new
  cases rq with
  | withdraw => rcases allowed with ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> cases told
  | install =>
    rcases allowed with ⟨addr, rfl, -, -, -, h⟩ | ⟨-, -, rfl⟩
    · split at h
      · obtain ⟨-, rfl⟩ := h; cases told
      · obtain ⟨rfl, rfl⟩ := h
        cases List.mem_singleton.mp told
        exact ⟨addr, rfl, assigned_iff.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, _, rfl⟩⟩
    · cases told

/-- A request for an address without a lifetime gives none a lifetime that ends. -/
theorem request_untimed (step : Step c q (.request t rq own reports) q')
    (lasts : ∀ b anycast preferred valid, rq = .install b anycast preferred valid → valid = none)
    (old : Untimed q.nd) : Untimed q'.nd := by
  obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨allowed, -, _, -, -, rfl⟩⟩ := step
  · exact old
  have kept {addr : Ip6} (o) (here : o ∈ without q.nd.own addr) : o.validUntil = none := old o (List.mem_filter.mp here).1
  cases rq with
  | withdraw => rcases allowed with ⟨_, -, rfl, -⟩ | ⟨-, rfl, -⟩ <;> [exact kept; exact old]
  | install =>
    cases lasts _ _ _ _ rfl
    rcases allowed with ⟨_, -, -, -, -, h⟩ | ⟨-, rfl, -⟩
    · intro o here
      split at h <;> obtain ⟨rfl, -⟩ := h <;>
        exact (List.mem_append.mp here).elim (kept o) fun new => by cases List.mem_singleton.mp new; rfl
    · exact old

/-- One for an address that has a test first has nothing wait for IP. -/
theorem request_owes_none (tests : c.transmits ≠ 0) (step : Step c q (.request t rq own reports) q')
    (plain : ∀ b anycast preferred valid, rq = .install b anycast preferred valid → anycast = false) :
    q'.nd.owedUp = q.nd.owedUp := by
  obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨allowed, -, _, -, -, rfl⟩⟩ := step
  · rfl
  obtain rfl : reports = [] := by
    cases rq with
    | withdraw => rcases allowed with ⟨_, -, -, told⟩ | ⟨-, -, told⟩ <;> exact told
    | install b anycast =>
      rcases allowed with ⟨_, -, -, -, -, h⟩ | ⟨-, -, told⟩
      · rw [plain _ _ _ _ rfl, ite_eq_left (by simp [NeedsDad, tests])] at h
        exact h.2
      · exact told
  dsimp only
  split <;> simp

/-- A request keeps every assigned address but the one it is about. -/
theorem request_keeps_assigned (step : Step c q (.request t rq own reports) q')
    (taken : ∀ b anycast preferred valid, rq = .install b anycast preferred valid → b ≠ a.toList)
    (given_ : ∀ b, rq = .withdraw b → b ≠ a.toList) (assigned : q.nd.assigned a = true) :
    q'.nd.assigned a = true := by
  obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨allowed, -, _, -, -, rfl⟩⟩ := step
  · exact assigned
  obtain ⟨o, here, rfl, status⟩ := assigned_iff.mp assigned
  refine assigned_iff.mpr ⟨o, ?_, rfl, status⟩
  have stays {addr : Ip6} (other : addr.toList ≠ o.address.toList) : o ∈ without q.nd.own addr :=
    List.mem_filter.mpr ⟨here, by simpa using fun same : o.address = addr => other (congrArg _ same.symm)⟩
  cases rq with
  | withdraw =>
    rcases allowed with ⟨_, rfl, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [stays (given_ _ rfl), here]
  | install =>
    rcases allowed with ⟨_, rfl, -, -, -, h⟩ | ⟨-, rfl, -⟩
    · split at h <;> exact h.1 ▸ List.mem_append_left _ (stays (taken _ _ _ _ rfl))
    · exact here

end

end LinkLayerProgress
