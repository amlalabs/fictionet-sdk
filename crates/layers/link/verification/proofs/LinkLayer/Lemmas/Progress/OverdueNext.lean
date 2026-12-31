import RfcFormLinkCalls.Routers
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station
import LinkLayer.Lemmas.Progress.KeepsDeferrals
import LinkLayer.Lemmas.Progress.NsKind
import LinkLayer.Lemmas.Progress.OwnNodup
import LinkLayer.Lemmas.Progress.OverdueBackAccepts
import LinkLayer.Lemmas.Progress.OverdueBackParts

/-! # A step at the clock makes nothing overdue the time after

A step at the RFC state's clock `T` (other than a deferral) makes nothing
overdue at `T + 1` that was not already: every timer it starts, restarts or
stamps runs from `T`, plus RetransTimer or a fixed delay, plus the slack; and
it moves no frame back from a deferral (`NdState.Moved` reads only the
recorded deferrals, which it keeps). With a deferral recorded at `T`, every
frame due by `T` is moved at `T + 1`, so an advertisement or solicitation
that became sendable at `T` is not overdue then. Owed solicitations match
their entry's state (`NsKind`) and each address is in `own` once
(`OwnNodup`). -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem step_back {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hne : ∀ t, e ≠ .deferred t) {T : Nat}
    (hT' : q'.arp.clock = T) (hk : NsKind q.nd) (hnd : OwnNodup q.nd) : Back c T q.nd q'.nd := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    obtain rfl := hstep.next
    back_same
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact back_refl _ _ _
  | deferred t =>
    exact absurd rfl (hne t)
  | tick t =>
    obtain ⟨-, m, -, rfl⟩ := hstep
    back_same
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    back_same
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      back_same
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      obtain rfl : t = T := hT'
      exact (back_accepts hk hnd hacc).trans (by back_same)
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    back_same
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    back_same
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    back_same
  | ns t target act _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    obtain rfl : t = T := hT'
    exact back_solicit q.nd target act _ (by simp) (fun x hx => by simp [hx]) _ (fun x hx => by simp [hx]) m
  | nsUnsendable t target act =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    obtain rfl : t = T := hT'
    exact back_since q.nd target m
  | nsEnds t _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, en, hstep⟩ := hstep
    obtain rfl := hstep.next
    obtain rfl : t = T := hT'
    exact (back_setEntry hk _ _ false).trans (by back_same)
  | dadNs t a _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    obtain rfl : t = T := hT'
    exact back_dadSend q.nd a _ _ m
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hends := hstep.ends
    obtain rfl := hstep.next
    exact (back_ends hnd hends).trans (by back_same)
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    back_same
  | nud t a ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    obtain rfl : t = T := hT'
    exact (back_applyNud hk _ a ev).trans (by back_same)
  | resolve t a =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hnone := hstep.uncached
    obtain rfl := hstep.next
    obtain rfl : t = T := hT'
    have hmv : (q.nd.cache a).map (·.reach) ≠
        (nudStep none (.send (q.nd.routers a).isSome)).1.map (·.reach) := by
      rw [hnone]; simp [nudStep]
    exact ((back_setEntry hk a _ false).trans
      (back_act (cap := none)
        (fun _ => Nat.le_of_eq (setEntry_since_self (Or.inl hmv)).symm)
        (fun _ => Nat.le_of_eq (setEntry_unsendableBase_self hmv).symm))).trans (by back_same)
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split
      · back_same
      · back_same
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      have hno : ∀ r', (nudStep (some en) (.send r')).2 = [] := by
        intro r'; simp only [nudStep]; split <;> rfl
      have htT : t = T := by
        rw [← hT']; dsimp only; split <;> rfl
      subst htT
      split
      · refine (back_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans
          ((back_setEntry (hk.frame rfl rfl) hop _ false).trans (back_act (cap := none)
            (fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)
            (fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)))
      · refine (back_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans
          ((back_setEntry (hk.frame rfl rfl) hop _ false).trans (back_act (cap := none)
            (fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)
            (fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)))
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    obtain rfl : t = T := hT'
    exact (back_setEntry hk _ _ false).trans (by back_same)
  | evict t cl a =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hb := hstep.body
    cases cl with
    | peer | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · obtain rfl : t = T := hT'
        exact (back_setEntry hk a none false).trans (by back_same)
      · back_same
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · obtain rfl : t = T := hT'
        exact (back_setEntry hk a none false).trans (by back_same)
      · obtain rfl : t = T := hT'
        exact (back_setEntry hk a none false).trans (by back_same)
      · back_same
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    back_same
  | collectDest _ =>
    subst hstep
    back_same
  | collectRouter t a =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact (back_dropRouter q.nd a (q.nd.dest.dropRouter a) m).trans (by back_same)
  | routerExpires t a =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact (back_dropRouter q.nd a (q.nd.dest.dropRouter a) m).trans (by back_same)
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hages := hstep.ages
    obtain rfl := hstep.next
    obtain ⟨rfl, -⟩ := hages
    exact back_age hnd t _ _ m
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split
      · back_same
      · back_same
    | withdraw _ =>
      subst hstep
      back_same
  | request t rq own' reports =>
    obtain ⟨-, m, -, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨hallow, hmatch, nonce, -, -, rfl⟩
    · back_same
    · refine back_own rfl rfl rfl rfl rfl rfl rfl rfl fun x d' hx => ?_
      obtain ⟨o, ho, hoa, hos⟩ := mem_of_test hx
      cases rq with
      | install a anycast pref val =>
        obtain ⟨-, ⟨addr', haddr'⟩, -, -⟩ := hmatch
        rcases hallow with ⟨addr, hal, -, -, -, hbr⟩ | ⟨hno, -, -⟩
        · have hown : ∀ o2 ∈ without q.nd.own addr, ∀ d, o2.status = .tentative d →
              o2.address = x → d.sent ≠ c.transmits ∨
                (q.nd.test x = some d ∧
                  (if x.toList = a then [] else q.nd.dadTimes x) = q.nd.dadTimes x) := by
            intro o2 ho2 d hs hox
            simp only [without, List.mem_filter, bne_iff_ne, ne_eq] at ho2
            refine Or.inr ⟨test_of_mem hnd ho2.1 hox hs, ?_⟩
            have hxa : x.toList ≠ a := by
              intro h
              rw [← hal] at h
              exact ho2.2 (hox.trans (Vector.toList_inj.mp h))
            simp [hxa]
          split at hbr
          · rename_i hneed
            obtain ⟨rfl, -⟩ := hbr
            rcases List.mem_append.mp ho with ho | ho
            · exact hown o ho d' hos hoa
            · simp only [List.mem_singleton] at ho
              subst ho
              left
              cases hos
              simp only [NeedsDad, Bool.and_eq_true, bne_iff_ne, ne_eq] at hneed
              exact fun h => hneed.1 h.symm
          · obtain ⟨rfl, -⟩ := hbr
            rcases List.mem_append.mp ho with ho | ho
            · exact hown o ho d' hos hoa
            · simp only [List.mem_singleton] at ho
              subst ho
              cases hos
        · exact absurd ⟨addr', haddr'⟩ hno
      | withdraw a =>
        right
        refine ⟨test_of_sub hnd (fun o' ho' d hs => ?_) hx, rfl⟩
        rcases hallow with ⟨addr, -, rfl, -⟩ | ⟨-, rfl, -⟩
        · exact List.mem_of_mem_filter ho'
        · exact ho'
  | confirm t cf =>
    obtain ⟨-, m, -, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · obtain rfl : t = T := hT'
      have hno : (nudStep (q.nd.cache a) (Confirm.event cf)).2 = [] := by
        simp only [Confirm.event]
        rcases q.nd.cache a with _ | en
        · rfl
        · simp only [nudStep]; split <;> rfl
      let res := nudStep (q.nd.cache a) (Confirm.event cf)
      have h1 : Back c t q.nd (q.nd.setEntry t a res.1 (res.1.any (·.reach == .reachable))) :=
        back_setEntry hk a res.1 (res.1.any (·.reach == .reachable))
      have h2 : Back c t (q.nd.setEntry t a res.1 (res.1.any (·.reach == .reachable)))
          (q.nd.setObservedEntry t a res.1 (res.1.any (·.reach == .reachable))) := by back_same
      have h3 : Back c t (q.nd.setObservedEntry t a res.1 (res.1.any (·.reach == .reachable)))
          ((q.nd.setObservedEntry t a res.1 (res.1.any (·.reach == .reachable))).act a res.2) :=
        back_act (cap := none)
          (fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)
          (fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)
      exact ((h1.trans h2).trans h3).trans (by back_same)
    · back_same
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    exact back_refl _ _ _
  | deviceRefusedSend _ _ _ =>
    subst hstep
    exact back_refl _ _ _
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      obtain rfl := hstep.next
      back_same
    | keep => subst hstep; exact back_refl _ _ _
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_back hstep (fun t h => by cases h) hT' hk hnd
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    back_same
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact back_refl _ _ _
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_keep_nsKind {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (h : NsKind q.nd) : NsKind q'.nd := by
  induction hruns with
  | nil h0 => subst h0; exact h
  | snoc _ hstep ih => exact step_nsKind hstep ih

theorem runs_keep_ownNodup {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (h : OwnNodup q.nd) : OwnNodup q'.nd := by
  induction hruns with
  | nil h0 => subst h0; exact h
  | snoc _ hstep ih => exact step_ownNodup hstep ih

/-- What a run at `T` leaves overdue the time after was overdue then before it: every timer it starts, it starts
at `T`, and what waited for an address test it put off. -/
theorem runs_overdue_next_back {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hne : ∀ e ∈ es, ∀ t, e ≠ .deferred t) {t : Nat} (puts : PutsOff t q.nd es)
    (hslack : 1 ≤ c.timerSlack) {T : Nat} (hT : q.arp.clock = T) (hT' : q'.arp.clock = T)
    (hdef : (q.nd.deferrals T).isSome) (hkind : NsKind q.nd)
    (hnodup : (q.nd.own.map (·.address)).Nodup)
    (hod : q'.nd.Overdue c (T + 1)) : q.nd.Overdue c (T + 1) := by
  have back : Back c T q.nd q'.nd := by
    clear puts hod
    induction hruns with
    | nil h => subst h; exact back_refl _ _ _
    | @snoc log q₁ q₂ ev hpre hstep ih =>
      have hne1 := fun e he => hne e (List.mem_append_left _ he)
      have hlast := hne ev (by simp)
      have h1 := (runs_nsFine hpre hne1).1
      have h2 := (step_nsFine hstep hlast).1
      exact (ih hne1 (by omega)).trans
        (step_back hstep hlast hT' (runs_keep_nsKind hpre hkind) (runs_keep_ownNodup hpre hnodup))
  exact back_overdue back (runs_keeps_deferrals hruns hne) hdef hslack hod (hT ▸ puts.due hruns hne)

end LinkLayerProgress
