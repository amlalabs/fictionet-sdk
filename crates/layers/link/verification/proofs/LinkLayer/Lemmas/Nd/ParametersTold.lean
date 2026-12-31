import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own

/-! # What Link tells IP of its parameters

A router comes on the Default Router List by a Router Advertisement that the host takes, and the source of one is link-local
(RFC 4861 section 6.1.2). A default router is one of the list. So a router that Link names to IP has a link-local address. An
advertisement that changes the MTU has the parameters owed to IP, or owed again once a report handed up leaves room. So IP has the
link's MTU once nothing is owed (`ParametersTold.step`). -/

open Machines
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open _root_.Link.Calls (NdState Up Step StepOwn pushOwedUp parametersUntold)

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- The parameters name no router, or one with a link-local address. -/
def NamesLocal (p : StackBoundary.LinkParameters) : Prop :=
  ∀ r, p.router = some r → ∃ a : Ip6, a.toList = r ∧ isLinkLocal a = true

/-- The MTU that IP has for the link once it was told `us`, if it had `mtu`: that of the last parameters that IPv6 can use. -/
def mtuTold (mtu : Nat) (us : List Up) : Nat :=
  us.foldl (fun mtu u => match u with
    | .parameters p => if minLinkMtu ≤ p.linkMtu then p.linkMtu else mtu
    | _ => mtu) mtu

theorem mtuTold_append (mtu : Nat) (us more : List Up) : mtuTold mtu (us ++ more) = mtuTold (mtuTold mtu us) more :=
  List.foldl_append ..

theorem mtuTold_quiet {mtu : Nat} {us : List Up} (quiet : ∀ p, .parameters p ∉ us) : mtuTold mtu us = mtu := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | parameters p => exact (quiet p List.mem_cons_self).elim
    | _ => exact ih fun p is => quiet p (.tail _ is)

theorem mtuTold_same {mtu : Nat} {us : List Up} (same : ∀ p, .parameters p ∈ us → p.linkMtu = mtu) : mtuTold mtu us = mtu := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    replace ih := ih fun p is => same p (.tail _ is)
    cases u with
    | parameters p =>
      change mtuTold (if minLinkMtu ≤ p.linkMtu then p.linkMtu else mtu) us = mtu
      rwa [same p (.head _), ite_self]
    | _ => exact ih

/-- IP, which was told of `mtu`, has the link's MTU, and all that it is still to be told gives the same. -/
def MtuNow (mtu : Nat) (n : NdState) : Prop :=
  mtu = n.vars.linkMtu ∧ ∀ p, .parameters p ∈ n.owedUp → p.linkMtu = n.vars.linkMtu

/-- The routers listed, and those in the parameters owed to IP, have link-local addresses. IP, which was told of `mtu`, has the
link's MTU (`MtuNow`). Else an advertisement came since (`still` says that none did), and IP has the MTU once it took what is owed,
unless the parameters wait for a place. -/
structure ParametersTold (c : _root_.Link.Calls.Config) (still : Prop) (mtu : Nat) (n : NdState) : Prop where
  listed : ∀ a, (n.routers a).isSome = true → isLinkLocal a = true
  owed : ∀ p, .parameters p ∈ n.owedUp → NamesLocal p
  mtu : MtuNow mtu n ∨ ¬ still ∧ c.bareIp = false ∧ minLinkMtu ≤ n.vars.linkMtu ∧ (mtuTold mtu n.owedUp = n.vars.linkMtu ∨
    n.routerTold = some parametersUntold ∧ c.maxOwedUp.any (· ≤ n.owedUp.length) = true)

variable {c : _root_.Link.Calls.Config} {still : Prop} {mtu : Nat} {n n₁ n₂ n₃ : NdState} {a : Ip6} {d : Option Ip6}
    {cap : Option Nat} {t : Nat}

/-- `n₂` lists no router that `n₁` does not, and owes IP no parameters that `n₁` does not. -/
structure Fewer (n₁ n₂ : NdState) : Prop where
  listed : ∀ a, (n₂.routers a).isSome = true → (n₁.routers a).isSome = true
  owed : ∃ more, n₂.owedUp = n₁.owedUp ++ more ∧ ∀ p, .parameters p ∉ more
  mtu : n₂.vars.linkMtu = n₁.vars.linkMtu := by rfl
  told : n₂.routerTold = n₁.routerTold := by rfl

theorem Fewer.of_eq (routers : n₂.routers = n₁.routers := by rfl) (owed : n₂.owedUp = n₁.owedUp := by rfl)
    (mtu : n₂.vars.linkMtu = n₁.vars.linkMtu := by rfl) (told : n₂.routerTold = n₁.routerTold := by rfl) : Fewer n₁ n₂ :=
  ⟨fun _ => routers ▸ id, ⟨[], by rw [owed, List.append_nil], fun _ => List.not_mem_nil⟩, mtu, told⟩

theorem Fewer.trans (first : Fewer n₁ n₂) (next : Fewer n₂ n₃) : Fewer n₁ n₃ := by
  obtain ⟨more, is, no⟩ := first.owed
  obtain ⟨more', is', no'⟩ := next.owed
  exact ⟨fun a is => first.listed a (next.listed a is), ⟨more ++ more', by rw [is', is, List.append_assoc],
    fun p here => (List.mem_append.mp here).elim (no p) (no' p)⟩, next.mtu.trans first.mtu, next.told.trans first.told⟩

theorem ParametersTold.fewer (was : ParametersTold c still mtu n₁) (fewer : Fewer n₁ n₂) : ParametersTold c still mtu n₂ := by
  obtain ⟨more, is, no⟩ := fewer.owed
  have old {p} (here : .parameters p ∈ n₂.owedUp) := (List.mem_append.mp (is ▸ here)).resolve_right (no p)
  refine ⟨fun a is => was.listed a (fewer.listed a is), fun p here => was.owed p (old here), ?_⟩
  unfold MtuNow
  rw [fewer.mtu]
  refine was.mtu.imp (.imp_right fun same p here => same p (old here)) ?_
  rw [is, mtuTold_append, mtuTold_quiet no, fewer.told, List.length_append]
  refine .imp_right (.imp_right (.imp_right (.imp_right (.imp_right fun full => ?_))))
  obtain ⟨most, some_, le⟩ := (Option.any_eq_true ..).mp full
  exact (Option.any_eq_true ..).mpr ⟨most, some_, by simp only [decide_eq_true_eq] at le ⊢; omega⟩

private theorem pushed (owed : List Up) {extra : List Up} (no : ∀ p, .parameters p ∉ extra) :
    ∃ more, pushOwedUp cap owed extra = owed ++ more ∧ ∀ p, .parameters p ∉ more := by
  unfold pushOwedUp
  split
  · exact ⟨[], (List.append_nil _).symm, fun _ => List.not_mem_nil⟩
  · exact ⟨extra, rfl, no⟩

/-- One more notice that a neighbour does not answer names no router. -/
private theorem failed_fewer (n : NdState) (a : Ip6) (silent m : Bool) :
    Fewer n { n with owedUp := n.owedUp ++ [Up.unreachable a.toList silent], missedDeadline := m } :=
  ⟨fun _ => id, ⟨_, rfl, by simp⟩, rfl, rfl⟩

private theorem act_fewer (n : NdState) (a : Ip6) (acts : List Action) (cap : Option Nat) : Fewer n (n.act a acts cap) where
  listed x is := by
    dsimp only [NdState.act] at is
    split at is
    · dsimp only at is
      split at is
      · cases is
      · exact is
    · exact is
  owed := pushed _ (by split <;> simp)

private theorem observe_fewer (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry) (declined : Bool) :
    Fewer n (n.observe t a e declined) := by
  cases declined <;> exact .of_eq

private theorem ends_fewer {v : DadVerdict} (ends : n₁.Ends c a v n₂) : Fewer n₁ n₂ := by
  obtain ⟨_, _, -, rfl⟩ := ends
  exact ⟨fun _ => id, pushed _ (by simp), rfl, rfl⟩

private theorem dropped_fewer (n : NdState) (a : Ip6) (places : List (Option Ip6)) (dest : DestinationCache) (m : Bool) :
    Fewer n { n with
      routers := fun x => if x = a then none else n.routers x
      routerPlaces := places, dest := dest, missedDeadline := m } where
  listed x is := by
    dsimp only at is
    split at is
    · cases is
    · exact is
  owed := ⟨[], (List.append_nil _).symm, fun _ => List.not_mem_nil⟩

private theorem applyNud_fewer (n : NdState) (cap : Option Nat) (t : Nat) (a : Ip6) (ev : Event) :
    Fewer n (n.applyNud cap t a ev) := by
  unfold NdState.applyNud
  dsimp only
  split
  · exact .of_eq
  · refine (Fewer.of_eq (n₂ := n.setEntry t a (nudStep (n.cache a) ev).1 false)).trans
      ((act_fewer _ a (nudStep (n.cache a) ev).2 cap).trans ?_)
    split <;> split <;> exact .of_eq

private theorem listed_of_default (default : n.DefaultRouter d) {r : Ip6} (is : d = some r) : (n.routers r).isSome = true := by
  subst is
  exact default.1

/-- The parameters as they are now are owed, or wait for a place. -/
private theorem ParametersTold.tell (listed : ∀ a, (n.routers a).isSome = true → isLinkLocal a = true)
    (owed : ∀ p, .parameters p ∈ n.owedUp → NamesLocal p)
    (known : MtuNow mtu n ∨ ¬ still ∧ c.bareIp = false ∧ minLinkMtu ≤ n.vars.linkMtu)
    (default : ∀ r, d = some r → (n.routers r).isSome = true) : ParametersTold c still mtu (n.tell c.maxOwedUp d) where
  listed := by rw [NdState.tell_routers]; exact listed
  owed p is := by
    unfold NdState.tell at is
    split at is
    · exact owed p is
    rcases List.mem_append.mp is with is | is
    · exact owed p is
    · cases List.mem_singleton.mp is
      intro r named
      obtain ⟨router, is, rfl⟩ := Option.map_eq_some_iff.mp named
      exact ⟨router, rfl, listed router (default router is)⟩
  mtu := by
    unfold NdState.tell
    split
    next full => exact known.imp id fun ⟨moved, wired, least⟩ => ⟨moved, wired, least, .inr ⟨rfl, full⟩⟩
    · refine known.imp (.imp_right fun same p is => ?_) fun ⟨moved, wired, least⟩ => ⟨moved, wired, least, .inl ?_⟩
      · rcases List.mem_append.mp is with is | is
        · exact same p is
        · cases List.mem_singleton.mp is
          rfl
      · rw [mtuTold_append]
        exact ite_eq_left least

private theorem ParametersTold.tells (was : ParametersTold c still mtu n)
    (default : ∀ r, d = some r → (n.routers r).isSome = true) :
    ParametersTold c still mtu (n.tell c.maxOwedUp d) :=
  .tell was.listed was.owed (was.mtu.imp_right fun ⟨moved, wired, least, _⟩ => ⟨moved, wired, least⟩) default

private theorem ParametersTold.changed (was : ParametersTold c still mtu n₁) (change : n₁.RoutersChanged c.maxOwedUp d n₂) :
    ParametersTold c still mtu n₂ := by
  obtain ⟨default, rfl⟩ := change
  split
  · exact was
  · exact was.tells fun _ => listed_of_default default

/-- An MTU option that a host may not use leaves the MTU (RFC 4861 section 6.3.4). -/
private theorem advertised_least (mtus : List Nat) (most mtu : Nat) :
    let after := mtus.foldl (fun m x => if minLinkMtu ≤ x ∧ x ≤ most then x else m) mtu
    after = mtu ∨ minLinkMtu ≤ after := by
  induction mtus generalizing mtu with
  | nil => exact .inl rfl
  | cons x mtus ih =>
    refine (ih _).elim (fun same => ?_) .inr
    dsimp only [List.foldl_cons] at same ⊢
    rw [same]
    split <;> [exact .inr (‹_ ∧ _›).1; exact .inl rfl]

/-- A Router Advertisement that changed the MTU has the parameters told. -/
private theorem ParametersTold.advertised (was : ParametersTold c still mtu n₁) (came : ¬ still ∧ c.bareIp = false)
    (listed : ∀ a, (n₂.routers a).isSome = true → isLinkLocal a = true) (owed : n₂.owedUp = n₁.owedUp)
    (told : n₂.routerTold = n₁.routerTold) (least : n₂.vars.linkMtu = n₁.vars.linkMtu ∨ minLinkMtu ≤ n₂.vars.linkMtu)
    (default : n₂.DefaultRouter d) {p : Prop} [Decidable p] (same : ¬ p → n₂.vars.linkMtu = n₁.vars.linkMtu) :
    ParametersTold c still mtu (if p then n₂.tell c.maxOwedUp d else n₂) := by
  have kept (is : n₂.vars.linkMtu = n₁.vars.linkMtu) : ParametersTold c still mtu n₂ :=
    ⟨listed, owed ▸ was.owed, by unfold MtuNow; rw [owed, told, is]; exact was.mtu⟩
  split
  · refine least.elim (fun is => (kept is).tells ?_) fun least => .tell listed (owed ▸ was.owed) (.inr ⟨came.1, came.2, least⟩) ?_
    all_goals exact fun _ => listed_of_default default
  next no => exact kept (same no)

private theorem ParametersTold.accepts {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'}
    {declined : Bool} (was : ParametersTold c still mtu n₁) (came : ¬ still ∧ c.bareIp = false)
    (source : ∀ hop managed other lifetime reachable retrans, body = .ra hop managed other lifetime reachable retrans →
      isLinkLocal ip.src = true)
    (accepts : _root_.Link.Calls.Accepts c n₁ t ip icmp body os n₂ declined d) : ParametersTold c still mtu n₂ := by
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at accepts
    refine was.fewer ?_
    split at accepts
    · split at accepts
      · exact accepts.elim
      · split at accepts
        · split at accepts
          · exact accepts ▸ .of_eq
          · exact ends_fewer accepts
        · split at accepts
          · exact accepts ▸ .of_eq
          · exact (Fewer.of_eq).trans (ends_fewer accepts)
    · split at accepts
      · obtain ⟨-, accepts⟩ := accepts
        repeat' split at accepts
        all_goals exact accepts ▸ (observe_fewer ..).trans .of_eq
      · split at accepts
        · exact accepts.elim
        · exact accepts ▸ .of_eq
  | na _ _ _ target =>
    simp only [_root_.Link.Calls.Accepts] at accepts
    split at accepts
    · exact accepts.elim
    · split at accepts
      · exact was.fewer (ends_fewer accepts)
      · split at accepts
        · exact accepts ▸ was
        · have updated := fun e sure acts =>
            was.fewer ((Fewer.of_eq (n₂ := n₁.setObservedEntry t target e sure)).trans (act_fewer _ target acts none))
          split at accepts
          · exact (updated ..).changed accepts
          · exact accepts ▸ updated ..
  | ra hop managed other lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at accepts
    obtain ⟨_, _, -, rfl, -, ⟨-, -, -, default, rfl⟩ | ⟨-, default, rfl⟩⟩ := accepts
    · refine was.advertised came ?_ ?_ ?_ ?_ default fun same => Decidable.of_not_not fun no => same (.inl no)
      exacts [was.listed, by cases declined <;> rfl, by cases declined <;> rfl, advertised_least _ _ _]
    · refine was.advertised came (fun x is => ?_) (by cases declined <;> rfl) (by cases declined <;> rfl) ?_ default
        fun same => Decidable.of_not_not fun no => same (.inl (.inl no))
      on_goal 2 => exact advertised_least _ _ _
      dsimp only at is
      split at is
      next same => exact same ▸ source _ _ _ _ _ _ rfl
      · exact was.listed x is
  | redirect target destination =>
    obtain ⟨-, rfl⟩ := accepts
    exact was.fewer ((observe_fewer ..).trans .of_eq)
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at accepts
    split at accepts
    · exact accepts.elim
    · exact accepts ▸ was

/-- The MTU that IP has for the link after the event `e`, if it had `mtu`. -/
def mtuAfter (mtu : Nat) : _root_.Link.Calls.Ev → Nat
  | .up u _ => mtuTold mtu [u]
  | _ => mtu

/-- **A step of Link keeps it**, for a host with the configured bound on the MTU. -/
theorem ParametersTold.step {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} (bound : c.configuredMtuBound = true)
    (was : ParametersTold c still mtu q.nd) (quiet : still → ∀ b, .frame b ∉ (_root_.Link.Calls.rfc c).below e)
        (step : Step c q e q') :
    ParametersTold c still (mtuAfter mtu e) q'.nd := by
  cases e with
  | nd _ _ t ip icmp out =>
    obtain ⟨-, wired, -, -, receives, m, -, outcome⟩ := step
    cases out with
    | discard =>
      dsimp only at outcome
      split at outcome
      · exact outcome.elim
      · obtain ⟨-, rfl⟩ := outcome; exact { was with }
    | accept body os =>
      obtain ⟨n', accepts, -, rfl⟩ := outcome
      refine { was.accepts ⟨fun none_ => quiet none_ _ List.mem_cons_self, wired⟩ (fun _ _ _ _ _ _ is => ?_) accepts with }
      subst is
      split at receives
      · rw [bound, Bool.true_or, ite_eq_left rfl] at receives
        exact receives_accept_ra receives
      · cases receives
    | routerRedirect => exact outcome.elim
  | nud t a ev router =>
    obtain ⟨-, -, -, m, -, selects, rfl⟩ := step
    have passed : ParametersTold c still mtu (q.nd.passedNud c t a ev) := by
      refine was.fewer ((applyNud_fewer q.nd c.resolutionOwedUp t a ev).trans ?_)
      unfold NdState.passedNud
      dsimp only
      split <;> exact .of_eq
    suffices ParametersTold c still mtu (q.nd.afterNud c t a ev router) from { this with }
    unfold NdState.afterNud
    dsimp only
    split
    next passes => exact passed.tells fun _ => listed_of_default (selects passes.1)
    · exact passed
  | collectRouter t a =>
    obtain ⟨-, -, m, -, _, changed, rfl⟩ := step
    exact (was.fewer (dropped_fewer ..)).changed changed
  | routerExpires t a =>
    obtain ⟨-, _, -, -, m, -, _, changed, rfl⟩ := step
    exact (was.fewer (dropped_fewer ..)).changed changed
  | up u selected =>
    obtain ⟨post, owed, after⟩ := step
    have now_ (known : MtuNow mtu q.nd) : MtuNow (mtuTold mtu [u]) { q.nd with owedUp := post } := by
      refine ⟨?_, fun p is => known.2 p (owed ▸ .tail _ is)⟩
      cases u with
      | parameters p =>
        dsimp only [mtuTold, List.foldl_cons, List.foldl_nil]
        split <;> [exact known.2 p (owed ▸ List.mem_cons_self); exact known.1]
      | _ => exact known.1
    have told := was.mtu
    rw [owed, ← List.singleton_append, mtuTold_append] at told
    have popped (kept : c.bareIp = false → q.nd.routerTold = some parametersUntold →
        c.maxOwedUp.any (· ≤ ([u] ++ post).length) = true → c.maxOwedUp.any (· ≤ post.length) = true) :
        ParametersTold c still (mtuTold mtu [u]) { q.nd with owedUp := post } :=
      ⟨was.listed, fun p is => was.owed p (owed ▸ .tail _ is), told.imp now_ fun ⟨moved, wired, least, told⟩ =>
        ⟨moved, wired, least, told.imp_right fun ⟨untold, full⟩ => ⟨untold, kept wired untold full⟩⟩⟩
    dsimp only at after
    split at after
    · obtain ⟨default, rfl⟩ := after
      dsimp only
      split
      next same =>
        refine popped fun _ untold => ?_
        have := was.listed _ (listed_of_default default (same.trans untold))
        exact absurd this (by decide)
      · exact .tell was.listed (fun p is => was.owed p (owed ▸ .tail _ is))
          (told.imp now_ fun ⟨moved, wired, least, _⟩ => ⟨moved, wired, least⟩) fun _ => listed_of_default default
    next more =>
      subst after
      refine popped fun wired _ full => ?_
      obtain ⟨most, some_, le⟩ := (Option.any_eq_true ..).mp full
      refine (Option.any_eq_true ..).mpr ⟨most, some_, ?_⟩
      have other : most ≠ (u :: post).length := fun is => more ⟨wired, by rw [some_, owed, is]⟩
      simp only [List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq] at le other ⊢
      omega
  | station =>
    obtain ⟨_, _, step⟩ := LinkStep.station_iff.mp step
    obtain rfl := step.next
    exact { was with }
  | ipv6DisabledDrop => obtain rfl := (LinkStep.ipv6DisabledDrop_iff.mp step).next; exact { was with }
  | arpResolutionFailed =>
    obtain rfl := (LinkStep.arpResolutionFailed_iff.mp step).next
    exact was.fewer ⟨fun _ => id, ⟨_, rfl, by simp⟩, rfl, rfl⟩
  | deferred => obtain ⟨-, _, -, _, -, rfl⟩ := step; exact { was with }
  | tick => obtain ⟨-, _, -, rfl⟩ := step; exact { was with }
  | na => obtain ⟨_, _, _, step⟩ := LinkStep.na_iff.mp step; obtain rfl := step.next; exact { was with }
  | dropUnresolvedNa =>
    obtain ⟨_, _, _, step⟩ := LinkStep.dropUnresolvedNa_iff.mp step; obtain rfl := step.next; exact { was with }
  | expireUnresolvedAnycastNa =>
    obtain ⟨_, _, _, step⟩ := LinkStep.expireUnresolvedAnycastNa_iff.mp step; obtain rfl := step.next; exact { was with }
  | retargetNa => obtain ⟨_, _, step⟩ := LinkStep.retargetNa_iff.mp step; obtain rfl := step.next; exact { was with }
  | ns => obtain ⟨_, step⟩ := LinkStep.ns_iff.mp step; obtain rfl := step.next; exact { was with }
  | nsUnsendable => obtain ⟨_, step⟩ := LinkStep.nsUnsendable_iff.mp step; obtain rfl := step.next; exact { was with }
  | nsEnds t a =>
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact was.fewer ((Fewer.of_eq (n₂ := q.nd.setEntry t a none false)).trans (failed_fewer ..))
    · exact { was with }
  | dadNs => obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp step; obtain rfl := step.next; exact { was with }
  | dadEnd =>
    obtain ⟨_, _, _, step⟩ := LinkStep.dadEnd_iff.mp step
    have ended := was.fewer (ends_fewer step.ends)
    obtain rfl := step.next
    exact { ended with }
  | rs => obtain ⟨_, step⟩ := LinkStep.rs_iff.mp step; obtain rfl := step.next; exact { was with }
  | resolve t a =>
    obtain ⟨_, step⟩ := LinkStep.resolve_iff.mp step
    obtain rfl := step.next
    exact { was.fewer ((Fewer.of_eq (n₂ := q.nd.setEntry t a _ false)).trans (act_fewer _ a _ none)) with }
  | send6 t f hop =>
    obtain ⟨_, step⟩ := LinkStep.send6_iff.mp step
    have next := step.next
    dsimp only at next
    split at next
    · subst next; change ParametersTold c still mtu _; split <;> exact { was with }
    · obtain ⟨en, _, -, -, -, -, rfl⟩ := next
      refine was.fewer (.trans ?_ (act_fewer _ hop _ none))
      split <;> exact .of_eq
  | collect => obtain ⟨_, _, step⟩ := LinkStep.collect_iff.mp step; obtain rfl := step.next; exact { was with }
  | evict _ claim =>
    obtain ⟨_, step⟩ := LinkStep.evict_iff.mp step
    have next := step.body
    cases claim with
    | peer | send => rcases next with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact { was with }
    | router =>
      rcases next with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact was.fewer (.trans .of_eq (failed_fewer (q.nd.setEntry _ _ none false) _ _ _))
      all_goals exact { was with }
  | collectDest => subst step; exact { was with }
  | age =>
    obtain ⟨_, step⟩ := LinkStep.age_iff.mp step
    obtain rfl := step.next
    exact was.fewer ⟨fun _ => id, pushed _ (by simp), rfl, rfl⟩
  | address4 rq =>
    cases rq with
    | install => subst step; change ParametersTold c still mtu _; split <;> exact was
    | withdraw => subst step; exact was
  | request =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact { was with }
    · refine was.fewer ⟨fun _ => id, ?_, rfl, rfl⟩
      dsimp only
      split
      · exact ⟨[], (List.append_nil _).symm, fun _ => List.not_mem_nil⟩
      · exact ⟨_, rfl, by simp⟩
  | confirm t =>
    obtain ⟨-, _, -, ⟨a, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact { was.fewer ((Fewer.of_eq (n₂ := q.nd.setObservedEntry t a _ _)).trans (act_fewer _ a _ none)) with }
    · exact { was with }
  | queryReport | queryParameters | sendRefused => obtain ⟨-, rfl⟩ := step; exact was
  | deviceRefusedSend => subst step; exact was
  | deviceRefusedOwn _ dropped =>
    change StepOwn c q dropped q' at step
    cases dropped with
    | dadNs => obtain ⟨_, _, step⟩ := LinkStepOwn.dadNs_iff.mp step; obtain rfl := step.next; exact { was with }
    | keep => subst step; exact was
    | _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ is => by cases is)] at step
      have kept := was.step bound (fun _ _ => by exact List.not_mem_nil) step
      exact kept
  | bareIpIn | bareIpOut => obtain ⟨-, rfl, -⟩ := step; exact was
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

end LinkLayerNdRecv
