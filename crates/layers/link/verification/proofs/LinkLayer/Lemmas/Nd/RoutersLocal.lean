import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own

/-! # A router that Link lists, or names to IP, has a link-local address

A router comes on the Default Router List by a Router Advertisement that the host takes, and the source of one is link-local
(RFC 4861 section 6.1.2). A default router is one of the list (`RoutersLocal.step`). -/

open Machines
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open _root_.Link.Calls (NdState Up Step StepOwn pushOwedUp)

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- The parameters name no router, or one with a link-local address. -/
def NamesLocal (p : StackBoundary.LinkParameters) : Prop :=
  ∀ r, p.router = some r → ∃ a : Ip6, a.toList = r ∧ isLinkLocal a = true

/-- The routers listed, and those in the parameters owed to IP, have link-local addresses. -/
structure RoutersLocal (n : NdState) : Prop where
  listed : ∀ a, (n.routers a).isSome = true → isLinkLocal a = true
  owed : ∀ p, .parameters p ∈ n.owedUp → NamesLocal p

variable {c : _root_.Link.Calls.Config} {n n₁ n₂ n₃ : NdState} {a : Ip6} {d : Option Ip6} {cap : Option Nat} {t : Nat}

/-- `n₂` lists no router that `n₁` does not, and owes IP no parameters that `n₁` does not. -/
structure Fewer (n₁ n₂ : NdState) : Prop where
  listed : ∀ a, (n₂.routers a).isSome = true → (n₁.routers a).isSome = true
  owed : ∀ p, .parameters p ∈ n₂.owedUp → .parameters p ∈ n₁.owedUp

theorem Fewer.of_eq (routers : n₂.routers = n₁.routers := by rfl) (owed : n₂.owedUp = n₁.owedUp := by rfl) : Fewer n₁ n₂ :=
  ⟨fun _ => routers ▸ id, fun _ => owed ▸ id⟩

theorem Fewer.trans (first : Fewer n₁ n₂) (next : Fewer n₂ n₃) : Fewer n₁ n₃ :=
  ⟨fun a is => first.listed a (next.listed a is), fun p is => first.owed p (next.owed p is)⟩

theorem RoutersLocal.fewer (was : RoutersLocal n₁) (fewer : Fewer n₁ n₂) : RoutersLocal n₂ :=
  ⟨fun a is => was.listed a (fewer.listed a is), fun p is => was.owed p (fewer.owed p is)⟩

private theorem pushed {owed extra : List Up} {p : StackBoundary.LinkParameters} (no : .parameters p ∉ extra)
    (is : .parameters p ∈ pushOwedUp cap owed extra) : .parameters p ∈ owed := by
  unfold pushOwedUp at is
  split at is
  · exact is
  · exact (List.mem_append.mp is).resolve_right no

/-- One more notice that a neighbour does not answer names no router. -/
private theorem failed_fewer (n : NdState) (a : Ip6) (silent m : Bool) :
    Fewer n { n with owedUp := n.owedUp ++ [Up.unreachable a.toList silent], missedDeadline := m } :=
  ⟨fun _ => id, fun _ is => (List.mem_append.mp is).resolve_right (by simp)⟩

private theorem act_fewer (n : NdState) (a : Ip6) (acts : List Action) (cap : Option Nat) : Fewer n (n.act a acts cap) where
  listed x is := by
    dsimp only [NdState.act] at is
    split at is
    · dsimp only at is
      split at is
      · cases is
      · exact is
    · exact is
  owed p := pushed (by split <;> simp)

private theorem observe_fewer (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry) (declined : Bool) :
    Fewer n (n.observe t a e declined) := by
  cases declined <;> exact .of_eq

private theorem ends_fewer {v : DadVerdict} (ends : n₁.Ends c a v n₂) : Fewer n₁ n₂ := by
  obtain ⟨_, _, -, rfl⟩ := ends
  exact ⟨fun _ => id, fun _ => pushed (by simp)⟩

private theorem dropped_fewer (n : NdState) (a : Ip6) (places : List (Option Ip6)) (dest : DestinationCache) (m : Bool) :
    Fewer n { n with
      routers := fun x => if x = a then none else n.routers x
      routerPlaces := places, dest := dest, missedDeadline := m } where
  listed x is := by
    dsimp only at is
    split at is
    · cases is
    · exact is
  owed _ := id

private theorem applyNud_fewer (n : NdState) (cap : Option Nat) (hold t : Nat) (a : Ip6) (ev : Event) :
    Fewer n (n.applyNud cap hold t a ev) := by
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

private theorem RoutersLocal.tell (was : RoutersLocal n) (listed : ∀ r, d = some r → (n.routers r).isSome = true) :
    RoutersLocal (n.tell cap d) where
  listed := by rw [NdState.tell_routers]; exact was.listed
  owed p is := by
    unfold NdState.tell at is
    split at is
    · exact was.owed p is
    rcases List.mem_append.mp is with is | is
    · exact was.owed p is
    · cases List.mem_singleton.mp is
      intro r named
      obtain ⟨router, is, rfl⟩ := Option.map_eq_some_iff.mp named
      exact ⟨router, rfl, was.listed router (listed router is)⟩

private theorem RoutersLocal.told (default : n.DefaultRouter d) (was : RoutersLocal n) {p : Prop} [Decidable p] :
    RoutersLocal (if p then n.tell cap d else n) := by
  split
  · exact was.tell fun _ => listed_of_default default
  · exact was

private theorem RoutersLocal.changed (was : RoutersLocal n₁) (change : n₁.RoutersChanged cap d n₂) : RoutersLocal n₂ := by
  obtain ⟨default, rfl⟩ := change
  split
  · exact was
  · exact was.tell fun _ => listed_of_default default

private theorem RoutersLocal.accepts {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'}
    {declined : Bool} (was : RoutersLocal n₁)
    (source : ∀ hop managed other lifetime reachable retrans, body = .ra hop managed other lifetime reachable retrans →
      isLinkLocal ip.src = true)
    (accepts : _root_.Link.Calls.Accepts c n₁ t ip icmp body os n₂ declined d) : RoutersLocal n₂ := by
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
    obtain ⟨_, _, -, -, -, ⟨-, -, -, default, rfl⟩ | ⟨-, default, rfl⟩⟩ := accepts
    · exact .told default ⟨was.listed, (was.fewer (observe_fewer ..)).owed⟩
    · refine .told default ⟨fun x is => ?_, (was.fewer (observe_fewer ..)).owed⟩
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

/-- **A step of Link keeps it**, for a host with the configured bound on the MTU. -/
theorem RoutersLocal.step {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} (bound : c.configuredMtuBound = true)
    (was : RoutersLocal q.nd) (step : Step c q e q') : RoutersLocal q'.nd := by
  cases e with
  | nd _ _ t ip icmp out =>
    obtain ⟨-, -, -, -, receives, m, -, outcome⟩ := step
    cases out with
    | discard =>
      dsimp only at outcome
      split at outcome
      · exact outcome.elim
      · obtain ⟨-, rfl⟩ := outcome; exact { was with }
    | accept body os =>
      obtain ⟨n', accepts, -, rfl⟩ := outcome
      refine { was.accepts (fun _ _ _ _ _ _ is => ?_) accepts with }
      subst is
      split at receives
      · rw [bound, Bool.true_or, ite_eq_left rfl] at receives
        exact receives_accept_ra receives
      · cases receives
    | routerRedirect => exact outcome.elim
  | nud t a ev router =>
    obtain ⟨-, -, -, m, -, selects, rfl⟩ := step
    have passed : RoutersLocal (q.nd.passedNud c t a ev) := by
      refine was.fewer ((applyNud_fewer q.nd c.resolutionOwedUp c.unreachableMs t a ev).trans ?_)
      unfold NdState.passedNud
      dsimp only
      split <;> exact .of_eq
    suffices RoutersLocal (q.nd.afterNud c t a ev router) from { this with }
    unfold NdState.afterNud
    dsimp only
    split
    next passes => exact passed.tell fun _ => listed_of_default (selects passes.1)
    · exact passed
  | collectRouter t a =>
    obtain ⟨-, -, m, -, _, changed, rfl⟩ := step
    exact (was.fewer (dropped_fewer ..)).changed changed
  | routerExpires t a =>
    obtain ⟨-, _, -, -, m, -, _, changed, rfl⟩ := step
    exact (was.fewer (dropped_fewer ..)).changed changed
  | up u selected =>
    obtain ⟨pre, post, owed, after⟩ := step
    have popped : RoutersLocal { q.nd with owedUp := pre ++ post } :=
      ⟨was.listed, fun p is => was.owed p (owed ▸ by simp at is ⊢; tauto)⟩
    dsimp only at after
    split at after
    · obtain ⟨default, rfl⟩ := after
      dsimp only
      split
      · exact popped
      · exact popped.tell fun _ => listed_of_default default
    · subst after; exact popped
  | station =>
    obtain ⟨_, _, step⟩ := LinkStep.station_iff.mp step
    obtain rfl := step.next
    exact { was with }
  | ipv6DisabledDrop => obtain rfl := (LinkStep.ipv6DisabledDrop_iff.mp step).next; exact { was with }
  | arpResolutionFailed =>
    obtain rfl := (LinkStep.arpResolutionFailed_iff.mp step).next
    exact was.fewer ⟨fun _ => id, fun _ is => (List.mem_append.mp is).resolve_right (by simp)⟩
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
    · subst next; split <;> exact { was with }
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
    exact was.fewer ⟨fun _ => id, fun _ => pushed (by simp)⟩
  | address4 rq =>
    cases rq with
    | install => subst step; split <;> exact was
    | withdraw => subst step; exact was
  | request =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact { was with }
    · refine was.fewer ⟨fun _ => id, fun p is => ?_⟩
      dsimp only at is
      split at is
      · exact is
      · exact (List.mem_append.mp is).resolve_right (by simp)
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
    | _ => rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ is => by cases is)] at step; exact was.step bound step
  | bareIpIn | bareIpOut => obtain ⟨-, rfl, -⟩ := step; exact was
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

end LinkLayerNdRecv
