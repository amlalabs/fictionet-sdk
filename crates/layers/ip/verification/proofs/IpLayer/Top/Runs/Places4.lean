import IpLayer.Lemmas.Queue.EachOwed
import IpLayer.Lemmas.SpecFields.StepAnyIds4
import IpLayer.Top.Runs.FirstFragment
import IpLayer.Top.Runs.Owed

/-! # Every message the routed host owes has the place of its own draw

The record of the IPv4 Identifications drawn (`IpEvolvedState.routedDraws4`) stands beside the state. After every run
its waiting places match the messages owed, one for one: an IPv4 message has the place it drew at, and an IPv6 one has
none (`routedPlaces4_runs`). So a message that leaves is counted at its own draw. -/

open Aeneas.Std fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {a : Draws4} {q q' : State}

/-- Unless the event sets the host, the record reads of the states only what is owed and what was sent. -/
theorem draws4_next_plain {H H' : Hosts} {ch : Choices} {q₁ q₁' : State} {e : Ev} (ordinary : ¬ e.Reconfig)
    (owed : q₁.owed = q.owed) (sent : q₁.sent4 = q.sent4) (owed' : q₁'.owed = q'.owed) (sent' : q₁'.sent4 = q'.sent4) :
    a.next H ch q₁ e q₁' = a.next H' ch q e q' := by
  cases e with
  | linkMtu | linkAddress | setGateway4 => exact absurd trivial ordinary
  | _ => simp only [Draws4.next, owed, sent, owed', sent']

/-- The places read of a step that does not set the host only what is owed and what was sent. -/
theorem places4_same {H H' : Hosts} {ch : Choices} {q₁ q₁' : State} {e : Ev}
    (kept : Places4 ch q' (a.next H' ch q e q')) (ordinary : ¬ e.Reconfig) (owed : q₁.owed = q.owed)
    (sent : q₁.sent4 = q.sent4) (owed' : q₁'.owed = q'.owed) (sent' : q₁'.sent4 = q'.sent4) :
    Places4 ch q₁' (a.next H ch q₁ e q₁') := by
  rw [draws4_next_plain (H' := H') ordinary owed sent owed' sent', Places4, owed']
  exact kept

/-- A step that does not set the host keeps the places, whatever its configuration. -/
theorem places4_plain {H : Hosts} {cfg : HostConfig} {ch : Choices} {e : Ev} (ordinary : ¬ e.Reconfig)
    (step : StepAnyIds4 cfg ch q e q') (inv : Places4 ch q a) : Places4 ch q' (a.next H ch q e q') := by
  let fixed (st : State) : State := { st with six := q.six.onlyHeld }
  have kept : Places4 ch (fixed q') (a.next (.fixed cfg) ch (fixed q) e (fixed q')) :=
    places4_step (keeps := fun _ _ => True) (q := fixed q) inv ⟨step.hostFixed ordinary, rfl, fun _ => trivial⟩
  exact places4_same kept ordinary rfl rfl rfl rfl

/-- A check that keeps the octets of the messages it passes keeps their places. -/
theorem places4_filterMap {ch : Choices} {drawn : List Ipv4Datagram} {owed : List StackBoundary.Frame}
    {waiting : List (Option Nat)} {check : StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ f g, check f = some g → g.bytes = f.bytes) (inv : List.Forall₂ (Placed4 ch drawn) owed waiting) :
    List.Forall₂ (Placed4 ch drawn) (owed.filterMap check)
      (keptWaiting (fun f => (check f).isSome) owed waiting) := by
  induction inv with
  | nil => exact .nil
  | @cons f _ _ _ placed _ ih =>
    cases passes : check f with
    | none => rwa [List.filterMap_cons_none passes, keptWaiting_cons_neg (by simp [passes])]
    | some g =>
      rw [List.filterMap_cons_some passes, keptWaiting_cons_pos (by simp [passes])]
      exact .cons (placed4_bytes (same f g passes) placed) ih

theorem places4_recheckAll {ch : Choices} {drawn : List Ipv4Datagram} {owed : List StackBoundary.Frame}
    {waiting : List (Option Nat)} {check : Bool → StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ begun f g, check begun f = some g → g.bytes = f.bytes) (inv : List.Forall₂ (Placed4 ch drawn) owed waiting) :
    List.Forall₂ (Placed4 ch drawn) (recheckAll check owed)
      (eachWaiting (fun begun f => (check begun f).isSome) owed waiting) := by
  rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)] at inv
  exact List.rel_append (places4_filterMap (same true) (List.forall₂_take_append _ _ _ inv.flip).flip)
    (places4_filterMap (same false) (List.forall₂_drop_append _ _ _ inv.flip).flip)

/-- An error the host sends from an address of its own takes its place behind the messages owed. -/
theorem takenStep_error_owed {wide cfg : HostConfig} {ch : Choices} {e : Ev} (error : hasTakenRule e = true)
    (step : TakenStep wide cfg ch q e q') : q'.owed = q.owed ++ e.owes := by
  cases e with
  | reject6 _ _ _ _ owe | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := step
    cases owe <;> simp [State.owe, Ev.owes]
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    cases owe <;> simp [State.owe, Ev.owes]
  | refused => rw [Loses.frame step]; simp [Ev.owes]
  | _ => cases error

/-- The record owes what such an error is. -/
theorem draws4_next_error {H : Hosts} {ch : Choices} {e : Ev} (error : hasTakenRule e = true) :
    a.next H ch q e q' = a.owe ch e.owes := by
  cases e with
  | reject6 | handBack6 | completeReasmReject6 | refused => rfl
  | _ => cases error

/-- A step with an address the host only takes in keeps the places. -/
private theorem places4_taken {H : Hosts} {wide cfg : HostConfig} {ch : Choices} {e : Ev} {q₁ : State} (ordinary : ¬ e.Reconfig)
    (step : TakenStep wide cfg ch { q with sent4 := [] } e q₁) (inv : Places4 ch q a) :
    Places4 ch { q₁ with sent4 := q.sent4 ++ q₁.sent4 } (a.next H ch q e { q₁ with sent4 := q.sent4 ++ q₁.sent4 }) := by
  cases error : hasTakenRule e with
  | false => exact places4_plain ordinary (.of_empty (takenStep_plain error step)) inv
  | true =>
    rw [draws4_next_error error]
    have owed := takenStep_error_owed error step
    exact places4_owe owed inv

/-- An event inside the host, but for a message that leaves, draws as one of the plain host. -/
theorem routedDraws4_inHost {now : Nat} {ev : Ev} {taken : TakenAddress} (other : ∀ t f, ev ≠ .out t f) :
    st.routedDraws4 c₀ (.inHost now ev taken) st' a = a.next (st.hosts c₀) ipChoices st.q ev st'.q := by
  cases ev <;> first | rfl | exact absurd rfl (other _ _)

/-- **Every step of the routed host keeps the places.** -/
theorem routedPlaces4_step {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st ev st')
    (inv : Places4 ipChoices st.q a) : Places4 ipChoices st'.q (st.routedDraws4 c₀ ev st' a) := by
  have moved {owed : List StackBoundary.Frame} {P : StackBoundary.Frame → StackBoundary.Frame → Prop}
      (same : ∃ others, owed = st.q.owed.takeWhile laterFragment ++ others ∧
        List.Forall₂ (fun f g => g.bytes = f.bytes ∧ g.tos = f.tos ∧ P f g) (st.q.owed.dropWhile laterFragment) others) :
      List.Forall₂ (Placed4 ipChoices a.drawn) owed a.waiting :=
    let ⟨_, is, each⟩ := same
    places4_bytes inv (moved_all ⟨_, is, each.imp fun _ _ kept => kept.1⟩ fun _ => rfl)
  have both {view : IpAdmissionView} {clock : U64} := places4_recheckAll (check := view.recheckBoth clock)
    (fun _ _ _ kept => congrArg Prod.fst (recheckBoth_owedWire kept)) inv
  cases ev with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact places4_owe rfl inv
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, same, _, rfl⟩ := step; exact moved same
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _, rfl⟩ := step
      exact moved same
  | inHost now ev =>
    obtain ⟨start, q, move, is⟩ := step.inside
    by_cases out : ∃ t f, ev = .out t f
    · obtain ⟨t, f, rfl⟩ := out
      have left : st'.q.owed = q.owed ++ start.behind := by rw [is]
      obtain ⟨before, w, _, after, -, first, kept⟩ := move.place inv left
      change List.Forall₂ (Placed4 ipChoices ((st.insideFirst c₀ now _ a).out _).drawn) _
          ((st.insideFirst c₀ now _ a).out _).waiting
      rw [first, draws4_out_waiting, left]
      exact kept.imp fun _ _ => placed4_mono (draws4_out_prefix _ { a with waiting := w :: (before ++ after) }).1
    · subst is
      obtain ⟨same, none_⟩ := move.stays fun t f is => out ⟨t, f, is⟩
      rw [routedDraws4_inHost fun t f is => out ⟨t, f, is⟩]
      exact places4_same (places4_taken (q := start.state st.q) (H := st.hosts c₀) move.ordinary move.step
        (by change List.Forall₂ _ start.owed _; rw [same]; exact inv)) move.ordinary same.symm rfl
        (by rw [none_, List.append_nil]) rfl
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, host, rfl⟩, -⟩ := step
      exact places4_step (keeps := fun _ _ => True) inv ⟨host, rfl, fun _ => trivial⟩
    | routed ev =>
      obtain ⟨_, ordinary, _, _, _, _, one, rfl⟩ := step
      exact places4_plain ordinary (anyIds4_iff.1 one) inv
    | taken ev =>
      obtain ⟨_, ordinary, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact places4_taken ordinary one inv
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      have kept := places4_plain (H := st.hosts c₀) id (anyIds4_iff.1 one) inv
      exact kept
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      have kept := places4_plain (H := st.hosts c₀) id (.of_step one) inv
      exact kept
    | commit => obtain ⟨_, rfl⟩ := step; exact both
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact both
      | group => obtain ⟨_, rfl⟩ := step; exact inv
      | timeout => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step; split <;> exact inv
    | configuredOut =>
      obtain ⟨_, queue, _, _, _, _, rfl⟩ := step
      exact places4_tail queue (draws4_out_prefix _ _).1 (draws4_out_waiting _ _) inv
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact places4_drop (a := a) ⟨_, queue, rfl⟩ inv
    | groupOut =>
      obtain ⟨_, _, _, rfl⟩ := step
      exact places4_grow rfl (draws4_send_prefix _ _).1 (draws4_send_waiting _ _) inv
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact inv
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact places4_owe rfl inv
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, report⟩ := step
      rcases report with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact places4_recheckAll (fun _ _ _ kept => congrArg Prod.fst (recheck_six_owedWire kept)) inv

/-- **After every run of the routed host** the waiting places match the messages owed, each IPv4 one with the place of
its own draw, whatever rule the draws keep. -/
theorem routedPlaces4_runs {keeps : IdRule4} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {p : IpEvolvedState × Draws4}
    (runs : Rfc.Runs (RoutedDraws4Start c₀ e4₀ g4 g6 six₀) (RoutedDraws4 keeps c₀) log p) :
    Places4 ipChoices p.1.q p.2 := by
  induction runs with
  | nil start =>
    unfold Places4
    rw [start.1.2.2.2.2.2.2.1.2.1, start.2]
    exact .nil
  | snoc _ step ih => exact step.2.1 ▸ routedPlaces4_step step.1 ih

end IpLayerTop
