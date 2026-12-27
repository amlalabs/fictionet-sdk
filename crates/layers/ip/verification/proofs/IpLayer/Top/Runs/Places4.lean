import IpLayer.Lemmas.SpecFields.StepAnyIds4
import IpLayer.Top.Form.Draws4
import IpLayer.Top.Runs.Owed
import RfcFormIpHostDraws4Places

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
    (owed : q₁.owed = q.owed) (sent : q₁.sent4 = q.sent4) (sent' : q₁'.sent4 = q'.sent4) :
    a.next H ch q₁ e q₁' = a.next H' ch q e q' := by
  cases e with
  | linkMtu | linkAddress | setGateway4 => exact absurd trivial ordinary
  | _ => simp only [Draws4.next, owed, sent, sent']

/-- The places read of a step that does not set the host only what is owed and what was sent. -/
theorem places4_same {H H' : Hosts} {ch : Choices} {q₁ q₁' : State} {e : Ev}
    (kept : Places4 ch q' (a.next H' ch q e q')) (ordinary : ¬ e.Reconfig) (owed : q₁.owed = q.owed)
    (sent : q₁.sent4 = q.sent4) (owed' : q₁'.owed = q'.owed) (sent' : q₁'.sent4 = q'.sent4) :
    Places4 ch q₁' (a.next H ch q₁ e q₁') := by
  rw [draws4_next_plain (H' := H') ordinary owed sent sent', Places4, owed']
  exact kept

/-- A step that does not set the host keeps the places, whatever its configuration. -/
theorem places4_plain {H : Hosts} {cfg : HostConfig} {ch : Choices} {e : Ev} (ordinary : ¬ e.Reconfig)
    (step : StepAnyIds4 cfg ch q e q') (inv : Places4 ch q a) : Places4 ch q' (a.next H ch q e q') := by
  let fixed (q : State) : State := { q with six := (Hosts.fixed cfg).six₀ }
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

/-- An error the host sends from an address of its own takes its place behind the messages owed. -/
theorem takenStep_error_owed {wide cfg : HostConfig} {ch : Choices} {e : Ev} (error : sendsError6 e = true)
    (step : TakenStep wide cfg ch q e q') : q'.owed = q.owed ++ e.owes := by
  cases e with
  | reject6 _ _ _ _ owe | handBack6 _ _ _ _ owe =>
    obtain ⟨_, rfl⟩ := step
    cases owe <;> simp [State.owe, Ev.owes]
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    cases owe <;> simp [State.owe, Ev.owes]
  | _ => cases error

/-- The record owes what such an error is. -/
theorem draws4_next_error {H : Hosts} {ch : Choices} {e : Ev} (error : sendsError6 e = true) :
    a.next H ch q e q' = a.owe ch e.owes := by
  cases e with
  | reject6 | handBack6 | completeReasmReject6 => rfl
  | _ => cases error

/-- **Every step of the routed host keeps the places.** -/
theorem routedPlaces4_step {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st ev st')
    (inv : Places4 ipChoices st.q a) : Places4 ipChoices st'.q (st.routedDraws4 c₀ ev st' a) := by
  have moved {owed : List StackBoundary.Frame} {P : StackBoundary.Frame → StackBoundary.Frame → Prop}
      (same : List.Forall₂ (fun f g => g.bytes = f.bytes ∧ g.tos = f.tos ∧ P f g) st.q.owed owed) :
      List.Forall₂ (Placed4 ipChoices a.drawn) owed a.waiting :=
    places4_bytes inv (same.imp fun _ _ kept => kept.1)
  have both {view : IpAdmissionView} {clock : U64} := places4_filterMap (check := view.recheckBoth clock)
    (fun _ _ kept => congrArg Prod.fst (recheckBoth_owedWire kept)) inv
  cases ev with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact places4_owe rfl inv
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, same, _, rfl⟩ := step; exact moved same
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _, rfl⟩ := step
      exact moved same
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
      cases error : sendsError6 ev with
      | false => exact places4_plain ordinary (.of_empty (takenStep_plain error one)) inv
      | true =>
        change Places4 _ _ (a.next _ _ _ _ _)
        rw [draws4_next_error error]
        have owed := takenStep_error_owed error one
        exact places4_owe owed inv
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
      | group change => obtain ⟨_, _, _, rfl⟩ := step; exact places4_owe (change.state_owed st) inv
      | timeout => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step; split <;> exact inv
    | configuredOut =>
      obtain ⟨_, queue, _, _, _, rfl⟩ := step
      exact places4_tail queue (draws4_out_prefix _ _).1 (draws4_out_waiting _ _) inv
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact places4_tail (a := a) queue (List.prefix_refl _) rfl inv
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact places4_owe rfl inv
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, report⟩ := step
      rcases report with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact places4_filterMap (fun _ _ kept => congrArg Prod.fst (recheck_six_owedWire kept)) inv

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
