import StackProofs.Top.Control.OwnHops
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead

/-! # The later fragments that a stack puts on the link

Whatever the public calls, and whatever addresses the host has by then, a later fragment of a message of IP's own goes on the link
right behind the fragment before it, to the same station (`PublicReached.rest_follows_on_link`). `WrongInside.rest_follows_on_link`
says it of any start at which nothing is owed and each router is a station of its own family; here the start is the stack's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerTop
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c₀ : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {e : IpNativeRoutedEv}
  {st st' : IpEvolvedState} {L : StackBoundary.Frame → StackBoundary.Frame → Prop} {last : Option StackBoundary.Frame}
  {front : List StackBoundary.Frame} {f : StackBoundary.Frame}

/-- An event puts at most one message owed on the link: the first. -/
private theorem link_takes_first (step : IpNativeRoutedStep c₀ st e st') :
    owedOnLink e = [] ∨ ∃ f rest, owedOnLink e = [f] ∧ st.q.owed = f :: rest := by
  cases e with
  | orderedExpire4 | routedRedirect4 | inHost => exact .inl rfl
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      cases ev <;> try exact .inl rfl
      obtain ⟨⟨_, _, ⟨_, ⟨_, _, queue, _⟩, _⟩, _⟩, _⟩ := step
      exact .inr ⟨_, _, rfl, queue⟩
    | routed ev =>
      cases ev <;> try exact .inl rfl
      obtain ⟨_, _, _, _, _, _, ⟨_, whole, -⟩, -⟩ := step
      have queue := takenStep_out_owed (takenStep_of_step whole)
      exact .inr ⟨_, _, rfl, queue⟩
    | taken ev =>
      cases ev <;> try exact .inl rfl
      obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, -⟩, -⟩ := step
      have queue := takenStep_out_owed taken
      exact .inr ⟨_, _, rfl, queue⟩
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; exact .inl rfl
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; exact .inl rfl
    | configuredOut => obtain ⟨_, queue, _⟩ := step; exact .inr ⟨_, _, rfl, queue⟩
    | _ => exact .inl rfl

private theorem follows_snoc (follows : Follows L last front)
    (one : laterFragment f = true → ∃ g, front.getLast?.or last = some g ∧ L g f) : Follows L last (front ++ [f]) := by
  induction front generalizing last with
  | nil => exact ⟨one, trivial⟩
  | cons g front ih =>
    refine ⟨follows.1, ih follows.2 ?_⟩
    rw [List.getLast?_cons, Option.some_or] at one
    cases is : front.getLast? <;> simpa [is] using one

/-- The messages of IP's own that a record puts on the link. -/
private theorem log_follows (run : AccountedLog c₀ start log st) (begins : ∀ {st}, start st → OwnHops st)
    (none_ : ∀ {st}, start st → st.q.owed = []) :
    Follows (fun g f => NextPart g f ∧ g.nextHop = f.nextHop) none (log.flatMap owedOnLink) := by
  induction run with
  | nil => trivial
  | next run step _ before =>
    rw [List.flatMap_append, List.flatMap_singleton]
    obtain is | ⟨f, _, is, queue⟩ := link_takes_first step
    · rwa [is, List.append_nil]
    have rest := run.rest_follows begins none_
    rw [queue] at rest
    rw [is]
    refine follows_snoc before fun later => ?_
    obtain ⟨g, last, next⟩ := rest.chain.1 later
    have hop := rest.hop f (by rw [List.takeWhile_cons, ite_eq_left later]; exact .head _)
    exact ⟨g, by rw [last]; rfl, next, Option.some.inj (by rw [last] at hop; exact hop)⟩

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- **On the link of a stack that public calls made and led here, each later fragment of a message of IP's own stands right behind
the fragment before it**: that one is of the same datagram, has more behind it, and went to the same next hop. Neither family is
left out, nor an address that the host holds itself by now. -/
theorem _root_.StackGlue.Poll.PublicReached.rest_follows_on_link (reached : PublicReached p state m) :
    Follows (fun g f => NextPart g f ∧ g.nextHop = f.nextHop) none (m.ipLog.flatMap owedOnLink) := by
  have ⟨_, _, _, _, _, _, at_⟩ := reached.ipRel.1
  exact log_follows (at_.control.reasons reached.covered) (.start · nofun)
    fun start => by obtain ⟨-, -, -, -, -, -, ⟨-, owed, -⟩, -⟩ := start; exact owed

#print axioms PublicReached.rest_follows_on_link

end StackAccept
