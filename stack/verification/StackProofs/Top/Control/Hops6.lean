import IpLayer.Top.Runs.Hops6
import StackProofs.Top.Control.PublicRecord

/-! # A message IP owes to an IPv4 station is an IPv4 datagram

In a record in which every event is accounted for, each IPv6 message goes by its own route when it is made, so
`Hops6` holds all along it. -/

open Aeneas.Std
open FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}

theorem AccountedLog.hops6 (run : AccountedLog c₀ start log st) (begins : ∀ {st}, start st → Hops6 st) : Hops6 st := by
  induction run with
  | nil made => exact begins made
  | @next _ _ _ e _ step accounted before =>
    refine before.step step fun ev address rule adds f member long version => ?_
    cases is_ : wholeEvent e with
    | some ev' =>
      cases rule.symm.trans (rule_of_wholeEvent is_)
      obtain ⟨_, -, first⟩ := accounted.2.1 (by simp [is_]) _ adds f member
      rw [StackAccept.version, ite_eq_left version] at first
      exact orderedFirstHop_six first (before.gateways (c₀ := c₀)) before.routes long
    | none =>
      cases e with
      | evolved e => cases e <;> first | (cases is_; done) | (cases rule; done)
      | _ => cases rule

end StackGlue.Poll
