import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.CommitsAsked
import StackProofs.Top.Accept.LinkAsked

/-! # OPEN: the fields of `SettingsAsked` that no theorem gives for one call

NOT PROVED. Each lemma is one field of `SettingsAsked` (the field `settings` of `CallShows`) for one call
of a program, from what stands before it. The eleven other fields are proved (`refusedRight`, `AddrsHeld.shown`, `onlyAsked`, `joined`,
`routesRefused`, `CallRan.noAddresses`) and are not here. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem commits (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ change, .evolved (.commit change) ∈ (recordsSeen seen items).ipLog → CommitAsked step.addressing change :=
  commits_asked c.stood.with_.reached c.saw c.ran.shown

theorem learns (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ a m, step.call = .learn4 a m →
      let address := FictionetSpec.Ip.natBytes 4 a.val
      .neighbour address (m.val.map _root_.Link.ofWire) ∈ (recordsSeen seen items).linkLog ∨ NotLearned s r address := sorry

theorem link4 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ asked, .address4 asked ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧
      ∀ a, asked = .install a → a ∈ shown4 step.addressing :=
  StackAcceptJoin.link4_asked c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown

theorem link6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ t asked own reports, .address6 t asked own reports ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧
      (match asked with
        | .install a anycast preferred valid => anycast = false ∧ preferred = none ∧ valid = none ∧ a ∈ shown6 step.addressing ∧
            LinkNow s r fun q => ∀ own ∈ q.state.nd.own, own.address.toList ≠ a
        | .withdraw a => a ∉ shown6 step.addressing) := sorry

theorem broadcasts (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ all, .broadcasts all ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧ ∀ a, a ∈ all ↔ a ∈ broadcasts4 step.addressing :=
  StackAcceptJoin.broadcasts_asked c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown

end StackAccept.FinalOpen
