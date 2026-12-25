import StackProofs.Top.Accept.FinalStands

/-! # OPEN: the fields of `SettingsAsked` that no theorem gives for one call

NOT PROVED. Each lemma is one field of `SettingsAsked` (the field `settings` of `CallShows`) for one call
of a program, from what stands before it. The other fields are proved (`refusedRight`, `AddrsHeld.shown`, `onlyAsked`, `joined`,
`routesRefused`, `CallRan.noAddresses`, `commits_asked`, `link4_asked`, `link6_asked`, `broadcasts_asked`) and are not here. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem learns (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ a m, step.call = .learn4 a m →
      let address := FictionetSpec.Ip.natBytes 4 a.val
      .neighbour address (m.val.map _root_.Link.ofWire) ∈ (recordsSeen seen items).linkLog ∨ NotLearned s r address := sorry

end StackAccept.FinalOpen
