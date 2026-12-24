import StackProofs.Top.Accept.FinalStands

/-! # OPEN: the fields of `SettingsAsked` that no theorem gives for one call

NOT PROVED. Each lemma is one field of `SettingsAsked` (the field `settings` of `CallShows`) for one call
of a program, from what stands before it. `noTimeout` and `noStation` are proved (`refusedRight`) and
are not here. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem groups (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ change answer, (change, answer) ∈ groupsIn (recordsSeen seen items).ipLog → step.call = .group change answer := sorry

theorem joined (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ change answer, step.call = .group change answer →
      (groupsIn (recordsSeen seen items).ipLog = [(change, answer)] ∨ (answer = false ∧ groupsIn (recordsSeen seen items).ipLog = [])) ∧
        (answer = false ↔ GroupRefused s g.groups change) := sorry

theorem commits (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ change, .evolved (.commit change) ∈ (recordsSeen seen items).ipLog → CommitAsked step.addressing change := sorry

theorem anyIp (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ on reading, .evolved (.setting (.anyIp on reading)) ∈ (recordsSeen seen items).ipLog → step.call = .anyIp on := sorry

theorem timeout (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ ms answer, .evolved (.setting (.timeout ms answer)) ∈ (recordsSeen seen items).ipLog →
      ∃ asked, step.call = .reassemblyTimeout asked answer ∧ ms.val = asked.micros.val / 1000 := sorry

theorem addresses (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ v6, heldBy step.addressing v6 = (match step.call with
      | .addresses asked true => askedOf asked v6
      | _ => g.addrs v6) := sorry

theorem noAddresses (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ asked, step.call = .addresses asked false →
      4 < (askedOf asked true).length ∨ 4 < (askedOf asked false).length ∨
        (s.mtu.val < 1280 ∧ askedOf asked true ≠ []) ∨ ∃ c ∈ asked, NotForHosts asked c := sorry

theorem noRoutes (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ asked, step.call = .routes asked false → 8 < asked.length ∨
      ∃ route ∈ asked, isV6 route.via_router = false ∧ valueOf route.via_router / 2 ^ 28 = 14 := sorry

theorem station (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ new, .station new ∈ (recordsSeen seen items).linkLog → ∃ asked, step.call = .hardware (some asked) true ∧
      new.hw = asked.val.map _root_.Link.ofWire ∧ new.mac = _root_.Link.Calls.linkMacOrDefault asked := sorry

theorem learned (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ address mac, .neighbour address mac ∈ (recordsSeen seen items).linkLog → ∃ a m, step.call = .learn4 a m ∧
      address = FictionetSpec.Ip.natBytes 4 a.val ∧ mac = m.val.map _root_.Link.ofWire := sorry

theorem learns (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ a m, step.call = .learn4 a m →
      let address := FictionetSpec.Ip.natBytes 4 a.val
      .neighbour address (m.val.map _root_.Link.ofWire) ∈ (recordsSeen seen items).linkLog ∨ NotLearned s r address := sorry

theorem link4 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ asked, .address4 asked ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧
      ∀ a, asked = .install a → a ∈ shown4 step.addressing := sorry

theorem link6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ t asked own reports, .address6 t asked own reports ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧
      (match asked with
        | .install a anycast preferred valid => anycast = false ∧ preferred = none ∧ valid = none ∧ a ∈ shown6 step.addressing ∧
            LinkNow s r fun q => ∀ own ∈ q.state.nd.own, own.address.toList ≠ a
        | .withdraw a => a ∉ shown6 step.addressing) := sorry

theorem broadcasts (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ all, .broadcasts all ∈ (recordsSeen seen items).linkLog → Resets g step.call ∧ ∀ a, a ∈ all ↔ a ∈ broadcasts4 step.addressing := sorry

end StackAccept.FinalOpen
