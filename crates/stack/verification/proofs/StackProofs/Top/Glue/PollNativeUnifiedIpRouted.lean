import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! # The stack's IP and its rules, as IP's own theorems read them -/

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- The two states agree. -/
theorem IpNativeUnifiedAt.routedAt {was but}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) :
    RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s st := by
  refine atSt.inv.at_ atSt.v6_entries ?_ atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq
    atSt.routes4Eq atSt.routes6Eq atSt.noStale4 atSt.clean6 (by rw [atSt.cfgBase])
  rintro ⟨k, r⟩ member ⟨n, z, finished⟩
  have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k r n z member finished
  rw [atSt.inv.heldNone] at held
  cases held

end StackGlue.Poll
