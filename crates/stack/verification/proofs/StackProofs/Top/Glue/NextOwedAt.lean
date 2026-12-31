import IpLayer.Top.FrontWritten
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! # What holds of the messages owed and of the reports due holds of the next frame of IP -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

theorem IpNativeUnifiedAt.next_owed (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {P : StackBoundary.Frame → Prop} (owed : ∀ f ∈ st.q.owed.head?, P f)
    (due : ∀ call ∈ st.due, call.Reportable → ∀ addrs6, P (call.frameFrom st.addrs4 addrs6)) :
    NextOwed (ipMem im) s P := by
  obtain ⟨_, read4, fits4, held4⟩ := at_.inv.addr4
  obtain ⟨_, read6, fits6, -⟩ := at_.inv.addr6
  refine at_.inv.owed.next StackDriven.ipMem_laws read4 fits4 read6 fits6 owed fun call inside => ?_
  have reportable := at_.reports.reportable (at_.reports.reports ▸ inside)
  rw [held4, ← at_.addrs4Eq]
  exact ⟨reportable, due call (at_.reports.reports ▸ inside) reportable _⟩

end StackGlue.Poll
