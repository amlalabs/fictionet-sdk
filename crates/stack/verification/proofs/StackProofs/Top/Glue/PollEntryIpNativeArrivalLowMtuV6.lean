import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import IpLayer.Top.LaterClock

/-! A step of the end of a call that shows nothing keeps the log one that can end in time. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Top

variable {im : IpMemory}

private theorem latest_le_of_at {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {t : Nat} :
    ∀ {xs : List IpEvolvedEv}, (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t xs →
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest xs ≤ t
  | [], _ => Nat.zero_le _
  | e :: rest, hat => by
    have hih := latest_le_of_at (fun x hx => hat x (List.mem_cons_of_mem _ hx))
    change max (((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
      ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest rest) ≤ t
    cases ht : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e with
    | none => simpa using hih
    | some tv =>
      have := hat e List.mem_cons_self tv ht
      simp [this, hih]

end NativeArrivalLowMtuV6Top

end StackGlue.Poll
