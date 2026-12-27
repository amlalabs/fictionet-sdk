import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Owes

/-! A step of the end of a call that shows nothing keeps the log one that can end in time. -/

open Aeneas Aeneas.Std Result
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

variable {R MB : Usize}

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

/-- If appending one own, in-clock event `evD` to `es` is `OnTime` for
`ipNativeEvolvedRfc`, then `es` itself is `OnTime`. -/
theorem ipNativeEvolved_onTime_of_own_drop
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l0 es : List IpEvolvedEv} {evD : IpEvolvedEv} {t : Nat}
    (hOwn : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Own evD)
    (hAtD : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t [evD])
    (hOn : Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l0 (es ++ [evD]) t t) :
    Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l0 es t t := by
  intro hrec
  obtain ⟨ext, hown, hfrom, hfin⟩ := hOn hrec
  refine ⟨evD :: ext, ?_, ?_, ?_⟩
  · intro e he; rcases List.mem_cons.mp he with rfl | he'; exact hOwn; exact hown e he'
  · intro e he te hte
    rcases List.mem_cons.mp he with rfl | he'
    · rw [hAtD e (List.mem_singleton.mpr rfl) te hte]
    · exact hfrom e he' te hte
  · simpa [List.append_assoc] using hfin

end NativeArrivalLowMtuV6Top

#print axioms ipNativeEvolved_onTime_of_own_drop

end StackGlue.Poll
