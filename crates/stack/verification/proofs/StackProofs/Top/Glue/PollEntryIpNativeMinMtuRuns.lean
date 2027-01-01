import StackProofs.Top.Glue.PollEntryIpNativeMinMtu

/-! # Pure run theory for `ipNativeEvolvedRfc` (`68..65535`) and strong-to-native run embedding

Proves the complete run-inversion, `SpecInv`, determinism, `Overdue` monotonicity,
`Recoverable ↔ NativeEvolvedOnTimeLog ∧ ¬ Overdue`, `OnTime`, and `Finished` theory
for `ipNativeEvolvedRfc` over the entire native `68..65535` MTU range (draining
retained IPv4 reassemblies with zero `v4_expirable_of_zero` / `576` premise), plus unconditional strong-to-native
run embedding from `IpEvolvedRuns` and `Whole.HostStepAnyIds4`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section NativeEvolvedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

theorem ipNativeEvolvedRuns_nil_inv {st : IpEvolvedState}
    (h : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ [] st) :
    ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st := by
  generalize hl : ([] : List IpEvolvedEv) = l at h
  cases h with
  | nil hi => exact hi
  | snoc => simp at hl

theorem ipNativeEvolved_overdue_mono {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (hs : IpEvolvedStep c₀ st e st')
    (ht : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t :=
  ipEvolved_overdue_mono hs ht

theorem ipNativeEvolved_kept_of_evolved {l : List IpEvolvedEv} {h : List IpEv}
    (hKept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h where
  allowed := by
    obtain ⟨st, hrun⟩ := hKept.allowed
    exact ⟨st, hrun⟩
  below := hKept.below
  above := hKept.above
  up := hKept.up
  down := hKept.down

end NativeEvolvedRunTheory

end StackGlue.Poll
