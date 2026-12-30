import IpLayer.Top.Inside.SelfRest
import StackProofs.Acceptance.Inside

/-! # Only the start of a datagram is judged for an address of the host itself -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip StackAccept
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- A frame owed goes to an address of the host itself, as `frameDestinations` says, only when it is no later fragment. -/
theorem RoutedAt.owed_self_fresh (at_ : RoutedAt mem c₀ h s st) {f : StackBoundary.Frame} (owed : f ∈ st.q.owed)
    {address : List UInt8} (named : address ∈ frameDestinations f) {t : Nat} (self : st.ToSelf c₀ t address) :
    laterFragment f = false ∧ address = (frameKey f).destination := by
  have is : address = (frameKey f).destination := by
    unfold frameDestinations at named
    simp only [List.mem_ite_nil_left, List.mem_singleton] at named
    exact named.2
  subst is
  refine ⟨Bool.eq_false_iff.mpr fun later => ?_, rfl⟩
  rw [frameDestinations, ite_eq_left ⟨later, at_.owed_not_loopback owed self⟩] at named
  cases named

end IpLayerTop
