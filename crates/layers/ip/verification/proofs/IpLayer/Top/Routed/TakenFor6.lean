import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.Reasons6

/-! # The IPv6 address a packet names that the host takes in -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- What the host takes in is an address the routes give it. -/
theorem takenFor6_takes {p : List UInt8} : ∀ d, (st.takenFor6 c₀ now p).v6 = some d → st.takes6 now d = true := by
  intro d named
  unfold IpEvolvedState.takenFor6 at named
  dsimp only at named
  split at named
  · rename_i takes
    cases named
    simp only [Bool.and_eq_true] at takes
    exact takes.1.2
  · cases named

/-- It is an address for one interface. -/
theorem takenFor6_unicast {p : List UInt8} (d : U128) (named : (st.takenFor6 c₀ now p).v6 = some d) :
    unicastSource6 d = true := by
  have takes := takenFor6_takes d named
  simp only [IpEvolvedState.takes6, Bool.and_eq_true] at takes
  exact takes.1.1.2

/-- The host takes it in by a route to an address of its own. -/
theorem RoutedAt.takenFor6_held (at_ : RoutedAt mem c₀ h s st) {p : List UInt8}
    (some_ : (st.takenFor6 c₀ now p).v6 ≠ none) : h.addresses6.held ≠ [] := by
  intro none_
  obtain ⟨d, named⟩ := Option.ne_none_iff_exists'.mp some_
  have takes := takenFor6_takes d named
  simp [IpEvolvedState.takes6, at_.inv.six.held, none_] at takes

end IpLayerTop
