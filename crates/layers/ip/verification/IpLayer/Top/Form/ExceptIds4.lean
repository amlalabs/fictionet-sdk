import IpLayer.Top.Form.Rfc
import RfcFormIpHostDraws4

/-! The routed form with its IPv4 Identification rule named: `ipRoutedExceptIds4 breaks keeps`.

A theorem about the stack that names the form this way shows its reader the rule of RFC 6864 4.3 that the host breaks and
what it keeps of it (`rfc/ip/DEVIATIONS.md`, "IPv4 Identification repeats once a counter wraps"). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- The rules of the routed host with the IPv4 Identification rule `breaks` replaced by `keeps`, both written out where the
form is named. `breaks` must be the rule `rfc/ip` states (`Whole.LeftOutIds4`): for any other the form allows no log. With
`breaks := Ipv4IdentificationUniqueEach` (RFC 6864 4.3, RFC 791 3.2) and `keeps := Ipv4IdentificationCounted counter`, two
non-atomic IPv4 datagrams with one identity may leave while the first may be alive once the counter that draws their
Identifications went once around. Every other rule is the one `rfc/ip` states. -/
def ipRoutedExceptIds4 (breaks : List (Nat × Nat × Ipv4Datagram) → Prop) (keeps : IdRule4) (c₀ : Config)
    (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    Machines.Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let runs := Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True)
    (RoutedOver (TableByReport (IpEvolvedMoveIds4 (KeptIds4 keeps) c₀)) c₀)
  let ofRfc := ∀ H, Whole.LeftOutIds4 breaks H ipChoices
  { ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀ with
    Allowed := fun log => ofRfc ∧ ∃ st, runs log st
    Finished := fun log => ofRfc ∧ (∃ st, runs log st ∧ st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none) ∧
      ∀ pre e post st t, log = pre ++ e :: post → runs pre st → ipNativeRoutedTime c₀ e = some t → ¬ st.q.Overdue t
    controlOnly := fun log b => ∀ st, runs log st →
      st.ControlOnlyAt c₀ ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log) b }

/-- The form IP is proved against, `ipNativeRoutedRfc`, is this one: it breaks RFC 6864 4.3 and keeps `countedIds4`. -/
theorem ipRoutedExceptIds4_counted (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    ipRoutedExceptIds4 Ipv4IdentificationUniqueEach (countedIds4 c₀) c₀ e4₀ g4 g6 six₀ =
      ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀ := by
  have ofRfc : ∀ H, Whole.LeftOutIds4 Ipv4IdentificationUniqueEach H ipChoices := fun H =>
    Whole.leftOutIds4_uniqueEach H ipChoices
  have latest : ∀ log, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log =
      (Machines.Rfc.ofSteps (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) (IpNativeRoutedStep c₀)
        (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none) (ipNativeRoutedBelow c₀) (ipNativeRoutedAbove c₀)
        (ipNativeRoutedUp c₀) (ipNativeRoutedDown c₀) (ipNativeRoutedTime c₀)).latest log :=
    fun log => by
      induction log with
      | nil => rfl
      | cons e l ih => simp only [Machines.Rfc.latest, ih]; rfl
  have steps : RoutedOver (TableByReport (IpEvolvedMoveIds4 (KeptIds4 (countedIds4 c₀)) c₀)) c₀ = IpNativeRoutedStep c₀ := rfl
  unfold ipRoutedExceptIds4
  simp only [ofRfc, implies_true, true_and, steps]
  simp only [latest]
  rfl

#print axioms ipRoutedExceptIds4_counted

end IpLayerTop
