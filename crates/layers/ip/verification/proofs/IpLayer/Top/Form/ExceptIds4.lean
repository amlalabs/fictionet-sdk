import IpLayer.Top.Form.Draws4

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
form is named; `keeps` is asked of the Identifications the host drew (`RoutedDraws4`). `breaks` must be the rule `rfc/ip`
states (`Whole.LeftOutIds4`): for any other the form allows no log. With
`breaks := Ipv4IdentificationUniqueEach` (RFC 6864 4.3, RFC 791 3.2) and `keeps := Ipv4IdentificationCounted counter`, two
non-atomic IPv4 datagrams with one identity may leave while the first may be alive once the counter that draws their
Identifications went once around. Every other rule is the one `rfc/ip` states. -/
def ipRoutedExceptIds4 (breaks : List (Nat × Nat × Ipv4Datagram) → Prop) (keeps : IdRule4) (c₀ : Config)
    (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    Machines.Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let ofRfc := ∀ H, Whole.LeftOutIds4 breaks H ipChoices
  let kept := ipNativeRoutedRfcIds4 keeps c₀ e4₀ g4 g6 six₀
  { kept with
    Allowed := fun log => ofRfc ∧ kept.Allowed log
    Finished := fun log => ofRfc ∧ kept.Finished log }

/-- The form IP is proved against is this one: it breaks RFC 6864 4.3 and keeps `countedIds4`. -/
theorem ipRoutedExceptIds4_counted (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    ipRoutedExceptIds4 Ipv4IdentificationUniqueEach (countedIds4 c₀) c₀ e4₀ g4 g6 six₀ =
      ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀ := by
  have ofRfc : ∀ H, Whole.LeftOutIds4 Ipv4IdentificationUniqueEach H ipChoices := fun H =>
    Whole.leftOutIds4_uniqueEach H ipChoices
  simp only [ipRoutedExceptIds4, ofRfc, implies_true, true_and, ipNativeRoutedRfc]

#print axioms ipRoutedExceptIds4_counted

end IpLayerTop
