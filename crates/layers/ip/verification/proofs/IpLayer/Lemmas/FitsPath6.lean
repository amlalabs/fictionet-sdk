import IpLayer.Lemmas.PmtuReads

/-! # A packet no longer than its IPv6 path takes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host next : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {f : StackBoundary.Frame}

/-- The packet `f`, if it is an IPv6 packet, is no longer than its path takes at the host's clock. -/
def FitsPath6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (f : StackBoundary.Frame) : Prop :=
  40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 → ∃ destination limit,
    destination6 f.bytes = natBytes 16 destination.val ∧
    Host.payload_max6 mem host destination = ok limit ∧ f.bytes.length ≤ limit.val + 40

/-- What a path takes depends on the clock only when something was learned about a path. -/
theorem payload_max6_same (same : next = { host with
      icmp := next.icmp, limit := next.limit, limit4 := next.limit4, ident4 := next.ident4, ident6 := next.ident6
      now := next.now })
    (clock : host.has_pmtu6 = true → next.now = host.now) (destination : U128) :
    Host.payload_max6 mem next destination = Host.payload_max6 mem host destination := by
  rw [same]
  unfold Host.payload_max6
  cases learned : host.has_pmtu6
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, clock learned]
    rfl

theorem FitsPath6.same (fits : FitsPath6 mem host f) (same : next = { host with
      icmp := next.icmp, limit := next.limit, limit4 := next.limit4, ident4 := next.ident4, ident6 := next.ident6
      now := next.now })
    (clock : host.has_pmtu6 = true → next.now = host.now) : FitsPath6 mem next f := fun whole version =>
  have ⟨destination, limit, to_, limited, within⟩ := fits whole version
  ⟨destination, limit, to_, (payload_max6_same same clock destination).trans limited, within⟩

end IpLayerFrontFitting
