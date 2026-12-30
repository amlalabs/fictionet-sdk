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

/-- What a host reads of what an IPv6 path takes, but the clock. -/
def paths6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (host.config, host.payload_max, host.has_pmtu6, host.pmtu6, host.path_mtu_entries)

/-- What a path takes depends on the clock only when something was learned about a path. -/
theorem payload_max6_same (paths : paths6 next = paths6 host) (clock : host.has_pmtu6 = true → next.now = host.now)
    (destination : U128) : Host.payload_max6 mem next destination = Host.payload_max6 mem host destination := by
  simp only [paths6, Prod.mk.injEq] at paths
  unfold Host.payload_max6 Host.pmtu6_entries
  cases learned : host.has_pmtu6
  · simp only [paths, learned, Bool.false_eq_true, ↓reduceIte]
  · simp only [paths, learned, clock learned]

theorem FitsPath6.same (fits : FitsPath6 mem host f) (paths : paths6 next = paths6 host)
    (clock : host.has_pmtu6 = true → next.now = host.now) : FitsPath6 mem next f := fun whole version =>
  have ⟨destination, limit, to_, limited, within⟩ := fits whole version
  ⟨destination, limit, to_, (payload_max6_same paths clock destination).trans limited, within⟩

end IpLayerFrontFitting
