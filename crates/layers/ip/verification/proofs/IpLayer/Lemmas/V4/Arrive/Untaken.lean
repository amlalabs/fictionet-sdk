import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.V4.Base.Taken

/-! # An IPv4 datagram that the host does not read is dropped

Its header is not whole, its options are not, or they ask for a source route. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV4

theorem recv4_untaken {cfg : HostConfig} {q : Whole.State} {p : Slice U8} {link : StackBoundary.LinkCast}
    (untaken : v4.taken_ingress p = ok none) : Whole.Step cfg ipChoices q (.recv4 (wire p.val) link .none) q := by
  have read := taken_ingress_spec p
  rw [untaken, WP.spec_ok] at read
  by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
  · exact ⟨.inl ⟨allowed,
      ⟨fun came => read ⟨came.left.left, came.left.right.right.right, allowed⟩,
        fun came => read ⟨came.left.left, came.left.right.left, allowed⟩⟩,
      fun came => read ⟨came.right.left, came.right.right.right.right, allowed⟩,
      fun part => absurd ⟨part.left, part.right.left, allowed⟩ read⟩, rfl⟩
  · exact ⟨.inr ⟨allowed, rfl⟩, rfl⟩

end IpLayerV4
