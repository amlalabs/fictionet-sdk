import Ip.Facts.ProtoSpec
import Router.Spec.Spec

section

namespace FictionetSpec.Router
open FictionetSpec.Ip
/-! ## Facts about the rules -/

/- RFC text (verbatim):
RFC 1812 5.3.13.4:
   However,
   such an option MUST NOT be enabled by default.
-/
/-- The required defaults: source routes forwarded, Record Route and
Timestamp processed, martian checks performed, source validation off. -/
theorem rfcDefaults_values :
    Switches.rfcDefaults.sourceRouteDiscard = false ∧ Switches.rfcDefaults.recordRouteIgnore = false ∧
    Switches.rfcDefaults.timestampIgnore = false ∧ Switches.rfcDefaults.martianChecks = true ∧
    Switches.rfcDefaults.sourceValidation = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
   ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/-- The envelope of the RFC 1812 5.2.2 Parameter Problems is `rfc/ip`'s: with
a cause whose message `Icmp4ErrorFor` allows, it is `Icmp4ErrorResponse`. -/
theorem envelope4_response (cfg : Config) (a : Arrival) (pointer : Nat) (c : Icmp4Cause)
    (out : Ipv4Datagram) (x : Icmp4Message) (h : Envelope4 cfg a pointer out x)
    (hc : Icmp4ErrorFor (ctx4 cfg) (arr4 a).octets c x) :
    Icmp4ErrorResponse (ctx4 cfg) (arr4 a) c out x := by
  obtain ⟨⟨trusted, hl⟩, notSup, src, maySend, whole, enc, proto, dst, encx, q, hx, quote⟩ := h
  subst hx
  refine ⟨Or.inl trusted, fun _ short => absurd hl (Nat.not_le.mpr short), notSup, id, src, maySend,
    whole, enc, proto, dst, encx, hc, quote⟩

/- RFC text (verbatim):
RFC 1812 5.3.5.1:
   Limited broadcasts MUST NOT be forwarded.  Limited broadcasts MUST
   NOT be discarded.
-/
/-- A limited broadcast is never passed to the forwarder. -/
theorem limitedBroadcast_not_forwarded (cfg : Config) (d : Ipv4Datagram)
    (h : v4IsLimitedBroadcast d.header.dst) (dst : BitVec 32) (sr : Option (Nat × Ipv4Option))
    (fromRoute : Bool) (hId : cfg.routerId ≠ d.header.dst) :
    ¬ Classify4 cfg d (.forward dst sr fromRoute) := by
  intro hc
  rcases hc with ⟨_, nb, _⟩ | ⟨eq, _⟩
  · exact nb h
  · exact hId eq.symm

/- RFC text (verbatim):
RFC 1812 4.3.2.7:
   o A packet sent as a Link Layer broadcast or multicast, or
-/
/-- No ICMP error is ever sent about a packet that arrived as a link-layer
multicast. -/
theorem no_error_about_link_multicast (cfg : Config) (st : State) (a : Arrival)
    (hm : a.link = .multicast) (causes : Cause4 → Prop) (o : Originated)
    (w : List (Nat × Bytes)) : ¬ Error4 cfg st a causes o w := by
  rintro ⟨c, out, x, -, -, hr, -⟩
  have sup : Icmp4ErrorSuppressed true (fun _ => False) (arr4 a) :=
    Or.inr ⟨rfl, by simp [Ipv4Arrival.linkLayerMulticast, arr4, hm]⟩
  cases c with
  | rfc c => exact hr.2.2.1 sup
  | truncated => exact hr.2.2.1 sup
  | strictNotOurs => exact hr.2.2.1 sup

end FictionetSpec.Router

end
