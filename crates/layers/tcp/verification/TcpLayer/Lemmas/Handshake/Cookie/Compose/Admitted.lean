import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup

/-!
# The rebuilt <SYN> of a seated cookie confirmation is from a valid source

RFC 4987 §3.6: the <SYN> a cookie stood for is rebuilt from the <ACK> that
confirms it, and arrives as the <ACK> did. `open_cookie_listener` seats the
connection only when TCP would not ignore that <SYN> (`syn_ignored_at` with
IP's verdicts on the <ACK>'s datagram: RFC 9293 §3.9.2.3, MUST-57 and
MUST-63). `admitted_source`: IP's record of the <ACK> then says its source is
valid and specified.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (tcpToAddr)
open TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerCookieCompose

/-- A confirmation whose rebuilt <SYN> `syn_ignored_at` admits came from a
valid, specified source, as IP's record of it (`segIn`) reads. -/
theorem admitted_source {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {syns : Syns} {segIn : TcpProtoSpec.SegmentIn} (seg : TcpProtoSpec.Segment)
    (hsyn : seg.header.flags.syn = true)
    (netOf_eq : network_of srcA dstA = ok (some net))
    (synsEq : syns_of dg = ok syns)
    (admitted : syn_ignored_at syns net = ok false)
    (srcv : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup))
    (unspec : segIn.facts.sourceUnspecified = TcpProtoSpec.unspecifiedSource (tcpToAddr srcA)) :
    segIn.facts.sourceValid = true ∧ segIn.facts.sourceUnspecified = false := by
  obtain ⟨syns', hs', h⟩ := TcpLayerHost.syn_ignored_at_rfc dg net seg hsyn
  rw [synsEq] at hs'
  cases Result.ok_injective hs'
  rw [admitted] at h
  have e := (Result.ok_injective h).symm
  simp only [TcpProtoSpec.discardsSyn, hsyn, Bool.true_and, Bool.or_eq_false_iff] at e
  obtain ⟨⟨-, hv⟩, hu⟩ := e
  rw [srcv, unspec, ← netOf_source_of_network netOf_eq]
  refine ⟨?_, ?_⟩
  · revert hv
    cases net <;> cases dg.source_class <;> simp [netSwap, netOf]
  · cases net <;> exact hu

end TcpLayerCookieCompose
