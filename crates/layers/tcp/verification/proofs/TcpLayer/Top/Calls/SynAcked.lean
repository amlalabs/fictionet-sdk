import TcpLayer.Lemmas.HandshakeStays.Ack
import TcpLayer.Top.Calls.Reads

/-! # A connection whose SYN is acknowledged is established

An ACK is taken only with the peer's SYN, or after it (RFC 9293 3.10.7.3, 3.10.7.4). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

theorem established_of_acked {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    {nm : Nat} (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log) {c : Inc Message}
    (among : c ∈ cs nm) (acked : (sndState c.agreed c.proto).synAcked = true) : established c.agreed c.proto = true :=
  let ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c among
  Bool.and_eq_true_iff.mpr ⟨SendStream.synAcked_peerSyn _ trace.events_ok acked, acked⟩

#print axioms established_of_acked

end TcpTop
