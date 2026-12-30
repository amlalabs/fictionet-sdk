import CookieMappedWitness

/-!
# No <SYN> opens a connection from an IPv4-mapped source

A record listens on port 80 of 2001:db8::2 and takes the <SYN> of
`HandshakeRun.synTaken` as the start of a connection, over IPv6 and from any
client address (`opens`).

* `plain_syn_opens`: from 2001:db8::1 the event meets `EvOk`.
* `mapped_syn_rejected`: the same event from ::ffff:10.0.0.1 does not. The
  host drops that <SYN> (`DropCause.mappedSyn`).
-/

namespace TcpProtoSpec.MappedSynWitness

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.Lookup TcpProtoSpec.Satisfiable TcpProtoSpec.PeerLog
  TcpProtoSpec.HandshakeRun TcpProtoSpec.CookieWitnesses TcpProtoSpec.CookieMappedWitness

def listens : List (HostEv Unit) :=
  [.conn 1 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩]

/-- The record that listens takes the client's <SYN>. -/
def opens (client : BitVec 128) : HostEv Unit :=
  .conn 1 ⟨some (pairOf client), none, .entry (.received
    { synTaken with arrival := { segment := WireRoundTrip.sent (netOf client) openSyn.seg } } peerRecvMore)⟩

theorem plain_syn_opens : EvOk (fun _ => 0) (cs other) listens (opens plain) :=
  ⟨.listen awaits80, ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨rfl, nofun, nofun⟩⟩,
    (by decide +kernel : (recordAt (cs other) listens 1).listening = [awaits80]),
    fun _ _ => ⟨⟨rfl, by decide +kernel⟩, by decide⟩⟩

theorem mapped_syn_rejected : ¬ EvOk (fun _ => 0) (cs other) listens (opens mapped) := by
  rintro ⟨w, -, holds, unmapped⟩
  cases w with
  | listen l => exact absurd (unmapped l rfl).2 (by decide)
  | tcb p =>
    have none_ : (recordAt (cs other) listens 1).tcbs = [] := by decide +kernel
    exact absurd (none_.symm.trans holds) nofun
  | _ => exact holds

end TcpProtoSpec.MappedSynWitness
