import CookieWitnesses

/-!
# No cookie opens a connection from an IPv4-mapped source

A host listens on port 80 of 2001:db8::2 and takes an <ACK> that confirms its
cookie, as in `CookieWitnesses.openLog` but over IPv6 and from any client
address (`openLog`).

* `plain_opens_ok`: from 2001:db8::1 the log meets `CookieOpensOk`.
* `mapped_open_rejected`: the same log from ::ffff:10.0.0.1 does not. The
  host drops that client's <SYN> (`DropCause.mappedSyn`), so it never sent
  the cookie.
-/

namespace TcpProtoSpec.CookieMappedWitness

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.Lookup TcpProtoSpec.PeerLog
  TcpProtoSpec.CookieTrace TcpProtoSpec.CookieWitnesses

def host : BitVec 128 := 0x20010db8000000000000000000000002#128
def plain : BitVec 128 := 0x20010db8000000000000000000000001#128
def mapped : BitVec 128 := 0xffff0a000001#128

def pairOf (client : BitVec 128) : Pair Address := ⟨⟨.v6 host, 80⟩, ⟨.v6 client, 12345⟩⟩

def netOf (client : BitVec 128) : Network := .ipv6 host client

/-- The client's <ACK>, `<SEQ=1001><ACK=5004>`. -/
def ackFrom (client : BitVec 128) : Rx :=
  { ackTaken with arrival := { segment := WireRoundTrip.sent (netOf client) ackSent.seg } }

def synFrom (client : BitVec 128) : Rx :=
  { synRebuilt with
    arrival := { segment := Cookie.rebuiltSyn (netOf client) (ackFrom client).seg 1000 8940 } }

def synAckTo (client : BitVec 128) : Tx :=
  { synAckRebuilt with seg := Cookie.rebuiltSynAck (netOf client) (ackFrom client).seg 1000 1440 }

/-- A record listens, then opens from the cookie the <ACK> confirms. -/
def openLog (client : BitVec 128) : List (HostEv Unit) :=
  [.conn 1 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩,
   .conn 1 ⟨some (pairOf client), none, .rebuilt (.received (synFrom client) peerRecvMore)⟩,
   .conn 1 ⟨some (pairOf client), none, .rebuilt (.sent (synAckTo client) peerSendMore)⟩,
   .conn 1 ⟨some (pairOf client), none, .entry (.received (ackFrom client) peerRecvMore)⟩]

theorem plain_opens_ok : CookieOpensOk (some tag) (openLog plain) (cs other) := by
  refine ⟨fun i nm x r m h rebuilt => ?_, fun i nm x e h rebuilt => ?_⟩
  all_goals rcases i with _ | _ | _ | _ | i
  all_goals cases h
  all_goals cases rebuilt
  · exact ⟨pairOf plain, tag, netOf plain, synAckTo plain, peerSendMore, ackFrom plain, peerRecvMore,
      8940, 1000, 1440, awaits80, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
      (show (recordAt (cs other) ((openLog plain).take 1) 1).listening = [awaits80] by decide +kernel),
      ⟨rfl, nofun, nofun⟩, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        .inl rfl⟩, rfl, rfl, rfl, by decide⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl, by decide, _, _, _, rfl, rfl⟩

theorem mapped_open_rejected : ¬ CookieOpensOk (some tag) (openLog mapped) (cs other) := by
  rintro ⟨opens, -⟩
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, -, -, pair, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      unmapped⟩ :=
    opens 1 1 _ (synFrom mapped) peerRecvMore rfl rfl
  cases pair
  exact absurd unmapped (by decide)

end TcpProtoSpec.CookieMappedWitness
