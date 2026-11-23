import QuicPacketRules

/-!
# Key update and the AEAD limits (RFC 9001 6 and 6.6)

The sender rules for the 1-RTT key generation (`OneRttGenOk`) and for the
AEAD confidentiality limit (`PacketKeysOk`), met by an endpoint that updates
its keys, and binding where RFC 9001 says the endpoint MUST act:

* `update_after_confirm`: after the handshake is confirmed, an endpoint may
  initiate the first key update (6.1);
* `no_update_before_confirm`: before, it may not ("MUST NOT initiate a key
  update prior to having confirmed the handshake");
* `follow_peer_update`: once a packet from the peer opened with the next
  keys, the only generation it may send with is the peer's ("The endpoint
  MUST update its send keys to the corresponding key phase in response",
  6.2), so not updating breaks the rule;
* `limit_forces_update`: with 2^23 packets protected under the current
  AEAD_AES_128_GCM keys, a packet under those keys breaks the
  confidentiality limit, and one under the next generation is within it
  (6.6: "Endpoints MUST initiate a key update before sending more protected
  packets than the confidentiality limit for the selected AEAD permits").
-/

namespace QuicSpec.KeyUpdateSatisfiable

open QuicSpec

/-- RFC 9001 6.1: a confirmed endpoint on generation 0 may move to
generation 1. -/
theorem update_after_confirm : OneRttGenOk ⟨0, 0, True, fun _ => False⟩ 1 := by
  simp [OneRttGenOk]

/-- RFC 9001 6.1: "An endpoint MUST NOT initiate a key update prior to having
confirmed the handshake (Section 4.1.2)." -/
theorem no_update_before_confirm : ¬ OneRttGenOk ⟨0, 0, False, fun _ => False⟩ 1 := by
  simp [OneRttGenOk]

/-- RFC 9001 6.2: the peer updated to generation 2 while this endpoint sends
with generation 1: the only allowed generation is 2. -/
theorem follow_peer_update (gen : Nat) (h : OneRttGenOk ⟨1, 2, True, fun _ => True⟩ gen) : gen = 2 := by
  simpa [OneRttGenOk] using h

/-- A client that has protected 2^23 1-RTT packets with the keys of
generation 0 under AEAD_AES_128_GCM, and none with generation 1. -/
def atLimit : PacketSendCtx where
  role := .client
  sentPacketNumbers := fun _ => []
  largestAcked := fun _ => none
  spinEnabled := false
  spinPolicy := ⟨0, 1, true, false, True⟩
  spinEvents := []
  spinSelector := 0
  originalVersion := .v1
  negotiatedVersion := .v1
  peerTransportParametersProcessed := True
  initialAbandoned := True
  processedOneRtt := True
  oneRttKeysInstalled := True
  clientDcid := .established [1, 2, 3, 4, 5, 6, 7, 8]
  retryReceived := none
  firstScid := []
  firstHello := []
  clientFirstScid := []
  peerIssuedCids := []
  peerIssuedCidSeqs := []
  dcidRetired := False
  keys := ⟨0, 0, True, fun _ => False⟩
  suite := .aes128gcm
  smallPackets := false
  protectedCount := fun pt v g => if pt = .oneRtt ∧ v = .v1 ∧ g = 0 then 2 ^ 23 else 0
  integrityReached := False
  tokenVersion := fun _ => none
  ticketVersion := none

def onePacket : Packet := .oneRtt false 0 false [1, 2, 3, 4, 5, 6, 7, 8] 1 0 (List.replicate 20 0)

/-- RFC 9001 6.6: the current keys are at the confidentiality limit, so a
packet protected with them breaks the rule, and a packet protected with the
next generation, which the endpoint may move to (`update_after_confirm`),
is within it. -/
theorem limit_forces_update :
    ¬ PacketKeysOk atLimit onePacket 0 [] ∧ PacketKeysOk atLimit onePacket 1 [] ∧
      OneRttGenOk atLimit.keys 1 := by
  refine ⟨fun h => ?_, fun pt h => ?_, update_after_confirm⟩
  · have := (h .oneRtt rfl).1
    simp [atLimit, aeadFor, ConfWithin, onePacket, Packet.keyVersion] at this
  · simp only [onePacket, Packet.packetType?, Option.some.injEq] at h
    subst h
    refine ⟨?_, fun h => h⟩
    simp [atLimit, aeadFor, ConfWithin, Packet.keyVersion]

#print axioms update_after_confirm
#print axioms no_update_before_confirm
#print axioms follow_peer_update
#print axioms limit_forces_update

end QuicSpec.KeyUpdateSatisfiable
