import Quic.Facts.Machines
import Quic.Facts.PacketWire
import Quic.Facts.Wire
import Quic.Spec.Endpoint
import Quic.Spec.NoFragment
import SerialArithmetic
import StackBoundary
import WirePrelude
import WireVarint

section

namespace QuicSpec
/-! ## RFC examples and rejected inputs

The varint and packet-number examples from RFC 9000 Appendix A are checked
beside their definitions above. The following vectors check QUIC's header
mask application and sampling against RFC 9001 and RFC 9369 Appendix A.
Their published masks and ciphertext are inputs: AES, ChaCha20, HKDF and
AEAD correctness remain outside this wire specification's scope.
-/

/-- RFC 9001 and RFC 9369 Appendix A.2: actual ClientHello CRYPTO data. -/
def clientHelloExample : Bytes := ofHex
  ("010000ed0303ebf8fa56f12939b9584a3896472ec40bb863cfd3e868" ++
   "04fe3a47f06a2b69484c00000413011302010000c000000010000e00000b6578" ++
   "616d706c652e636f6dff01000100000a00080006001d00170018001000070005" ++
   "04616c706e000500050100000000003300260024001d00209370b2c9caa47fba" ++
   "baf4559fedba753de171fa71f50f1ce15d43e994ec74d748002b000302030400" ++
   "0d0010000e0403050306030203080408050806002d00020101001c0002400100" ++
   "3900320408ffffffffffffffff05048000ffff07048000ffff08011001048000" ++
   "75300901100f088394c8f03e51570806048000ffff")

end QuicSpec

end

section

/-!
# The endpoint and token rules can be met, and bind

RFC 9000 5.1, 5.1.2, 5.2.3 and 8.1: a server issues a Retry token and later
a NEW_TOKEN token (once more to repair its loss), names each kind so it can
tell them apart, ties the NEW_TOKEN token to the client's address, checks
the token of every Initial; the client repeats the Retry token in its later
Initials and keeps it out of future connections; the endpoint never reuses
a connection ID, never forgets one without retiring it, runs two
zero-length-ID connections on different ports, and, with no connection
continuity, sends disable_active_migration. `endpoint_satisfiable` meets
every mandatory rule of `QuicEndpoint` at once.

Three of those rules also take a property of a source of values that one
run cannot show ("Connection IDs MUST NOT contain any information that can
be used by an external observer ... to correlate them" (RFC 9000 5.1); "MUST
NOT include information that would allow values to be linked by an observer"
(RFC 9000 8.1.3); "MUST be difficult to guess" (RFC 9000 8.1.4), "integrity
protection", "replay of tokens is prevented or limited" (RFC 9000 8.1.4);
"MUST avoid the creation of a stateless reset oracle" (RFC 9000 5.2.3)). The theorem holds for every
source that has them: they are its hypotheses, never chosen here.

Each rule binds: a run that breaks the part a run can show fails it
(`*_fails` below).
-/

namespace QuicSpec.EndpointSatisfiable

open QuicSpec QuicSpec.Endpoint
open QuicSpec.Migration (Address)

/-! ## Connection IDs (5.1, 5.1.2, 5.2.3) -/

/-- Two concurrent connections with zero-length connection IDs, on ports
4433 and 4434. -/
def localAddr (c : Nat) : Address := ⟨[10, 0, 0, 1], 4433 + c⟩

def zeroLength (_ : Nat) : Bool := true

def concurrent (c d : Nat) : Prop := c ≤ 1 ∧ d ≤ 1

theorem zero_length_ok : ZeroLengthAddressOk localAddr zeroLength concurrent false := by
  intro _ c d ne _ _ _ h
  simp only [localAddr, Address.mk.injEq, true_and] at h
  exact ne (by omega)

/-- RFC 9000 5.1: one port for both breaks the rule. -/
theorem zero_length_fails :
    ¬ ZeroLengthAddressOk (fun _ => ⟨[10, 0, 0, 1], 4433⟩) zeroLength concurrent false :=
  fun h => h rfl 0 1 (by decide) ⟨by decide, by decide⟩ rfl rfl rfl

/-- The connection IDs issued on one connection. -/
def issued : List Bytes := [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]

theorem cids_ok {uncorrelated : Prop} (h : uncorrelated) : ConnectionIdsOk uncorrelated issued :=
  ⟨h, by decide⟩

/-- RFC 9000 5.1: "the same connection ID MUST NOT be issued more than once on
the same connection", whatever the source. -/
theorem cids_fails (uncorrelated : Prop) :
    ¬ ConnectionIdsOk uncorrelated [[1, 2, 3, 4], [1, 2, 3, 4]] :=
  fun ⟨_, h⟩ => by revert h; decide

theorem retirement_ok : RetirementTrackingOk [0] [0, 1] := by unfold RetirementTrackingOk; decide

/-- RFC 9000 5.1.2: "An endpoint MUST NOT forget a connection ID without
retiring it". -/
theorem retirement_fails : ¬ RetirementTrackingOk [0] [1] := by unfold RetirementTrackingOk; decide

theorem load_balancing_ok {noOracle : Prop} : LoadBalancingOk false true false noOracle :=
  ⟨fun h => (by cases h), fun _ => rfl⟩

/-- RFC 9000 5.2.3: a simple load balancer without the stateless reset
oracle property breaks the rule. -/
theorem load_balancing_fails : ¬ LoadBalancingOk false true true False :=
  fun ⟨h, _⟩ => h rfl

/-! ## Tokens (8.1) -/

def client : Address := ⟨[192, 0, 2, 7], 50000⟩

/-- The Retry token starts with 0 and the NEW_TOKEN token with 1, so the
server can tell how each was provided (8.1.1). -/
def retryToken : Bytes := [0, 7, 7, 7]
def newToken : Bytes := [1, 192, 0, 2, 7, 9]

def tokens : List IssuedToken :=
  [⟨retryToken, .retry, client, 0⟩, ⟨newToken, .newToken, client, 50⟩]

def classify (t : Bytes) : Option TokenKind :=
  match t.head? with
  | some 0 => some .retry
  | some 1 => some .newToken
  | _ => none

/-- The client address the server reads from a NEW_TOKEN token. -/
def addressOf (t : Bytes) : Option Bytes :=
  if t.head? = some 1 then some ((t.drop 1).take 4) else none

theorem kind_ok : TokenKindIdentifiable classify tokens := by unfold TokenKindIdentifiable; decide

/-- RFC 9000 8.1.1: a server that cannot tell the kinds apart breaks the
rule. -/
theorem kind_fails : ¬ TokenKindIdentifiable (fun _ => some .retry) tokens := by
  unfold TokenKindIdentifiable; decide

/-- The client's Initials: one before the Retry with no token, two after it
with the Retry token. -/
def initials : List (Bytes × Bool) := [([], false), (retryToken, true), (retryToken, true)]

theorem client_tokens_ok : ClientTokensOk none (some retryToken) initials := by
  refine ⟨fun tok after m h => ?_, fun tok after m h => ?_⟩ <;>
    simp only [initials, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m <;>
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- RFC 9000 8.1.2: "This token MUST be repeated by the client in all Initial
packets it sends for that connection after it receives the Retry packet":
an Initial after the Retry without it breaks the rule. -/
theorem client_tokens_fails : ¬ ClientTokensOk none (some retryToken) [([], false), ([], true)] :=
  fun ⟨h, _⟩ => by simpa [retryToken] using h [] true (by simp) rfl

/-- The first Initial of a later connection to the same server carries the
NEW_TOKEN token. -/
theorem future_ok : FutureTokenOk false true false := ⟨rfl, .inl rfl⟩

/-- RFC 9000 8.1.3: "The client MUST NOT use the token provided in a Retry
for future connections." -/
theorem future_fails : ¬ FutureTokenOk true true false := fun ⟨h, _⟩ => by cases h

/-- The NEW_TOKEN frames sent: the token, then the same token again to
repair the loss of the first frame. -/
def newTokensSent : List (Bytes × Bool) := [(newToken, false), (newToken, true)]

theorem new_tokens_ok {unlinkable : Prop} (h : unlinkable) : NewTokensOk unlinkable newTokensSent := by
  refine ⟨h, by decide, fun t m r => ⟨(newToken, false), by simp [newTokensSent], rfl, ?_⟩⟩
  simp only [newTokensSent, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · cases r
  · rfl

/-- RFC 9000 8.1.3: "A server MUST ensure that every NEW_TOKEN frame it sends
is unique across all clients, with the exception of those sent to repair
losses": the same token twice, neither a repair, breaks the rule. -/
theorem new_tokens_fails (unlinkable : Prop) :
    ¬ NewTokensOk unlinkable [(newToken, false), (newToken, false)] :=
  fun ⟨_, h, _⟩ => by revert h; decide

theorem check_ok : TokenCheckOk true false true := fun _ _ => rfl

/-- RFC 9000 8.1.3: "When a server receives an Initial packet with an address
validation token, it MUST attempt to validate the token, unless it has
already completed address validation." -/
theorem check_fails : ¬ TokenCheckOk true false false := fun h => by cases h rfl rfl

theorem scheme_ok {hardToGuess integrityProtected replayLimited : Prop} (g : hardToGuess)
    (i : integrityProtected) (r : replayLimited) :
    TokenSchemeOk hardToGuess integrityProtected replayLimited addressOf tokens := by
  refine ⟨g, i, r, fun t m k => ?_⟩
  simp only [tokens, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · cases k
  · decide

/-- RFC 9000 8.1.4: "Tokens sent in NEW_TOKEN frames MUST include information
that allows the server to verify that the client IP address has not changed
from when the token was issued": a scheme whose NEW_TOKEN token carries no
address breaks the rule, whatever else holds. -/
theorem scheme_fails (hardToGuess integrityProtected replayLimited : Prop) :
    ¬ TokenSchemeOk hardToGuess integrityProtected replayLimited (fun _ => none) tokens :=
  fun ⟨_, _, _, h⟩ => by simpa using h ⟨newToken, .newToken, client, 50⟩ (by simp [tokens]) rfl

/-! ## All at once -/

/-- RFC 9000 5.1, 5.1.2, 5.2.3, 8.1.1 to 8.1.4: the run above meets every
mandatory rule of `QuicEndpoint` at once, for every source of connection IDs
and tokens with the observer properties the RFC requires. -/
theorem endpoint_satisfiable {uncorrelated unlinkable hardToGuess integrityProtected replayLimited
    noOracle : Prop} (u : uncorrelated) (l : unlinkable) (g : hardToGuess) (i : integrityProtected)
    (r : replayLimited) :
    ZeroLengthAddressOk localAddr zeroLength concurrent false ∧ ConnectionIdsOk uncorrelated issued ∧
      RetirementTrackingOk [0] [0, 1] ∧ LoadBalancingOk false true false noOracle ∧
      TokenKindIdentifiable classify tokens ∧ ClientTokensOk none (some retryToken) initials ∧
      FutureTokenOk false true false ∧ NewTokensOk unlinkable newTokensSent ∧
      TokenCheckOk true false true ∧
      TokenSchemeOk hardToGuess integrityProtected replayLimited addressOf tokens :=
  ⟨zero_length_ok, cids_ok u, retirement_ok, load_balancing_ok, kind_ok, client_tokens_ok, future_ok,
    new_tokens_ok l, check_ok, scheme_ok g i r⟩

end QuicSpec.EndpointSatisfiable

end

section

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

end QuicSpec.KeyUpdateSatisfiable

end

section

/-!
# Connection migration can be met, and binds

A server whose client migrates (RFC 9000 9.3): the server receives a
non-probing packet from a new client address, starts path validation of the
new path and of the previously active one, sends a PATH_CHALLENGE on each,
receives the PATH_RESPONSE, resets its congestion controller and RTT
estimator for the new path, and sends its next non-probing packet to the new
address (`migration_satisfiable`). The trace meets at once the trace rules of
`QuicMigration`: `MigrationResponseOk`, `NoEarlyMigration`,
`DisableMigrationOk`, `PreviousPathRevalidated`, `RecoveryResetOnMigration`,
`ConnectionIdPerPath` and `ZeroLengthNoMigration`, and the peer address it
uses follows the highest-numbered non-probing packet
(`PeerAddressFollowsHighest`).

Doing nothing breaks the rule: a server that sees the migration and neither
validates the new path nor moves to it (`ignore_migration_fails`), or that
validates but keeps sending to the old address (`stay_on_old_address_fails`),
does not meet `MigrationResponseOk`.
-/

namespace QuicSpec.MigrationSatisfiable

open QuicSpec QuicSpec.Migration

/-- The server's address, and the client's address before and after it
migrates. -/
def serverAddr : Address := ⟨[10, 0, 0, 1], 443⟩
def clientOld : Address := ⟨[10, 0, 0, 2], 5000⟩
def clientNew : Address := ⟨[10, 0, 0, 3], 6000⟩

/-- The server's path to the client before and after the migration. -/
def oldPath : Path := ⟨serverAddr, clientOld⟩
def newPath : Path := ⟨serverAddr, clientNew⟩

def challengeNew : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]
def challengeOld : Bytes := [8, 7, 6, 5, 4, 3, 2, 1]

/-- The server's trace. The client's connection IDs: `[1]` on the old path,
`[2]` on the new one (9.5). -/
def tr : Trace :=
  [ .received oldPath 0 [.ping],
    .sent oldPath [1] [.ping],
    -- 9.3: a non-probing packet from a new peer address.
    .received newPath 1 [.ping],
    .validationStarted newPath,
    -- 9.3.3: validate the previously active path.
    .validationStarted oldPath,
    .sent newPath [2] [.pathChallenge challengeNew],
    .sent oldPath [1] [.pathChallenge challengeOld],
    .received newPath 2 [.pathResponse challengeNew],
    .validationSucceeded newPath,
    -- 9.4: the host changed, so congestion control and RTT start over.
    .recoveryReset newPath,
    .sent newPath [2] [.ping] ]

/-- The peer address in use before each position. -/
def current (i : Nat) : Address := if i ≤ 2 then clientOld else clientNew

theorem migration_response : MigrationResponseOk current tr := by
  intro i p pn frames h ne np
  rcases i with _|_|_|_|_|_|_|_|_|_|_|i <;> simp [tr] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact absurd rfl ne
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨.inr (.inr ⟨3, by omega, rfl⟩), ?_⟩
    intro k q dcid fs ik hk nk _ _
    rcases k with _|_|_|_|_|_|_|_|_|_|_|k <;> simp [tr] at hk <;> try omega
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      exact absurd (fun f m => by simp at m; subst m; trivial) nk
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      exact absurd (fun f m => by simp at m; subst m; trivial) nk
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact absurd (fun f m => by simp at m; subst m; trivial) np

theorem no_early_migration : NoEarlyMigration oldPath (fun _ => False) tr := by
  intro i p dcid frames h _ ne
  rcases i with _|_|_|_|_|_|_|_|_|_|_|i <;> simp [tr] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ne rfl

theorem disable_migration : DisableMigrationOk true false oldPath tr := by
  intro _ _ e m p hp _
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sentPath] at hp <;> subst hp <;> rfl

theorem previous_revalidated : PreviousPathRevalidated tr 2 oldPath := ⟨4, by omega, rfl⟩

theorem recovery_reset : RecoveryResetOnMigration tr oldPath newPath 8 := fun _ _ => rfl

theorem cid_per_path : ConnectionIdPerPath (fun _ _ => False) tr := by
  intro e₁ m₁ e₂ m₂ p q dcid f₁ f₂ h₁ h₂ _
  subst h₁ h₂
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at m₁ m₂
  rcases m₁ with h | h | h | h | h | h | h | h | h | h | h <;> simp at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    rcases m₂ with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp at h' <;>
    obtain ⟨rfl, h', rfl⟩ := h' <;> simp_all [oldPath, newPath]

theorem zero_length : ZeroLengthNoMigration true oldPath tr := by
  intro _ e m p hp
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sentPath] at hp <;> subst hp <;> rfl

/-- 9.3: the highest-numbered non-probing packet (packet 1) came from the
new address, which the server uses after it. -/
theorem follows_highest : PeerAddressFollowsHighest [(0, clientOld), (1, clientNew)] clientNew :=
  .inr ⟨1, by simp, by simp⟩

/-- RFC 9000 9, 9.3, 9.3.3, 9.4 and 9.5: the server's handling of the
client's migration meets the migration rules at once. -/
theorem migration_satisfiable :
    MigrationResponseOk current tr ∧ NoEarlyMigration oldPath (fun _ => False) tr ∧
      DisableMigrationOk true false oldPath tr ∧ PreviousPathRevalidated tr 2 oldPath ∧
      RecoveryResetOnMigration tr oldPath newPath 8 ∧
      ConnectionIdPerPath (fun _ _ => False) tr ∧ ZeroLengthNoMigration true oldPath tr ∧
      PeerAddressFollowsHighest [(0, clientOld), (1, clientNew)] clientNew :=
  ⟨migration_response, no_early_migration, disable_migration, previous_revalidated,
    recovery_reset, cid_per_path, zero_length, follows_highest⟩

/-! ## Doing nothing breaks the rule -/

/-- The server sees the migration and does nothing about it. -/
def ignoring : Trace := [.received oldPath 0 [.ping], .received newPath 1 [.ping]]

def ignoringCurrent (_ : Nat) : Address := clientOld

/-- RFC 9000 9 and 9.3: "An endpoint MUST perform path validation (Section
8.2) if it detects any change to a peer's address, unless it has previously
validated that address." A server that ignores the migration breaks the
rule. -/
theorem ignore_migration_fails : ¬ MigrationResponseOk ignoringCurrent ignoring := by
  intro h
  obtain ⟨v, -⟩ := h 1 newPath 1 [.ping] rfl (by simp [newPath, ignoringCurrent, clientNew, clientOld])
    (fun hp => hp .ping (by simp))
  rcases v with ⟨j, lt, hj⟩ | ⟨j, lt, hj, -⟩ | ⟨j, -, hj⟩
  · obtain rfl : j = 0 := by omega
    simp [ignoring] at hj
  · obtain rfl : j = 0 := by omega
    simp [ignoring] at hj
  · rcases j with _ | _ | j <;> simp [ignoring] at hj

/-- The server validates the new path but keeps sending to the old address. -/
def staying : Trace :=
  [.received oldPath 0 [.ping], .received newPath 1 [.ping], .validationStarted newPath,
    .sent oldPath [1] [.ping]]

/-- RFC 9000 9.3: "it MUST send subsequent packets to the new peer address":
sending the next non-probing packet to the old address breaks the rule. -/
theorem stay_on_old_address_fails : ¬ MigrationResponseOk ignoringCurrent staying := by
  intro h
  obtain ⟨-, send⟩ := h 1 newPath 1 [.ping] rfl
    (by simp [newPath, ignoringCurrent, clientNew, clientOld]) (fun hp => hp .ping (by simp))
  have := send 3 oldPath [1] [.ping] (by omega) rfl (fun hp => hp .ping (by simp)) rfl (by
    intro m q pn fs lo hi hm
    obtain rfl : m = 2 := by omega
    simp [staying] at hm)
  simp [oldPath, newPath, clientOld, clientNew] at this

end QuicSpec.MigrationSatisfiable

end

section

namespace QuicSpec
/-- A request to send an empty UDP datagram with the given fragment policy. -/
def requestNoFragmentEx (ipv6 : Bool) (mode : StackBoundary.DfMode) : StackBoundary.IpSend :=
  { ipv6 := ipv6, source := [], destination := [], protocol := 17, tos := 0,
    hopLimit := none, dfMode := mode, options := [], payload := [] }

end QuicSpec

end

section

/-!
# The QUIC rules can be met, and not by doing nothing

One connection that does real work, checked against the rules of `rfc/quic`
at once (`satisfiable`):

* a client sends a 1-RTT packet with a request on stream 0 ("GET", with the
  FIN) and the PATH_RESPONSE that answers the server's PATH_CHALLENGE; its
  payload meets every sender rule (`PayloadSendOk`), and the server accepts
  it with no MUST rule broken (`PayloadAcceptAllowed`);
* the client's PATH_RESPONSE is the response RFC 9000 19.17 requires
  (`FrameResponsesOk`);
* the server sends HANDSHAKE_DONE in its first 1-RTT packet
  (`Connection.HandshakeDoneSent`) and the client acknowledges in time
  (`Connection.AckSentInTime`, `Connection.AckResponseOk`);
* the stream's sending part goes from "Ready" to "Data Recvd" and its
  receiving part from "Recv" to "Data Read", and the bytes are delivered in
  order (`Streams.OrderedDelivery`, `Streams.DeliveryAvailable`,
  `Streams.OutOfOrderBuffered`);
* the server validates the client's new path with an expanded challenge
  (`PathMtuRevalidated`);
* the client's congestion controller grows on the acknowledgment and takes
  an RTT sample (`Recovery.ControllerStep`, `Recovery.RttSampleOk`);
* after a PTO the sender probes (`Recovery.ProbeOk`);
* the client closes: it enters the closing state, sends only
  CONNECTION_CLOSE, and its state is discarded (`Connection.CloseStep`,
  `Connection.ClosingSendOk`).

Where the RFC says an endpoint MUST act, doing nothing breaks the rule
(`do_nothing_fails`): not answering a PATH_CHALLENGE, never sending
HANDSHAKE_DONE, never acknowledging, never delivering received stream bytes,
not sending the second, expanded path validation, and not probing when the
PTO expires.
-/

namespace QuicSpec.Satisfiable

open QuicSpec QuicSpec.WireProofs

/-! ## The client's 1-RTT packet -/

/-- The PATH_CHALLENGE data the server sent on the client's path. -/
def challenge : Bytes := [7, 1, 2, 3, 4, 5, 6, 0]

/-- "GET". -/
def request : Bytes := [0x47, 0x45, 0x54]

/-- The client's frames: the request on stream 0 with the FIN, and the
response to the server's challenge. -/
def clientFrames : List Frame := [.stream 0 0 request true, .pathResponse challenge]

/-- The payload bytes the client writes for them. -/
def clientPayload : Bytes := clientFrames.flatMap frameBytes

/-- What the client knows when it writes the packet: a confirmed 1-RTT
connection whose peer allows 100 streams and 1000 bytes of credit. -/
def clientCtx : SendCtx where
  role := .client
  pt := .oneRtt
  handshakeComplete := True
  requiresZeroLenDcid := False
  peerCidZeroLen := False
  packetDcidSeq := some 0
  peerStreamLimit := fun _ => 100
  peerMaxData := 1000
  peerMaxStreamData := fun _ => 1000
  peerStreamOpened := fun _ => False
  peerActiveCidLimit := 2
  received := fun _ _ => False
  ecnReceived := fun _ => ⟨0, 0, 0⟩
  ecnAccessible := false
  measuredAckDelay := fun _ _ => 0
  ackDelayExponent := 3
  maxAckDelayMicros := 25000
  recvPhase := fun _ => .recv
  dataBlockedAt := none
  streamBlockedAt := fun _ => none
  closeFrameType := none
  largestPeerCidSeq := 0
  path := 0
  challengeSource := fun _ => [9, 9, 9, 9, 9, 9, 9, 9]
  confirmed := True
  appClose := False
  cryptoStream := fun _ => []
  cidSource := fun _ => [1, 2, 3, 4]
  resetTokenSource := fun _ _ => List.replicate 16 5

/-- The client's sending state: nothing sent on any stream yet, and the
server's PATH_CHALLENGE, received on path 0, waiting for its response. -/
def clientSend : SendState where
  streamPhase := fun _ => .ready
  sentHighest := fun _ => 0
  streamSent := fun _ _ => none
  connSent := 0
  finalSent := fun _ => none
  resetSent := fun _ => none
  cidsIssued := []
  lastCidSeq := 0
  ownActiveSeqs := []
  rptSent := 0
  challengesSent := 0
  challengesToAnswer := [(0, challenge)]

theorem sum_zero (n : Nat) : ((List.range n).map fun (_ : Nat) => (0 : Nat)).sum = 0 := by
  simp

theorem client_fields : ∀ f ∈ clientFrames, FieldsOk f := by
  intro f mem
  simp only [clientFrames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp [FieldsOk, request, varintMax, Wire.Varint.max]
  · simp [FieldsOk, challenge]

/-- RFC 9000 2.2, 3.1, 4.1, 4.5, 8.2.2, 12.4, 19.8 and 19.18: the client's
payload meets every rule on sending it. -/
theorem client_sends : PayloadSendOk clientCtx clientSend clientFrames clientPayload := by
  refine ⟨?_, ?_, by simp [clientFrames], ?_, frames_enc_exists client_fields⟩
  · refine ⟨by simp [clientCtx, varintMax, Wire.Varint.max], fun _ => by
      simp [clientCtx, varintMax, Wire.Varint.max], fun _ => by simp [clientCtx], by simp [clientCtx]⟩
  · refine ⟨?_, fun _ => by simp [clientSend], fun _ _ => rfl, by simp [clientSend]⟩
    simp only [clientSend]
    exact (sum_zero _).symm
  · refine .cons ?_ (.cons ?_ .nil)
    · refine ⟨by simp [Frame.PermittedIn, Frame.pkts, clientCtx], ?_, ?_⟩
      · intro s hs
        simp only [Frame.streamId?, Option.some.injEq] at hs
        subst hs
        refine ⟨fun _ => by decide, fun h => by simp [clientCtx, streamInitiator] at h,
          fun _ => ⟨by simp [RecvOnly, streamDir], by simp [clientSend], by simp [clientSend]⟩,
          fun h => h.elim⟩
      · simp only
        refine ⟨by simp [clientSend], by simp [clientSend], by
          simp [request, varintMax, Wire.Varint.max], by simp [clientCtx, request], ?_,
          by simp [clientSend], fun _ => by simp [clientSend]⟩
        simp [SendState.advance, clientSend, clientCtx, request]
    · refine ⟨by simp [Frame.PermittedIn, Frame.pkts, clientCtx], fun s hs => by simp [Frame.streamId?] at hs, ?_⟩
      simp [SendState.advance, clientSend, clientCtx]

/-! ## The server accepts it -/

/-- The packet the payload arrives in: 1-RTT, sent to the connection ID with
sequence number 0, first key generation. -/
def serverPacket : PacketCtx := ⟨.oneRtt, some 0, 0⟩

/-- The server's receive state: it offered 100 streams and 1000 bytes of
credit, has received nothing on any stream, and sent `challenge`. -/
def serverRecv : RecvState where
  role := .server
  localCreated := fun _ => False
  peerCreated := fun _ => False
  peerStreamLimit := fun _ => 100
  maxDataSent := 1000
  maxStreamDataSent := fun _ => 1000
  highestRecv := fun _ => 0
  streamRecv := fun _ _ => none
  connRecv := 0
  finalSize := fun _ => none
  sendsZeroLenDcid := False
  ownCidZeroLen := False
  largestCidSeqSent := 0
  peerCids := []
  largestRetirePriorTo := 0
  activePeerSeqs := [0]
  retiredPeerSeqs := []
  activeCidLimit := 2
  pendingRetire := 0
  retireTrackLimit := 4
  challengesSent := [challenge]
  sentPns := fun _ _ => False
  sentGen := fun _ => none
  cryptoRecv := fun _ _ => none
  ackedPns := fun _ _ => False
  newTokens := []
  maxDataRecv := 1000
  maxStreamDataRecv := fun _ => 1000
  maxStreamsRecv := fun _ => 100
  sendPhase := fun _ => .ready
  sentHighest := fun _ => 0
  handshakeConfirmed := true
  connectionClosed := false
  zeroRttLimits := none

theorem server_recv_ok : RecvStateOk serverRecv := by
  refine ⟨by simp [serverRecv, varintMax, Wire.Varint.max], fun _ => by
    simp [serverRecv, varintMax, Wire.Varint.max], fun _ => by simp [serverRecv], ?_,
    fun _ => by simp [serverRecv], fun _ _ => rfl, fun _ _ _ => rfl, by simp [serverRecv],
    by simp [serverRecv], by simp [serverRecv]⟩
  simp only [serverRecv]
  exact (sum_zero _).symm

theorem no_stream_violation {e : TransportError} :
    ¬ FrameViolation serverPacket serverRecv (.stream 0 0 request true) e .must := by
  intro h
  cases h <;> simp_all [serverPacket, serverRecv, request, Frame.PermittedIn, Frame.pkts,
    LocalUncreated, SendOnly, streamInitiator, streamDir, OverLimit, streamIndex, Frame.streamId?,
    varintMax, Wire.Varint.max]

theorem no_response_violation {st : RecvState} {e : TransportError} :
    ¬ FrameViolation serverPacket st (.pathResponse challenge) e .must := by
  intro h
  cases h
  all_goals simp_all [serverPacket, Frame.PermittedIn, Frame.pkts, Frame.streamId?]

/-- RFC 9000 12.4 and 19: the server reads the client's payload as the
client's frames, and no MUST rule of a receiver is broken by them. -/
theorem server_accepts : PayloadAcceptAllowed serverPacket serverRecv clientPayload clientFrames := by
  have enc := frames_enc_exists client_fields
  refine ⟨server_recv_ok, ?_, _, frames_parse enc, by simp [clientFrames], ?_⟩
  · intro h
    have := (frames_empty enc).mpr h
    simp [clientFrames] at this
  · intro e h
    simp only [clientFrames, List.map_cons, List.map_nil] at h
    cases h with
    | head v => exact no_stream_violation v
    | tail rest =>
      cases rest with
      | head v => exact no_response_violation v
      | tail rest => cases rest

/-! ## The client answers the server's PATH_CHALLENGE -/

/-- The client's receive state when the server's PATH_CHALLENGE arrives. -/
def clientRecv : RecvState := { serverRecv with role := .client, challengesSent := [] }

/-- RFC 9000 19.17: "The recipient of this frame MUST generate a
PATH_RESPONSE frame ... containing the same Data value": the client's
packet carries it. -/
theorem client_responds :
    FrameResponsesOk clientRecv (.pathChallenge challenge) clientFrames := by
  refine ⟨fun f due => ?_, fun s r h => by cases h⟩
  cases due
  simp [clientFrames]

/-! ## HANDSHAKE_DONE and acknowledgments -/

/-- The server's first 1-RTT packet after its handshake completes: it
carries HANDSHAKE_DONE, and the client acknowledges it. -/
def serverOneRtt : List Connection.OneRttSent := [⟨[.handshakeDone, .ping], true, false⟩]

/-- RFC 9001 4.1.2, RFC 9000 13.3: the server sends HANDSHAKE_DONE as soon
as its handshake is complete; it is acknowledged, so nothing is resent. -/
theorem server_handshake_done : Connection.HandshakeDoneSent .server true serverOneRtt := by
  intro _
  refine ⟨⟨_, _, rfl, by simp⟩, fun i p hp _ lost _ => ?_⟩
  match i, hp with
  | 0, hp =>
    simp only [serverOneRtt, List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    simp at lost

/-- RFC 9000 13.2.1: the client acknowledges the server's ack-eliciting
1-RTT packet, processed at 10 ms, at 20 ms, within its max_ack_delay of
25 ms, in a single ACK-only packet. -/
theorem client_acks :
    Connection.AckSentInTime .oneRtt 25 10 (some 20) ∧
      Connection.AckResponseOk true [[.ack 0 0 0 [] none]] := by
  refine ⟨⟨20, rfl, by simp [Connection.ackDeadline]; norm_num⟩, fun _ => by simp, fun h => by cases h⟩

/-! ## Delivery on stream 0 -/

/-- The bytes of stream 0 the server received, by offset. -/
def streamBytes (i : Nat) : Option UInt8 := request[i]?

/-- RFC 9000 2.2: the server delivers "GET" in order, can deliver every
byte it has without a gap, and kept the bytes it has not delivered. -/
theorem server_delivers :
    Streams.OrderedDelivery streamBytes request ∧
      Streams.DeliveryAvailable streamBytes (fun n => n ≤ request.length) ∧
      Streams.OutOfOrderBuffered 1000 streamBytes streamBytes 0 := by
  refine ⟨fun i h => by simp [streamBytes], fun n gapless => ?_, fun _ _ h _ _ => h⟩
  by_contra big
  have := gapless 3 (by simp [request] at big; omega)
  simp [streamBytes, request] at this

/-! ## Path validation on the client's new address -/

/-- The server's history on the client's new path: 400 bytes arrive, it
sends a PATH_CHALLENGE in a 1200-byte datagram (which the anti-amplification
limit allows), and the PATH_RESPONSE arrives. -/
def newPath : List PathValidationEvent :=
  [.received 400 [], .sent ⟨true, [challenge], 1200, True⟩, .received 60 [challenge]]

/-- RFC 9000 8.2.1, 8.2.3: the server meets the path validation rules on the
new path, and the path and its MTU are validated. -/
theorem server_validates :
    PathMtuRevalidated false newPath ∧
      (pathValidationState false newPath).addressValidated = true ∧
      (pathValidationState false newPath).mtuValidated = true := by
  refine ⟨⟨fun i d hd => ?_, fun i hi need _ => ?_⟩, by decide, by decide⟩
  · match i, hd with
    | 1, hd =>
      simp only [newPath, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, PathValidationEvent.sent.injEq] at hd
      subst hd
      refine ⟨by simp [challenge], by simp [challenge], ?_⟩
      unfold PathValidationState.CanExpand
      simp only [true_iff]
      decide
    | 0, hd => simp [newPath] at hd
    | 2, hd => simp [newPath] at hd
    | n + 3, hd => simp [newPath] at hd
  · exfalso
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [newPath] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> revert need <;> decide

/-! ## Recovery -/

/-- RFC 9002 5.1 and 7.3.1: the client's acknowledgment of a 1200-byte
packet newly acknowledges an ack-eliciting packet, so it takes an RTT
sample, and the window, in slow start, grows by the bytes acknowledged. -/
theorem client_recovery :
    Recovery.RttSampleOk true true ∧
      Recovery.ControllerStep 1200 2400 30 (Recovery.Controller.initial 12000) (.acked 1 1200 false)
        { congestionWindow := 13200, ssthresh := none, recoveryStart := none } := by
  refine ⟨fun _ => rfl, ?_⟩
  exact .ackSlowStart (by simp [Recovery.Controller.InRecovery, Recovery.Controller.initial])
    (by simp [Recovery.Controller.EndsRecovery, Recovery.Controller.initial])
    (by simp [Recovery.Controller.SlowStart, Recovery.Controller.initial])

/-- RFC 9002 6.2.4: when the PTO for the application data space expires, the
sender sends an ack-eliciting probe in that space. -/
theorem client_probes : Recovery.ProbeOk .appData [⟨.appData, true, false⟩] false :=
  ⟨by simp, .inl ⟨⟨.appData, true, false⟩, by simp, rfl⟩⟩

/-! ## The close -/

/-- RFC 9000 10.2, 10.2.1: the client sends CONNECTION_CLOSE and enters the
closing state, sends nothing but CONNECTION_CLOSE there, and its state is
then discarded. -/
theorem client_closes :
    Connection.CloseStep .open (.sent [.connectionCloseApp 0 []]) .closing ∧
      Connection.ClosingSendOk .closing [.connectionCloseApp 0 []] false 0 0 ∧
      Connection.CloseStep .closing .periodEnds .discarded :=
  ⟨.sendClose ⟨.connectionCloseApp 0 [], by simp, trivial⟩, ⟨by simp, by simp⟩, .endClosing⟩

/-! ## All at once -/

/-- The rules of `rfc/quic`, met at once by one connection that sends,
accepts, answers, acknowledges, delivers, validates, recovers and closes. -/
theorem satisfiable :
    PayloadSendOk clientCtx clientSend clientFrames clientPayload ∧
    PayloadAcceptAllowed serverPacket serverRecv clientPayload clientFrames ∧
    FrameResponsesOk clientRecv (.pathChallenge challenge) clientFrames ∧
    Connection.HandshakeDoneSent .server true serverOneRtt ∧
    Connection.AckSentInTime .oneRtt 25 10 (some 20) ∧
    Connection.AckResponseOk true [[.ack 0 0 0 [] none]] ∧
    Machines.Run Streams.SendStep Machines.SendPart.exampleStates Machines.SendPart.exampleEvents ∧
    Machines.Run Streams.RecvStep Machines.RecvPart.exampleStates Machines.RecvPart.exampleEvents ∧
    Streams.OrderedDelivery streamBytes request ∧
    Streams.DeliveryAvailable streamBytes (fun n => n ≤ request.length) ∧
    Streams.OutOfOrderBuffered 1000 streamBytes streamBytes 0 ∧
    PathMtuRevalidated false newPath ∧
    Recovery.RttSampleOk true true ∧
    Recovery.ControllerStep 1200 2400 30 (Recovery.Controller.initial 12000) (.acked 1 1200 false)
      { congestionWindow := 13200, ssthresh := none, recoveryStart := none } ∧
    Recovery.ProbeOk .appData [⟨.appData, true, false⟩] false ∧
    Connection.CloseStep .open (.sent [.connectionCloseApp 0 []]) .closing ∧
    Connection.ClosingSendOk .closing [.connectionCloseApp 0 []] false 0 0 ∧
    Connection.CloseStep .closing .periodEnds .discarded :=
  ⟨client_sends, server_accepts, client_responds, server_handshake_done, client_acks.1,
    client_acks.2, Machines.SendPart.example_run, Machines.RecvPart.example_run,
    server_delivers.1, server_delivers.2.1, server_delivers.2.2, server_validates.1,
    client_recovery.1, client_recovery.2, client_probes, client_closes.1, client_closes.2.1,
    client_closes.2.2⟩

/-! ## Doing nothing breaks the MUST-act rules -/

/-- A small challenge whose response validated the address, after which the
endpoint sends nothing more on the path. -/
def smallOnly : List PathValidationEvent :=
  [.received 40 [], .sent ⟨true, [challenge], 100, False⟩, .received 100 [challenge]]

/-! ## Transport parameters, keys, idleness and recovery of the same connection -/

/-- The client's first Source Connection ID. -/
def clientScid : Bytes := [0xc1, 0x1e, 0x47, 0x01]

/-- The client's transport parameters: initial_source_connection_id and
initial_max_data of 1000 (the varint 0x43e8). -/
def clientParams : Connection.ParameterList :=
  [(Connection.initialSourceConnectionId, clientScid), (Connection.initialMaxData, [0x43, 0xe8])]

/-- What the server saw in the handshake: the client's first Source
Connection ID, and no Retry. -/
def serverIds : Connection.HandshakeIds := ⟨clientScid, [8, 3, 9, 4, 0xc8, 0xf0, 0x3e, 0x51], none⟩

theorem client_params_valid : ∀ p ∈ clientParams, ¬ Connection.InvalidValue p.1 p.2 := by
  intro p mem
  simp only [clientParams, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp [Connection.InvalidValue, Connection.IntegerParameterId, clientScid,
      Connection.initialSourceConnectionId, Connection.maxIdleTimeout, Connection.maxUdpPayloadSize,
      Connection.initialMaxData, Connection.initialMaxStreamDataBidiLocal,
      Connection.initialMaxStreamDataBidiRemote, Connection.initialMaxStreamDataUni,
      Connection.initialMaxStreamsBidi, Connection.initialMaxStreamsUni, Connection.ackDelayExponent,
      Connection.maxAckDelay, Connection.activeConnectionIdLimit, Connection.statelessResetToken,
      Connection.disableActiveMigration, Connection.preferredAddress,
      Connection.originalDestinationConnectionId, Connection.retrySourceConnectionId]
  · have v : IntegerValue 1000 [0x43, 0xe8] := ⟨1, by decide⟩
    simp only [Connection.InvalidValue, Connection.IntegerParameterId, not_or, not_and, not_exists]
    refine ⟨fun _ h => h 1000 v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Connection.statelessResetToken, Connection.initialMaxData, Connection.maxUdpPayloadSize,
        Connection.ackDelayExponent, Connection.maxAckDelay, Connection.disableActiveMigration,
        Connection.activeConnectionIdLimit, Connection.initialMaxStreamsBidi,
        Connection.initialMaxStreamsUni, Connection.preferredAddress,
        Connection.originalDestinationConnectionId, Connection.initialSourceConnectionId,
        Connection.retrySourceConnectionId]

/-- RFC 9000 7.3, 7.4, 18.2: the client's parameters meet the sender rules,
and the server, finding no error, does not close. -/
theorem params_exchanged :
    Connection.ParametersSendOk .client false clientScid clientParams ∧
      Connection.ParametersOutcomeOk .server serverIds clientParams none := by
  constructor
  · refine ⟨by decide, client_params_valid, ?_, ?_, rfl⟩
    · intro _ p mem
      simp only [clientParams, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp [Connection.ServerOnly, Connection.initialSourceConnectionId, Connection.initialMaxData,
          Connection.originalDestinationConnectionId, Connection.preferredAddress,
          Connection.retrySourceConnectionId, Connection.statelessResetToken]
    · intro h
      exact absurd h (by decide)
  · intro codes h
    cases h with
    | invalid mem inv => exact client_params_valid _ mem inv
    | serverOnly _ mem so =>
      simp only [clientParams, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp [Connection.ServerOnly, Connection.initialSourceConnectionId, Connection.initialMaxData,
          Connection.originalDestinationConnectionId, Connection.preferredAddress,
          Connection.retrySourceConnectionId, Connection.statelessResetToken] at so
    | noInitialScid h => cases h
    | noOriginalDcid r => cases r
    | noRetryScid r => cases r
    | unexpectedRetryScid r => cases r
    | initialScidMismatch h ne =>
      simp only [clientParams, parameterValue, serverIds] at h ne
      cases h
      exact ne rfl
    | originalDcidMismatch r => cases r
    | retryScidMismatch r => cases r

/-- RFC 9002 5.3: the client's first RTT sample is 30 ms; its second, 40 ms
with an acknowledgment delay of 5 ms, after confirmation. -/
def firstEstimate : Recovery.RttEstimator := ⟨30, 30, 15⟩
def secondEstimate : Recovery.RttEstimator := ⟨30, 245 / 8, 395 / 32⟩

/-- The recovery rules of RFC 9002 on the client's samples, loss detection,
congestion window, timers and key discard, met by real values: the first
sample sets the estimator; the second is smoothed with the acknowledgment
delay subtracted (adjusted 35 ms); a packet three below the largest
acknowledged is declared lost; the PTO period is above the timer
granularity; a 1200-byte packet fits the window; discarding the Initial keys
removes their bytes in flight. -/
theorem client_recovery_more :
    Recovery.RttUpdateOk true true (Recovery.initialEstimator 333) 30 0 firstEstimate ∧
    Recovery.RttUpdateOk false true firstEstimate 40 5 secondEstimate ∧
    Recovery.AckDelayUsedOk true false 5 25 5 ∧
    Recovery.TimeThresholdOk 1 (9 / 8 * 30) ∧
    Recovery.LossDeclarationOk 3 (9 / 8 * 30) 100 4 false false ⟨1, 10, true, true, 1200⟩ true ∧
    Recovery.PtoPeriodOk 1 (Recovery.ptoPeriod 1 25 secondEstimate .appData 0) ∧
    Recovery.CongestionSendOk 1200 13200 1200 .window ∧
    Recovery.KeyDiscardOk 2400 1200 [⟨0, 0, true, true, 1200⟩] [] ∧
    Recovery.ProbeDatagramsOk 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨rfl, by simp⟩, ?_⟩
  · simp [Recovery.MinRttAfterSample, firstEstimate]
  · intro _
    norm_num [firstEstimate]
  · intro h
    exact absurd h (by decide)
  · norm_num [Recovery.MinRttAfterSample, firstEstimate, secondEstimate]
  · intro h
    exact absurd h (by decide)
  · intro _
    left
    refine ⟨?_, .inl ?_⟩ <;> norm_num [Recovery.adjustedRtt, firstEstimate, secondEstimate]
  · intro _
    left
    norm_num
  · intro h
    exact absurd h (by decide)
  · norm_num [Recovery.TimeThresholdOk]
  · intro _
    left
    exact ⟨rfl, rfl, by decide, .inl (by decide)⟩
  · norm_num [Recovery.PtoPeriodOk, Recovery.ptoPeriod, secondEstimate]
  · simp [Recovery.CongestionSendOk]
  · simp [Recovery.ProbeDatagramsOk]

/-- RFC 9000 7.5, 10.1, 10.2.2; RFC 9001 4.9: the connection's CRYPTO buffer,
idle timeout, key discard and close response. -/
theorem client_connection :
    Connection.CryptoBufferOk 4096 ∧
    Connection.IdlePeriodOk (Connection.effectiveIdleTimeout 30000 10000) 100 (some 10000) ∧
    Connection.KeysDiscardedOk .client true false true false false ∧
    Connection.CloseResponseOk [[.connectionCloseQuic 0 0 []]] := by
  refine ⟨by simp [Connection.CryptoBufferOk], ?_, ⟨fun _ _ => rfl, fun h => absurd h (by decide),
    fun _ => rfl⟩, ⟨by simp, ?_⟩⟩
  · simp only [Connection.IdlePeriodOk, Connection.effectiveIdleTimeout]
    norm_num
  · intro fs mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    exact ⟨_, List.mem_singleton_self _, trivial⟩

end QuicSpec.Satisfiable

end

section

/-!
# The PTO timer, persistent congestion, bursts and the spin bit

Rules of `rfc/quic` that `QuicSatisfiable` does not reach, each met by a
concrete endpoint that does the work, and, where the RFC says the endpoint
MUST act, broken by doing nothing:

* RFC 9002 6.2.1, 6.2.2.1: a client in the handshake with an Initial in
  flight arms its PTO timer for the Initial space at the time the RFC gives
  (`pto_satisfiable`); a client that leaves the timer unset breaks the rule
  (`pto_unset_fails`, 6.2.2.1: the client MUST set the timer if it has not
  received an acknowledgment for any of its Handshake packets and the
  handshake is not confirmed).
* RFC 9002 7.6.2: two ack-eliciting packets lost 1 s apart with nothing
  acknowledged between them, after a first RTT sample, establish persistent
  congestion with a 300 ms duration (`persistent_satisfiable`); the
  controller then drops to the minimum window (`persistent_step`), and has
  no such step when persistent congestion is not established
  (`persistent_needs_establishing`). The response rule is met by that
  controller (`persistent_response_satisfiable`) and broken by keeping the
  window (`persistent_unreduced_fails`).
* RFC 9002 7 and RFC 9000 13.3: the controller of RFC 9002 meets the
  controller choice rule (`newreno_choice`); a controller that ignores a loss
  does not (`ignoring_choice_fails`).
* RFC 9002 7.7: an unpaced burst within the initial window
  (`burst_satisfiable`), and an unpaced burst above it breaks the rule
  (`burst_fails`).
* RFC 9000 17.4: a client with the spin bit enabled sends the inverse of the
  spin bit of the server's latest packet (`spin_satisfiable`); sending the
  other value breaks the rule (`spin_wrong_fails`).
-/

namespace QuicSpec.RecoverySatisfiable

open QuicSpec QuicSpec.Recovery

/-! ## The PTO timer -/

/-- A client during the handshake: an ack-eliciting Initial sent at 100 ms is
in flight, no Handshake packet is acknowledged, nothing is confirmed, no loss
timer is set. -/
def handshakeClient : PtoState where
  lastAckElicitingSent := fun sp => if sp = .initial then some 100 else none
  ackElicitingInFlight := fun sp => decide (sp = .initial)
  confirmed := false
  lossTimerSet := false
  amplificationBlocked := false
  handshakeAcked := false
  role := .client

/-- The PTO period of each space: 300 ms. -/
def period (_ : Space) : Rat := 300

/-- RFC 9002 6.2.1: the timer is set for the Initial space, one PTO after the
last ack-eliciting Initial was sent. -/
theorem pto_satisfiable :
    PtoTimerOk handshakeClient period (some (.initial, 400)) ∧
      PtoTimerValue handshakeClient period 150 (some (.initial, 400)) := by
  refine ⟨⟨fun h => by simp [handshakeClient] at h, fun t h => by simp at h,
    fun h => by simp [handshakeClient] at h, fun _ _ _ _ => rfl, ?_⟩, ?_⟩
  · intro sp t h _ sp' _ _ last hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [handshakeClient] at hl
    split at hl
    · simp only [Option.some.injEq] at hl
      subst hl
      simp [period]; norm_num
    · cases hl
  · intro sp t h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨by simp [handshakeClient], 100, by simp [handshakeClient], by simp [period]; norm_num⟩

/-- RFC 9002 6.2.2.1: such a client must arm its PTO timer; leaving it unset
breaks the rule. -/
theorem pto_unset_fails : ¬ PtoTimerOk handshakeClient period none :=
  fun h => by simpa using h.2.2.2.1 rfl rfl rfl rfl

/-! ## Persistent congestion -/

/-- RFC 9002 7.6.2: the first and last lost packets, sent at 1000 ms and
2000 ms, both ack-eliciting. -/
def firstLost : SentRecord := ⟨10, 1000, true, true, 1200⟩
def lastLost : SentRecord := ⟨20, 2000, true, true, 1200⟩

/-- RFC 9002 7.6.2: with a persistent congestion duration of 300 ms, a first
RTT sample at 50 ms, and only packets sent before 1000 ms or after 2000 ms
acknowledged, the sender establishes persistent congestion. -/
theorem persistent_satisfiable : PersistentCongestion 300 (some 50) [900, 2100] firstLost lastLost := by
  refine ⟨rfl, rfl, ?_, by simp [firstLost, lastLost]; norm_num, 50, rfl, by simp [firstLost]; norm_num⟩
  intro t m ⟨lo, hi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · simp [firstLost] at lo; norm_num at lo
  · simp [lastLost] at hi; norm_num at hi

/-- The acknowledgment of 7.6.2 declared both packets lost. -/
def lostPackets : List SentRecord := [firstLost, lastLost]

/-- RFC 9002 7.6.2: "When persistent congestion is declared, the sender's
congestion window MUST be reduced to the minimum congestion window": the
declaration above takes a 30000-byte window to the 2400-byte minimum, and the
step leaves no other window. -/
theorem persistent_step :
    ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
        (.persistentCongestion 300 (some 50) [900, 2100] lostPackets) ⟨2400, some 15000, none⟩ ∧
      ∀ d, ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
          (.persistentCongestion 300 (some 50) [900, 2100] lostPackets) d →
        d.congestionWindow = 2400 := by
  refine ⟨.persistent ⟨firstLost, by simp [lostPackets], lastLost, by simp [lostPackets],
    persistent_satisfiable⟩, fun d h => ?_⟩
  cases h
  rfl

/-- RFC 9002 7.6.2: persistent congestion is declared only when it is
established: when the acknowledgment declared only the later packet lost,
no pair of lost packets spans the duration, and the controller has no
persistent congestion step. -/
theorem persistent_needs_establishing (d : Controller) :
    ¬ ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
        (.persistentCongestion 300 (some 50) [900, 2100] [lastLost]) d := by
  intro h
  cases h with
  | persistent established =>
    obtain ⟨f, hf, l, hl, pc⟩ := established
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hl
    subst hf hl
    have := pc.2.2.2.1
    simp [lastLost] at this
    norm_num at this

/-- An RTT estimator whose 7.6.1 persistent congestion duration, with
kGranularity 1 ms, max_ack_delay 10 ms and the RECOMMENDED
kPersistentCongestionThreshold of 3, is the 300 ms above:
(50 + max(4*10, 1) + 10) * 3. -/
def estimator : RttEstimator := ⟨10, 50, 10⟩

theorem estimator_duration : persistentCongestionDuration 1 10 estimator 3 = 300 := by
  simp [persistentCongestionDuration, estimator]
  norm_num

/-- RFC 9002 7.6.2: the controller that took the step above meets the
response rule. -/
theorem persistent_response_satisfiable :
    PersistentCongestionResponseOk 2400 1 10 estimator 3 (some 50) [900, 2100] lostPackets
      ⟨2400, some 15000, none⟩ :=
  fun _ => rfl

/-- RFC 9002 7.6.2: "the sender's congestion window MUST be reduced to the
minimum congestion window": a sender that keeps its 30000-byte window after
the declaration breaks the rule. -/
theorem persistent_unreduced_fails :
    ¬ PersistentCongestionResponseOk 2400 1 10 estimator 3 (some 50) [900, 2100] lostPackets
      ⟨30000, some 15000, none⟩ := by
  intro h
  have := h (by
    rw [estimator_duration]
    exact ⟨firstLost, by simp [lostPackets], lastLost, by simp [lostPackets],
      persistent_satisfiable⟩)
  simp at this

/-! ## The choice of controller -/

/-- RFC 9002 7: a sender whose controller is the one of this document meets
the rule. -/
theorem newreno_choice : ControllerChoiceOk 1200 2400 (ControllerStep 1200 2400) id False :=
  .inl fun _ _ _ _ h => h

/-- A controller that ignores every event: its window never moves. -/
def ignoring (_ : Rat) (c : Controller) (_ : CongestionEvent) (d : Controller) : Prop := d = c

/-- RFC 9000 13.3: "Upon detecting losses, a sender MUST take appropriate
congestion control action": a controller that ignores a loss is not the
controller of RFC 9002 (7.3.1: "The sender MUST exit slow start and enter a
recovery period when a packet is lost"), so without another conforming
controller the sender breaks the rule. -/
theorem ignoring_choice_fails :
    ¬ ControllerChoiceOk 1200 2400 ignoring id False := by
  rintro (h | h)
  · have step := h 5 (Controller.initial 12000) (.lost 4) (Controller.initial 12000) rfl
    cases step with
    | lossInRecovery inRecovery =>
      obtain ⟨s, hs, _⟩ := inRecovery
      simp [Controller.initial] at hs
  · exact h
/-! ## Bursts -/

/-- RFC 9002 7.7: an unpaced burst of ten 1200-byte packets fits the initial
window of 12000 bytes. -/
theorem burst_satisfiable : BurstOk false 12000 12000 := .inr (le_refl _)

/-- RFC 9002 7.7: "Senders MUST either use pacing or limit such bursts": an
unpaced burst above the initial window breaks the rule. -/
theorem burst_fails : ¬ BurstOk false 12000 13200 := by
  rintro (h | h)
  · cases h
  · omega

/-! ## The spin bit -/

/-- 17.4: a client that has seen server packet 7 with the spin bit 1. -/
def spinEvents : List SpinEvent := [.recv 7 true]

def policy : SpinPolicy := ⟨15, 1, true, false, True⟩

/-- RFC 9000 17.4: a client with the spin bit enabled (selector 3, in the
enabled 15 of 16) sends the inverse of the value it last received: 0. -/
theorem spin_satisfiable : SpinBitOk .client true policy 3 spinEvents false :=
  ⟨⟨⟨by decide, by decide, trivial⟩, by decide, fun _ => ⟨rfl, rfl, by decide⟩⟩, fun _ => by decide⟩

/-- RFC 9000 17.4: "If the spin bit is enabled for the connection, the
endpoint ... sets the spin bit in the packet header to the currently stored
value when a 1-RTT packet is sent on that path": sending the other value
breaks the rule. -/
theorem spin_wrong_fails : ¬ SpinBitOk .client true policy 3 spinEvents true := by
  rintro ⟨-, h⟩
  have := h rfl
  revert this
  decide

end QuicSpec.RecoverySatisfiable

end

section

/-!
# Stateless Reset and Version Negotiation can be met, and bind

Two exchanges of `rfc/quic` that `QuicSatisfiable` does not reach, each
checked against the sender rules and the receiver rules:

* Stateless Reset (RFC 9000 10.3). A server that lost the state of a
  connection answers a client's 50-byte 1-RTT packet with a 40-byte
  Stateless Reset carrying the token the client holds
  (`reset_sent`: `StatelessResetSendOk`). The client receives it as a
  Stateless Reset (`reset_received`: `CoalescedRecvAllowed` with the
  `statelessReset` outcome), and that is the only outcome its rules allow:
  10.3.1 "the endpoint MUST enter the draining period and not send any
  further packets on this connection" (`reset_must_drain`). Doing nothing
  (discarding the datagram) is not allowed.
* Version Negotiation (RFC 9000 6, 17.2.1). A client that supports only
  QUIC version 2 opens a connection; the server, which supports only
  version 1, answers with a Version Negotiation packet listing version 1
  (`vn_sent`: `VnDatagramSendOk`). The client may abandon the attempt
  (`vn_abandon`), and must: it may neither discard the packet nor negotiate
  (`vn_must_abandon`, 6.2: "A client that supports only this version MUST
  abandon the current connection attempt").
-/

namespace QuicSpec.ResetVnSatisfiable

open QuicSpec QuicSpec.PacketWire QuicSpec.Satisfiable

/-! ## Stateless Reset -/

/-- The token the server issued with the client's connection ID to the
server (10.3), which the client holds for it. -/
def token : Bytes := List.replicate 16 0xa5

/-- The client's 1-RTT packet that triggers the reset: 50 bytes. -/
def trigger : Bytes := 0x41 :: List.replicate 49 0x33

/-- 10.3: the Stateless Reset: Header Form 0, Fixed Bit 1 (0x40), 23
unpredictable bytes, then the token; 40 bytes in all. -/
def reset : Bytes := 0x40 :: List.replicate 23 0x55 ++ token

/-- RFC 9000 10.3, 10.3.3: the server, with no state for the connection,
sends a Stateless Reset smaller than the trigger. -/
theorem reset_sent : StatelessResetSendOk True False trigger token reset :=
  ⟨trivial, ⟨by decide, by decide, by decide, by decide⟩, by decide, fun _ => by decide⟩

/-- The client's connection: its own connection ID `clientCid` (sequence 0)
and the server's, `[1, ..., 8]`, with the server's token; it is in the
handshake-confirmed 1-RTT phase and the reset arrives as datagram `w`. -/
def clientCid : Bytes := [21, 22, 23, 24, 25, 26, 27, 28]

def clientConn (w : Bytes) (processed : Prop) : RecvConn where
  role := .client
  cidLen := 8
  originalVersion := .v1
  negotiatedVersion := .v1
  originalDcid := [9, 9, 9, 9, 9, 9, 9, 9]
  retryScid := none
  sawServerInitialOrRetry := True
  datagramLen := w.length
  expected := fun _ => 1
  processed := fun _ n => n = 0
  dropBelow := fun _ => 0
  initialAbandoned := True
  helloBeforeRetry := none
  curGen := 0
  pnGen := fun _ => none
  peerUpdateUnacked := False
  firstInDatagram := True
  datagramProcessed := processed
  datagramTail := w.drop (w.length - 16)
  resetTokens := [token]
  peerScid := some [1, 2, 3, 4, 5, 6, 7, 8]
  pnsBeforeRetry := fun _ _ => False
  authFailures := 0
  smallRecv := false
  keysHeld := fun pt v g => pt = .oneRtt ∧ v = .v1 ∧ g ≤ 1
  oneRttKeysReady := True
  peerHandshakeConfirmed := True
  acknowledgedCurrentKeyPhase := False
  peerMayUpdate := True
  nextKeysDeferred := False
  localCids := [clientCid]
  activeIssuedCids := [clientCid]
  issuedCidSeqs := [(0, clientCid)]
  addrMatches := False

theorem clientConn_ok (w : Bytes) (processed : Prop) : RecvConnOk (clientConn w processed) := by
  refine ⟨by simp [clientConn], fun sp => by simp [clientConn, pnMax], fun sp => by simp [clientConn],
    fun _ => trivial, by simp [clientConn], fun h => h.elim, fun c m => m,
    fun c m => ⟨0, by simpa [clientConn] using m⟩, fun n d m h h' => ?_,
    fun _ => ⟨by simp [clientConn], fun _ _ => by simp [clientConn], fun h => by simp [clientConn] at h⟩,
    fun h => by simp [clientConn] at h⟩
  simp only [clientConn, List.mem_singleton, Prod.mk.injEq] at h h'
  rw [h.1, h'.1]

theorem reset_short : ¬ IsLong reset := by unfold IsLong byte0; decide

/-- 5.2: the bytes where a Destination Connection ID would be are none of the
client's connection IDs, so the reset is not a packet of the connection. -/
theorem reset_unmatched (processed : Prop) : ¬ DcidMatches (clientConn reset processed) reset := by
  rintro ⟨d, hd, m⟩
  rcases hd with ⟨long, -⟩ | ⟨-, -, rfl⟩
  · exact reset_short long
  · revert m
    simp only [clientConn]
    decide

/-- RFC 9000 10.3.1: the comparison is due and matches. -/
theorem reset_due (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) :
    MustTreatAsReset (clientConn reset False) gcm P suite hpKey aead reset :=
  ⟨trivial, fun h => h, ⟨by decide, by simp [clientConn]; decide⟩,
    fun ⟨nd, _⟩ => nd (.inl (reset_unmatched False))⟩

/-- RFC 9000 10.3.1: the client treats the datagram as a Stateless Reset. -/
theorem reset_allowed (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) :
    RecvAllowed (clientConn reset False) gcm P suite hpKey aead clientRecv none reset .statelessReset :=
  ⟨clientConn_ok _ _, server_recv_ok, rfl, fun h => absurd h (reset_unmatched False),
    (reset_due gcm P suite hpKey aead).2.2.1⟩

/-- RFC 9000 10.3.1: "If the last 16 bytes of the datagram are identical in
value to a stateless reset token, the endpoint MUST enter the draining
period and not send any further packets on this connection." No other
outcome is allowed: not discarding, buffering, accepting or closing. -/
theorem reset_must_drain (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys)
    (aead : AeadOpen) (o : Outcome) (h : o ≠ .statelessReset)
    (allowed : RecvAllowed (clientConn reset False) gcm P suite hpKey aead clientRecv none reset o) : False := by
  have due := reset_due gcm P suite hpKey aead
  have mdh : MustDiscardHeader (clientConn reset False) gcm reset := .inl (reset_unmatched False)
  obtain ⟨-, -, -, -, ok⟩ := allowed
  cases o with
  | statelessReset => exact h rfl
  | discard => exact ok.1 due
  | buffer => exact ok.1 mdh
  | accept p n fs => exact ok.1 mdh
  | close e =>
    obtain ⟨-, spec, -, exact⟩ := ok
    rcases exact with ⟨nr, -⟩ | ⟨nr, -⟩ | ⟨nm, -⟩ | ⟨nm, -⟩
    · exact nr due
    · exact nr due
    · exact nm mdh
    · exact nm mdh

/-- RFC 9000 12.2, 10.3.1: the whole datagram, with its one attempt. -/
theorem reset_received (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) :
    CoalescedRecvAllowed gcm P suite hpKey aead clientRecv reset
      [⟨clientConn reset False, none, .statelessReset⟩] := by
  refine ⟨[reset], reset, List.replicate 8 0x55, .packet (by decide) (.inl ⟨reset_short, rfl, rfl⟩) .empty,
    rfl, ⟨_, rfl, .inl (.inr ⟨reset_short, by decide, by decide⟩)⟩, ?_, ?_⟩
  · refine .cons ?_ (fun next rest h => by simp at h) .nil
    simp only [clientRecv, serverRecv, Bool.false_eq_true, ite_false]
    exact .inl (reset_allowed gcm P suite hpKey aead)
  · intro i a h
    match i, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨rfl, rfl, by simp [clientConn], ?_⟩
      simp [clientConn]

/-! ## Version Negotiation -/

/-- The Destination Connection ID of the client's first Initial. -/
def firstDcid : Bytes := List.replicate 8 9

/-- RFC 9000 17.2.1: Version 0, the client's Source Connection ID echoed as
Destination, its Destination Connection ID as Source, then version 1. -/
def vnPacket : Packet := .versionNegotiation 0 clientCid firstDcid [1]

def vnWire : Bytes :=
  [UInt8.ofNat (0x80 + 0)] ++ beBytes 4 0 ++ [UInt8.ofNat clientCid.length] ++ clientCid ++
    [UInt8.ofNat firstDcid.length] ++ firstDcid ++ [1].flatMap (beBytes 4)

theorem vn_image : PacketImage 0 vnPacket vnWire 0 :=
  ⟨by decide, by decide, by decide, by simp, rfl, rfl⟩

/-- The server has received the client's 1200-byte Initial (8.1) on an
unvalidated path. -/
def serverDg : DatagramSendCtx := ⟨.server, True, 1200, 0, false, 1200, False⟩

/-- RFC 9000 5.2.2, 6.1, 17.2.1, 12.2, 8.1: the server, which supports only
version 1, answers the client's version 2 Initial (Version 0x6b3343cf, in a
1200-byte datagram) with a Version Negotiation packet that lists version 1,
alone in its datagram and within the anti-amplification limit. -/
theorem vn_sent :
    VnDatagramSendOk serverDg (fun v => v = .v1) [.v1] Version.v2.wire 1200 firstDcid clientCid
      vnPacket vnWire := by
  refine ⟨rfl, ⟨by decide, ?_, le_refl _, rfl, rfl, ?_, ⟨1, by simp, .v1, rfl, rfl⟩⟩,
    fun v m => by simpa using m, ⟨fun v m => by simp at m; subst m; simp [Version.wire],
      fun v m => .inl ⟨.v1, by simp, by simpa [Version.wire] using m⟩⟩, vn_image, ?_⟩
  · rintro ⟨v, hv, sv⟩
    subst sv
    simp [Version.wire] at hv
  · intro x m
    simp only [List.mem_singleton] at m
    subst m
    exact .inl ⟨.v1, rfl, rfl⟩
  · refine ⟨by simp, by simp, fun _ _ _ => by simp, fun i h => by simp at h, ?_, fun h => by
      simp [serverDg] at h, fun _ ⟨p, m, init, _⟩ => ?_, fun _ => by
      simp only [serverDg]; decide, ?_, ?_, fun p m => by simp [SmallPacketOk, serverDg], fun h => h.elim⟩
    · intro p mp q mq
      simp only [List.mem_singleton] at mp mq
      subst mp mq
      rfl
    · simp only [List.mem_singleton] at m
      subst m
      simp [SentPacket.isInitial, vnPacket, Packet.packetType?] at init
    · rintro ⟨p, m, d, hd⟩
      simp only [List.mem_singleton] at m
      subst m
      simp at hd
    · rintro ⟨p, m, d, hd⟩
      simp only [List.mem_singleton] at m
      subst m
      simp at hd

/-- The client's receive rule for the packet: it supports only version 2,
it has processed nothing, its connection ID is `clientCid`, and it chose
`firstDcid`. -/
def vnRecv : VnOutcome → Prop :=
  VnRecvAllowed .client False .v2 (fun v => v = .v2) (fun d => d = clientCid) firstDcid vnWire

theorem vn_decode : VnDecode vnWire vnPacket :=
  ⟨by unfold IsLong byte0; decide, by decide, vn_image⟩

theorem vn_valid : ¬ VnMustDiscard False .v2 (fun d => d = clientCid) firstDcid vnPacket := by
  simp [VnMustDiscard, vnPacket, Version.wire]

/-- RFC 9000 6.2: the client abandons the connection attempt. -/
theorem vn_abandon : vnRecv .abandon :=
  ⟨rfl, vnPacket, vn_decode, vn_valid, fun ⟨v, hv, m⟩ => by
    subst hv
    simp [Version.wire] at m⟩

/-- RFC 9000 6.2: "A client that supports only this version of QUIC MUST
abandon the current connection attempt if it receives a Version Negotiation
packet, with the following two exceptions." It may not discard the packet, and has no
version to negotiate. -/
theorem vn_must_abandon : ¬ vnRecv .discard ∧ ¬ vnRecv .negotiate := by
  refine ⟨?_, fun ⟨_, p, dp, _, listed⟩ => ?_⟩
  rotate_left
  · obtain ⟨rfl, -⟩ := packetImage_unique dp.2.2 vn_decode.2.2
    obtain ⟨v, hv, m⟩ := listed
    subst hv
    simp [Version.wire] at m
  rintro (server | nodec | ⟨p, dp, must⟩)
  · cases server
  · exact nodec ⟨_, vn_decode⟩
  · obtain ⟨rfl, -⟩ := packetImage_unique dp.2.2 vn_decode.2.2
    exact vn_valid must

end QuicSpec.ResetVnSatisfiable

end

section

/-!
# Compatible version negotiation can be met, and binds

RFC 9368 and RFC 9369: a client that supports QUIC versions 1 and 2 starts
in version 1 and lists both in its Version Information; the server, which
has both fully deployed, negotiates version 2 (compatible with 1, RFC 9369
4) and sends its own Version Information with version 2 chosen. The whole
authenticated exchange meets `VersionInformationExchangeOk`
(`exchange_satisfiable`): the client's selection policy, both send
obligations, and both endpoints' validation of the other's parameter.

And the rules bind:

* `silent_client_fails`: RFC 9369 4, "Any QUIC endpoint that supports QUIC
  version 2 MUST send, process, and validate the version_information
  transport parameter": a client that supports version 2 and sends no
  Version Information breaks the exchange.
* `downgrade_detected`: RFC 9368 4: a server parameter whose Chosen Version
  is not the negotiated version is a violation; the client may not accept
  it, and must close with VERSION_NEGOTIATION_ERROR.
* `compatible_satisfiable`, `unconverted_must_abort`: the server's compatible
  negotiation (RFC 9368 2.3), and a server that cannot convert the first
  flight and does not abort breaks it.
* `incompatible_satisfiable`, `abort_with_listed_fails`: the client's
  incompatible negotiation (RFC 9368 2.1), and aborting while a supported
  version is listed breaks it.
-/

namespace QuicSpec.VersionInfoSatisfiable

open QuicSpec QuicSpec.PacketWire

def v2wire : Nat := 0x6b3343cf

theorem v1_wire : Version.v1.wire = 1 := rfl
theorem v2_wire : Version.v2.wire = v2wire := rfl

/-- The client's selection policy (RFC 9368 2.1): version 1 if listed,
else version 2 if listed. -/
def select (offered : List Nat) : Option Version :=
  if 1 ∈ offered then some .v1 else if v2wire ∈ offered then some .v2 else none

/-- The observations of the exchange: no Version Negotiation, first flight
and original version 1, negotiated version 2. -/
def ctx : VersionInformationCtx where
  role := .client
  original := .v1
  firstFlight := .v1
  negotiated := .v2
  clientAvailable := [1, v2wire]
  actedOnVn := none
  supported := fun _ => True
  selectVersion := select

def clientInfo : VersionInformation := ⟨1, [1, v2wire]⟩
def serverInfo : VersionInformation := ⟨v2wire, [1, v2wire]⟩

def encode (i : VersionInformation) : Bytes := beBytes 4 i.chosen ++ i.available.flatMap (beBytes 4)

def clientParam : Option Bytes := some (encode clientInfo)
def serverParam : Option Bytes := some (encode serverInfo)

theorem client_parsed : VersionInformationParsed .client clientInfo (encode clientInfo) := by
  simp [VersionInformationParsed, VersionInformationEnc, encode, clientInfo, v2wire]

theorem server_parsed (role : Role) : VersionInformationParsed role serverInfo (encode serverInfo) := by
  simp [VersionInformationParsed, VersionInformationEnc, encode, serverInfo, v2wire]

/-- RFC 9368 3: a Version Information payload has one reading. -/
theorem enc_unique {i j : VersionInformation} {p : Bytes} (hi : VersionInformationEnc i p)
    (hj : VersionInformationEnc j p) : i = j := by
  obtain ⟨ci, ai, rfl⟩ := hi
  obtain ⟨cj, aj, e⟩ := hj
  obtain ⟨h1, h2⟩ := append_inj_len e (by simp)
  have pw : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  have c := beBytes_inj (by rw [← pw]; exact ci) (by rw [← pw]; exact cj) h1
  have a := flatMap_beBytes_inj ai aj h2
  cases i
  cases j
  simp_all

theorem effective_client {c : VersionInformationCtx} {info : VersionInformation} (hr : c.role = .server)
    (h : EffectiveVersionInformation c clientParam info) : info = clientInfo := by
  rcases h with ⟨payload, hp, parsed⟩ | ⟨-, role, -⟩
  · simp only [clientParam, Option.some.injEq] at hp
    subst hp
    exact enc_unique parsed.1 client_parsed.1
  · rw [hr] at role
    cases role

theorem effective_server {c : VersionInformationCtx} {info : VersionInformation}
    (h : EffectiveVersionInformation c serverParam info) : info = serverInfo := by
  rcases h with ⟨payload, hp, parsed⟩ | ⟨hp, -⟩
  · simp only [serverParam, Option.some.injEq] at hp
    subst hp
    exact enc_unique parsed.1 (server_parsed .server).1
  · cases hp

theorem selection_ok : VersionSelectionOk ctx := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro offered selected h
    simp only [ctx, select] at h ⊢
    split at h
    · cases h
      exact ⟨trivial, by simpa [v1_wire]⟩
    · split at h
      · cases h
        exact ⟨trivial, by simpa [v2_wire]⟩
      · cases h
  · intro offered
    simp only [ctx, select]
    constructor
    · rintro ⟨v, -, m⟩
      cases v
      · simp [v1_wire] at m
        simp [m]
      · simp [v2_wire] at m
        split <;> simp_all
    · rintro ⟨v, h⟩
      split at h
      · exact ⟨.v1, trivial, by simpa [v1_wire]⟩
      · split at h
        · exact ⟨.v2, trivial, by simpa [v2_wire]⟩
        · cases h
  · intro left right agree
    have a1 := agree .v1 trivial
    have a2 := agree .v2 trivial
    simp only [v1_wire, v2_wire] at a1 a2
    simp only [ctx, select, a1, a2]
  · intro offered m
    simp only [ctx, v1_wire] at m
    simp [ctx, select, m]

theorem client_accepts : VersionInformationAcceptAllowed { ctx with role := .client } serverParam := by
  intro e h
  cases h with
  | malformed hp np =>
    simp only [serverParam, Option.some.injEq] at hp
    subst hp
    exact np ⟨_, server_parsed _⟩
  | serverChosen hr => cases hr
  | clientChosen _ eff ne =>
    rw [effective_server eff] at ne
    exact ne rfl
  | clientNotOffered _ eff nm =>
    rw [effective_server eff] at nm
    exact nm (by simp [ctx, serverInfo])
  | clientDowngrade _ acted => cases acted
  | missingAfterVn _ acted => cases acted

theorem server_accepts : VersionInformationAcceptAllowed { ctx with role := .server } clientParam := by
  intro e h
  cases h with
  | malformed hp np =>
    simp only [clientParam, Option.some.injEq] at hp
    subst hp
    exact np ⟨_, client_parsed⟩
  | serverChosen _ eff ne =>
    rw [effective_client rfl eff] at ne
    exact ne rfl
  | clientChosen hr => cases hr
  | clientNotOffered hr => cases hr
  | clientDowngrade hr => cases hr
  | missingAfterVn hr => cases hr

/-- RFC 9368 2.3, 3, 4 and RFC 9369 4: the client starts in version 1, the
server negotiates version 2, both send and validate Version Information, and
the exchange meets every rule. -/
theorem exchange_satisfiable :
    VersionInformationExchangeOk ctx true true [.v1, .v2] clientParam serverParam := by
  refine ⟨selection_ok, ⟨fun _ => trivial, fun _ => rfl⟩, fun _ => rfl, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ => by simp [ctx, v2_wire], server_accepts, client_accepts⟩
  · refine ⟨fun _ => rfl, fun payload hp => ⟨clientInfo, ?_, rfl, fun _ => ?_, fun h => by cases h⟩⟩
    · simp only [clientParam, Option.some.injEq] at hp
      subst hp
      exact client_parsed
    · intro v m
      simp only [clientInfo, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> exact .inl (by decide)
  · refine ⟨fun _ => rfl, fun payload hp => ⟨serverInfo, ?_, rfl, fun h => (by cases h), fun _ => ⟨?_, ?_⟩⟩⟩
    · simp only [serverParam, Option.some.injEq] at hp
      subst hp
      exact server_parsed _
    · intro v
      cases v <;> simp [serverInfo, Version.wire, v2wire]
    · intro v m
      simp only [serverInfo, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact .inl ⟨.v1, by simp, rfl⟩
      · exact .inl ⟨.v2, by simp, rfl⟩
  · exact ⟨clientInfo, client_parsed, rfl⟩

/-! ## The rules bind -/

/-- RFC 9369 4: "Any QUIC endpoint that supports QUIC version 2 MUST send,
process, and validate the version_information transport parameter": a client
that supports version 2 and sends none breaks the exchange. -/
theorem silent_client_fails :
    ¬ VersionInformationExchangeOk { ctx with clientAvailable := [] } true true [.v1, .v2] none
      serverParam := by
  rintro ⟨-, -, -, ⟨send, -⟩, -⟩
  cases send rfl

/-- The server's parameter rewritten by an attacker to choose version 1. -/
def forgedServerParam : Option Bytes := some (encode ⟨1, [1, v2wire]⟩)

/-- RFC 9368 4: a server Chosen Version that is not the negotiated version
is a violation: the client may not accept it, and the error it must close
with is VERSION_NEGOTIATION_ERROR. -/
theorem downgrade_detected :
    ¬ VersionInformationAcceptAllowed { ctx with role := .client } forgedServerParam ∧
      VersionInformationViolation { ctx with role := .client } forgedServerParam
        .versionNegotiationError := by
  have v : VersionInformationViolation { ctx with role := .client } forgedServerParam
      .versionNegotiationError :=
    .clientChosen (info := ⟨1, [1, v2wire]⟩) rfl
      (.inl ⟨_, rfl, by simp [VersionInformationParsed, VersionInformationEnc, encode, v2wire]⟩)
      (by simp [ctx, v2_wire, v2wire])
  exact ⟨fun h => h _ v, v⟩


/-! ## The server's negotiation (RFC 9368 2.2, 2.3) and the client's (2.1) -/

/-- RFC 9368 2.3: the server, supporting both versions, negotiates version 2
from the client's Chosen Version 1 and its Available Versions, and converts
the first flight. -/
theorem compatible_satisfiable :
    Connection.CompatibleNegotiationOk (fun _ => True) [1, v2wire] .v1 .v2 true false :=
  ⟨trivial, .inr (by simp [v2_wire]), .inr (.inl ⟨rfl, rfl⟩), fun h => by cases h⟩

/-- RFC 9368 2.3: "if the server is unable to convert the first flight, it
MUST abort the handshake": a server that neither converts nor aborts breaks
the rule. -/
theorem unconverted_must_abort :
    ¬ Connection.CompatibleNegotiationOk (fun _ => True) [1, v2wire] .v1 .v2 false false :=
  fun ⟨_, _, _, h⟩ => by cases h rfl

/-- RFC 9368 2.1: a client that supports only version 2, receiving a Version
Negotiation packet that lists version 2, selects it. -/
theorem incompatible_satisfiable :
    Connection.IncompatibleNegotiationOk (· = .v2) [v2wire] (some .v2) :=
  ⟨rfl, by simp [v2_wire]⟩

/-- RFC 9368 2.1: "If it doesn't find one, it SHALL abort the connection
attempt. Otherwise, it SHALL select a mutually supported version": a client
that aborts although the list has a version it supports breaks the rule. -/
theorem abort_with_listed_fails :
    ¬ Connection.IncompatibleNegotiationOk (· = .v2) [v2wire] none :=
  fun h => h .v2 rfl (by simp [v2_wire])
end QuicSpec.VersionInfoSatisfiable

end

section

/-!
# 0-RTT can be met, and binds

RFC 9000 7.4.1 and 17.2.3: a client resuming a connection sends its request
in a 0-RTT packet, checked against the transport parameters it remembered
from the earlier connection; the server accepts the 0-RTT data and keeps
every remembered limit; the client takes the handshake-only parameters from
the new handshake.

* `zero_rtt_sends`: the client's 0-RTT payload, the request "GET" on stream
  0, meets `PayloadSendOk` in a 0-RTT packet, and the limits it is checked
  against are the remembered ones (`ZeroRttSendCtxOk`).
* `server_accepts`: the server, which restored the remembered values and
  raises the connection data limit, may accept (`ZeroRttAcceptOk`).
* `handshake_only_ok`: the client uses the server's new ack_delay_exponent
  and the default max_ack_delay (`HandshakeOnlyParametersOk`).

And the rules bind:

* `updated_limit_fails`: a client that checks its 0-RTT frames against a
  MAX_DATA value it learned in this connection breaks `ZeroRttSendCtxOk`.
* `lowered_limit_fails`: a server that accepts 0-RTT while lowering the
  stream data limit breaks `ZeroRttAcceptOk`.
* `remembered_parameter_fails`: a client that keeps the remembered
  ack_delay_exponent breaks `HandshakeOnlyParametersOk`.
-/

namespace QuicSpec.ZeroRttSatisfiable

open QuicSpec QuicSpec.WireProofs QuicSpec.Satisfiable

/-- The transport parameters the client remembered with its session ticket
(7.4.1). -/
def remembered : ZeroRttLimits := ⟨2, 1000, 1000, 1000, 1000, 100, 100⟩

/-- The client writing a 0-RTT packet: no handshake complete yet, and the
limits of `remembered`. -/
def zeroCtx : SendCtx :=
  { clientCtx with pt := .zeroRtt, handshakeComplete := False, confirmed := False }

def frames : List Frame := [.stream 0 0 request true]

def payload : Bytes := frames.flatMap frameBytes

theorem fields : ∀ f ∈ frames, FieldsOk f := by
  intro f mem
  simp only [frames, List.mem_singleton] at mem
  subst mem
  simp [FieldsOk, request, varintMax, Wire.Varint.max]

/-- RFC 9000 7.4.1: the limits the client checks its 0-RTT frames against
are the remembered ones. -/
theorem remembered_limits : ZeroRttSendCtxOk remembered zeroCtx := by
  intro _
  refine ⟨rfl, rfl, fun s => ?_, fun d => ?_, rfl⟩
  · simp only [zeroCtx, clientCtx, remembered, ZeroRttLimits.streamData]
    split <;> simp
  · cases d <;> rfl

/-- RFC 9000 2.2, 3.1, 4.1, 7.4.1, 12.4, 17.2.3: the client's 0-RTT payload
meets every rule on sending it. -/
theorem zero_rtt_payload : PayloadSendOk zeroCtx clientSend frames payload := by
  refine ⟨?_, ?_, by simp [frames], ?_, frames_enc_exists fields⟩
  · refine ⟨by simp [zeroCtx, clientCtx, varintMax, Wire.Varint.max], fun _ => by
      simp [zeroCtx, clientCtx, varintMax, Wire.Varint.max], fun _ => by simp [zeroCtx, clientCtx],
      by simp [zeroCtx, clientCtx]⟩
  · refine ⟨?_, fun _ => by simp [clientSend], fun _ _ => rfl, by simp [clientSend]⟩
    simp only [clientSend]
    exact (sum_zero _).symm
  · refine .cons ?_ .nil
    refine ⟨by simp [Frame.PermittedIn, Frame.pkts, zeroCtx, clientCtx], ?_, ?_⟩
    · intro s hs
      simp only [Frame.streamId?, Option.some.injEq] at hs
      subst hs
      refine ⟨fun _ => by decide, fun h => by simp [zeroCtx, clientCtx, streamInitiator] at h,
        fun _ => ⟨by simp [RecvOnly, streamDir], by simp [clientSend], by simp [clientSend]⟩,
        fun h => h.elim⟩
    · simp only
      refine ⟨by simp [clientSend], by simp [clientSend], by
        simp [request, varintMax, Wire.Varint.max], by simp [zeroCtx, clientCtx, request], ?_,
        by simp [clientSend], fun _ => by simp [clientSend]⟩
      simp [SendState.advance, clientSend, zeroCtx, clientCtx, request]

/-- The server's transport parameters of this handshake: the remembered
values, with a higher connection data limit. -/
def current : ZeroRttLimits := ⟨2, 4000, 1000, 1000, 1000, 100, 100⟩

/-- RFC 9000 7.4.1: the server restored the remembered values and lowers
none of them, so it may accept the 0-RTT data. -/
theorem server_accepts : ZeroRttAcceptOk (some remembered) current true :=
  fun _ => ⟨remembered, rfl, by simp [ZeroRttLimitsKept, remembered, current]⟩

/-- The server's handshake-only parameters: an ack_delay_exponent of 4, no
max_ack_delay, and its connection IDs and token. -/
def sent : HandshakeOnlyParameters :=
  ⟨some 4, none, some [1, 2, 3, 4], some [5, 6, 7, 8], none, none, some (List.replicate 16 9)⟩

/-- What the client uses: the server's values and the 25 ms default. -/
def used : HandshakeOnlyParameters :=
  ⟨some 4, some 25, some [1, 2, 3, 4], some [5, 6, 7, 8], none, none, some (List.replicate 16 9)⟩

/-- RFC 9000 7.4.1: "The client MUST use the server's new values in the
handshake instead; if the server does not provide new values, the default
values are used." -/
theorem handshake_only_ok : HandshakeOnlyParametersOk sent used :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9000 7.4.1, all three at once. -/
theorem zero_rtt_satisfiable :
    PayloadSendOk zeroCtx clientSend frames payload ∧ ZeroRttSendCtxOk remembered zeroCtx ∧
      ZeroRttAcceptOk (some remembered) current true ∧ HandshakeOnlyParametersOk sent used :=
  ⟨zero_rtt_payload, remembered_limits, server_accepts, handshake_only_ok⟩

/-! ## The rules bind -/

/-- RFC 9000 7.4.1: "it MUST NOT use updated values that it learns from the
server's updated transport parameters or from frames received in 1-RTT
packets": checking 0-RTT frames against a larger MAX_DATA breaks the rule. -/
theorem updated_limit_fails :
    ¬ ZeroRttSendCtxOk remembered { zeroCtx with peerMaxData := 4000 } := by
  intro h
  have := (h rfl).2.1
  simp [remembered] at this

/-- RFC 9000 7.4.1: "a server that accepts 0-RTT data MUST NOT set values for
the following parameters (Section 18.2) that are smaller than the remembered
values of the parameters": lowering initial_max_stream_data_bidi_remote and
accepting breaks the rule. -/
theorem lowered_limit_fails :
    ¬ ZeroRttAcceptOk (some remembered) ⟨2, 4000, 1000, 500, 1000, 100, 100⟩ true := by
  intro h
  obtain ⟨r, hr, kept⟩ := h rfl
  simp only [Option.some.injEq] at hr
  subst hr
  have := kept.2.2.2.1
  simp [remembered] at this

/-- RFC 9000 7.4.1: "A client MUST NOT use remembered values for the
following parameters: ack_delay_exponent, max_ack_delay,
initial_source_connection_id, original_destination_connection_id,
preferred_address, retry_source_connection_id, and stateless_reset_token.":
keeping the remembered
exponent 3 when the server sent 4 breaks the rule. -/
theorem remembered_parameter_fails :
    ¬ HandshakeOnlyParametersOk sent { used with ackDelayExponent := some 3 } := by
  rintro ⟨h, -⟩
  simp [sent] at h

end QuicSpec.ZeroRttSatisfiable

end
