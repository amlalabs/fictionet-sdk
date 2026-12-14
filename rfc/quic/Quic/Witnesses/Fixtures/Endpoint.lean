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
