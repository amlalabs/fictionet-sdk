import QuicEndpoint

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

#print axioms endpoint_satisfiable
#print axioms zero_length_fails
#print axioms cids_fails
#print axioms retirement_fails
#print axioms load_balancing_fails
#print axioms kind_fails
#print axioms client_tokens_fails
#print axioms future_fails
#print axioms new_tokens_fails
#print axioms check_fails
#print axioms scheme_fails

end QuicSpec.EndpointSatisfiable
