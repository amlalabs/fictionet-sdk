import QuicPacketWire
import QuicConnection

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
#print axioms exchange_satisfiable
#print axioms silent_client_fails
#print axioms downgrade_detected
#print axioms compatible_satisfiable
#print axioms unconverted_must_abort
#print axioms incompatible_satisfiable
#print axioms abort_with_listed_fails

end QuicSpec.VersionInfoSatisfiable
