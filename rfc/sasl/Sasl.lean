/-! # SASL and password mechanisms
The protocol carrying SASL distinguishes an absent response from an
empty one. Hash and MAC stand for the negotiated primitives. -/
namespace Sasl
abbrev Bytes := List UInt8

/- RFC 4422 §3, verbatim:
   the client request is followed by an empty
   challenge.
-/
/-- If a client-first mechanism omits initial data the server solicits it. -/
def ClientFirst (initial : Option Bytes) (challenge : Option Bytes) : Prop :=
  initial = none → challenge = some []

/- RFC 4616 §2, verbatim:
   message   = [authzid] UTF8NUL authcid UTF8NUL passwd
-/
/-- PLAIN carries three UTF-8 strings. Only authorization can be empty. -/
def Plain (authorization name password : String) (message : Bytes) : Prop :=
  name ≠ "" ∧ password ≠ "" ∧
  (∀ s ∈ [authorization, name, password], 0 ∉ s.toUTF8.data.toList) ∧
  message = authorization.toUTF8.data.toList ++ [0] ++ name.toUTF8.data.toList ++
    [0] ++ password.toUTF8.data.toList

/- RFC 4616 §2, verbatim:
   if preparation fails or
   results in an empty string, verification SHALL fail.
-/
/-- A failed preparation cannot authenticate a password. -/
def Prepared (result : Option String) (accepted : Prop) : Prop :=
  accepted → ∃ s, result = some s ∧ s ≠ ""

/- RFC 5802 §2.2, verbatim:
   implementations MUST either implement SASLprep or disallow use of
   non US-ASCII Unicode codepoints in "str".
-/
/-- Without preparation only ASCII can be used for normalized strings. -/
def Normalize (preparation : Prop) (s : String) : Prop :=
  preparation ∨ ∀ c ∈ s.toList, c.toNat < 128

/- RFC 5802 §3, verbatim:
   AuthMessage     := client-first-message-bare + "," +
                      server-first-message + "," +
                      client-final-message-without-proof
-/
/-- Authenticate the original three messages with the GS2 header and proof removed. -/
def transcript (first challenge last : Bytes) : Bytes :=
  first ++ [44] ++ challenge ++ [44] ++ last

/- RFC 5802 §3, verbatim:
   ClientSignature := HMAC(StoredKey, AuthMessage)
   ClientProof     := ClientKey XOR ClientSignature
   ServerKey       := HMAC(SaltedPassword, "Server Key")
   ServerSignature := HMAC(ServerKey, AuthMessage)
-/
/-- The server recovers and hashes the client key. The client checks the server MAC. -/
def Mutual (hash : Bytes → Bytes) (mac : Bytes → Bytes → Bytes)
    (stored serverKey message proof signature : Bytes) : Prop :=
  let clientSignature := mac stored message
  proof.length = clientSignature.length ∧
    hash (List.zipWith (· ^^^ ·) proof clientSignature) = stored ∧
    signature = mac serverKey message

/- RFC 5802 §5.1, verbatim:
   The server MUST verify that the
   nonce sent by the client in the second message is the same as the
   one sent by the server in its first message.
-/
/-- The server extends the client nonce. The client then echoes the whole nonce. -/
def Nonces (client server final : Bytes) : Prop :=
  client ≠ [] ∧ (∃ extra, extra ≠ [] ∧ server = client ++ extra) ∧ final = server ∧
  ∀ x ∈ server, 33 ≤ x ∧ x ≤ 126 ∧ x ≠ 44

/- RFC 5802 §5.1, verbatim:
   Unknown optional extensions MUST be ignored upon receipt.
-/
/-- Unknown mandatory extensions fail authentication. Optional ones change no decision. -/
def Extensions (mandatory normal accepted : Prop) : Prop :=
  accepted ↔ ¬mandatory ∧ normal

/- RFC 5802 §6, verbatim:
   The server MUST always validate the client's "c=" field.
-/
/-- The binding field includes the header even without channel binding. -/
def Binding (header binding decoded : Bytes) : Prop := decoded = header ++ binding

/- RFC 7677 §3, verbatim:
   the hash function for HMAC() and H() uses
   SHA-256 instead of SHA-1 [RFC6234].
-/
/-- SCRAM-SHA-256 uses SHA-256 for both operations. -/
def Sha256 (h macHash sha : Bytes → Bytes) : Prop := h = sha ∧ macHash = sha

/- RFC 7677 §3, verbatim:
   hash iteration-count announced by a server SHOULD be at least 4096.
-/
/-- Recommended minimum work factor. -/
def Recommended (iterations : Nat) : Prop := iterations ≥ 4096
end Sasl
