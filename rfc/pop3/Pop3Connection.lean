/-! # POP3 authorization and transaction rules -/
namespace Pop3

inductive Stage where
  | authorization | transaction | update | closed
  deriving DecidableEq

/- RFC 1939 §3, verbatim:
   server has sent the greeting, the session enters the AUTHORIZATION
   state.
-/
/-- The greeting comes before the first command. -/
def Greeting (stage : Stage) (greet command : Nat) : Prop :=
  stage = .authorization ∧ greet < command

/- RFC 1939 §4, verbatim:
   (If a lock was acquired but the
   POP3 server intends to respond with a negative status indicator, the
   POP3 server must release the lock prior to rejecting the command.)
-/
/-- Successful authentication requires the maildrop lock. Failure
leaves no lock, whether the server stays open or closes. -/
def Acquire (valid locked accepted : Bool) (after : Stage) : Prop :=
  if accepted then valid ∧ locked ∧ after = .transaction
  else ¬ locked ∧ (after = .authorization ∨ after = .closed)

/- RFC 1939 §4, verbatim:
   The first message in the maildrop is assigned a message-number of
   "1", the second is assigned "2", and so on, so that the nth message
-/
/-- Position is one-based and stays fixed through the transaction. -/
def Numbering (sizes : List Nat) (size : Nat → Option Nat) : Prop :=
  size 0 = none ∧ ∀ i, size (i+1) = sizes[i]?

/- RFC 1939 §5, verbatim:
             message-number, being careful to byte-stuff the termination
             character (as with all multi-line responses).
-/
/-- A successful retrieval gives the selected undeleted message,
before applying dot transparency. -/
def Retrieve (messages : List (List UInt8)) (deleted : Nat → Bool)
    (n : Nat) (bytes : List UInt8) : Prop :=
  0 < n ∧ ¬ deleted n ∧ messages[n-1]? = some bytes

/- RFC 1939 §6, verbatim:
   When the client issues the QUIT command from the TRANSACTION state,
   the POP3 session enters the UPDATE state.
-/
/-- QUIT in authorization takes the shorter path. -/
def Quit (stage after : Stage) : Prop :=
  (stage = .authorization ∧ after = .closed) ∨
  (stage = .transaction ∧ after = .update)

/- RFC 1939 §6, verbatim:
             Whether the removal was successful or not, the server
             then releases any exclusive-access lock on the maildrop
             and closes the TCP connection.
-/
/-- Even an unsuccessful update releases the lock and ends the session. -/
def FinishUpdate (locked : Bool) (after : Stage) : Prop :=
  ¬ locked ∧ after = .closed

/- RFC 5034 §4, verbatim:
         successful AUTH command completes, a server MUST reject any
         further AUTH commands with an -ERR reply.
-/
/-- AUTH is accepted only during authorization. -/
def AuthStage (before : Stage) (result : String) : Prop :=
  before ≠ .authorization → result = "-ERR"

/- RFC 5034 §4, verbatim:
         POP3, an empty server challenge is defined as a line with only
         a "+", followed by a single space.
-/
/-- Solicit an omitted initial response from a client-first mechanism. -/
def Solicit (required omitted : Bool) (line : List UInt8) : Prop :=
  required ∧ omitted → line = [43,32,13,10]

/- RFC 5034 §4, verbatim:
         would cause the AUTH command to exceed this length, the client
         MUST NOT use the initial-response parameter
-/
/-- The command limit also applies to an initial response.
Later SASL responses are separate lines. -/
def CanSendInitial (length : Nat) (sent : Bool) : Prop := sent → length ≤ 255

/- RFC 5034 §4, verbatim:
         A server implementation MUST implement a configuration in which
         it does NOT advertise or permit any plaintext password
         mechanisms, unless the STLS command has been used to negotiate
-/
/-- There must be a policy that suppresses cleartext passwords
before the connection is protected. -/
def PasswordPolicy (offered permitted : Nat → Bool → Bool) : Prop :=
  ∃ setting, ¬ offered setting false ∧ ¬ permitted setting false

/- RFC 2449 §4, verbatim:
   Servers which support the CAPA command MUST support commands up to
   255 octets.  Servers MUST also support the largest maximum command
   length specified by any supported capability.
-/
/-- The command limit counts the terminating CRLF. -/
def CommandCapacity (extensionLimits : List Nat) (capacity : Nat) : Prop :=
  255 ≤ capacity ∧ ∀ n ∈ extensionLimits, n ≤ capacity

/- RFC 2449 §6.6, verbatim:
       command in turn.  If a client uses PIPELINING, it MUST keep track
       of which commands it has outstanding, and match server responses
       to commands in order.
-/
/-- In a completed pipeline, replies correspond in order. Blocking
writes fit inside the underlying transport window. -/
def Pipeline (commands answered : List Nat) (blocking : Bool)
    (writeSize window : Nat) : Prop :=
  commands = answered ∧ (blocking → writeSize ≤ window)

/- RFC 2449 §6.9, verbatim:
       Clients MUST NOT modify their behavior based on the server
       implementation.
-/
/-- Holding capabilities fixed, the product name cannot affect a decision. -/
def Identification (decision : Option String → Bool) : Prop :=
  ∀ name, decision (some name) = decision none

/- RFC 2449 §7, verbatim:
   Clients MUST NOT require the presence of any extension for basic
   functionality, with the exception of the authentication commands
-/
/-- Ordinary retrieval cannot require further extensions. -/
def Basic (required : List String) : Prop :=
  ∀ name ∈ required, name ∈ ["APOP", "AUTH", "USER/PASS"]

/- RFC 2449 §8, verbatim:
   detail about the error.  Clients MUST ignore unknown hierarchical
   detail about the response code.
-/
/-- Treat unknown detail like its understood parent. -/
def UnknownDetail (interpret : List String → Nat) (known extra : List String) : Prop :=
  interpret (known ++ extra) = interpret known

/- RFC 5034 §3, verbatim:
      capability even after a successful AUTH command has been completed
      (even though no further AUTH commands may be issued).
-/
/-- A successful authentication does not remove the SASL announcement. -/
def AuthCapability (before after : List String) : Prop :=
  "SASL" ∈ before → "SASL" ∈ after

/- RFC 5034 §4, verbatim:
         issuing another AUTH command (or by using one of the other POP3
         authentication mechanisms).  Likewise, the server MUST behave
         as if the client had not issued the AUTH command.
-/
/-- An authentication failure leaves the authorization state unchanged. -/
def Retry (before after : Stage) : Prop := before = .authorization ∧ after = before

/- RFC 2595 §4, verbatim:
   If this is implemented, the POP3 extension mechanism [POP3EXT] MUST
   also be implemented to avoid the need for client probing of multiple
   commands.
-/
/-- STLS is discoverable through the POP3 extension mechanism. -/
def TlsExtension (stls capa : Bool) : Prop := stls → capa

end Pop3
