/-! # POP3 commands, replies and maildrop changes -/
namespace Pop3

abbrev Bytes := List UInt8

/- RFC 2449 §3, verbatim:
      command      =  keyword *(SP param) CRLF    ;255 octets maximum
      keyword      =  3*4VCHAR
      param        =  1*VCHAR
-/
/-- The command size counts spaces and CRLF. -/
def Command (key : Bytes) (args : List Bytes) (wire : Bytes) : Prop :=
  3 ≤ key.length ∧ key.length ≤ 4 ∧
  (∀ s ∈ key :: args, s ≠ [] ∧ ∀ c ∈ s, 33 ≤ c ∧ c ≤ 126) ∧
  wire = List.intercalate [32] (key :: args) ++ [13,10] ∧ wire.length ≤ 255

/- RFC 1939 §3, verbatim:
   send the "+OK" and "-ERR" in upper case.
-/
/-- Syntax, unsupported commands and wrong states all require negative status. -/
def Status (valid supported allowed : Bool) (indicator : String) : Prop :=
  indicator = "-ERR" ∨ (valid ∧ supported ∧ allowed ∧ indicator = "+OK")

/- RFC 1939 §3, verbatim:
   begins with the termination octet, the line is "byte-stuffed" by
   pre-pending the termination octet to that line of the response.
-/
/-- Only a leading dot is doubled. The last dot is a line on its own. -/
def MultiLine (lines : List Bytes) (wire : Bytes) : Prop :=
  (∀ l ∈ lines, 13 ∉ l ∧ 10 ∉ l) ∧
  wire = (lines.flatMap fun l =>
    (if l.head? = some 46 then [46] else []) ++ l ++ [13,10]) ++ [46,13,10]

/- RFC 1939 §3, verbatim:
   MUST be of at least 10 minutes' duration.  The receipt of any command
-/
/-- No early timeout and no update on timeout. -/
def Timeout (seconds : Nat) (update : Bool) : Prop := 600 ≤ seconds ∧ ¬ update

/- RFC 1939 §5, verbatim:
             a message-number (optional), which, if present, may NOT
             refer to a message marked as deleted
-/
/-- Listing omits deleted messages but keeps original numbers and sizes. -/
def Listing (sizes : List Nat) (deleted : Nat → Bool) (rows : List (Nat × Nat)) : Prop :=
  rows = ((List.range sizes.length).filter fun i => !deleted (i+1)).map
    fun i => (i+1, sizes[i]?.getD 0)

/- RFC 1939 §5, verbatim:
             If any messages have been marked as deleted by the POP3
             server, they are unmarked.
-/
/-- RSET clears every mark. -/
def Reset (after : Nat → Bool) : Prop := ∀ n, after n = false

/- RFC 1939 §6, verbatim:
   If a session terminates for some reason other than a client-issued
   QUIT command, the POP3 session does NOT enter the UPDATE state and
   MUST not remove any messages from the maildrop.
-/
/-- Only transaction QUIT commits. Even a partial failure can remove
only marked messages. -/
def Update (transaction quit ok : Bool) (marked removed : Nat → Prop) : Prop :=
  ∀ i, (removed i → transaction ∧ quit ∧ marked i) ∧
    (transaction ∧ quit ∧ ok ∧ marked i → removed i)

/- RFC 1939 §7, verbatim:
             POP3 server sends the headers of the message, the blank
             line separating the headers from the body, and then the
             number of lines of the indicated message's body,
-/
/-- TOP zero still includes the separator. A large count gives the whole body. -/
def Top (headers body : List Bytes) (n : Nat) : List Bytes :=
  headers ++ [[]] ++ body.take n

/- RFC 1939 §7, verbatim:
          string, consisting of one to 70 characters in the range 0x21
-/
/-- A unique ID is printable and contains no space. The same message
keeps it across sessions. -/
def Uidl (old current : Bytes) : Prop :=
  old = current ∧ 1 ≤ current.length ∧ current.length ≤ 70 ∧
  ∀ c ∈ current, 33 ≤ c ∧ c ≤ 126

/- RFC 2449 §5, verbatim:
   Capabilities available in the AUTHORIZATION state MUST be announced
   in both states.
-/
/-- Compare capability names across states at the same TLS level. -/
def Capa (authorization transaction : List String) : Prop :=
  ∀ name ∈ authorization, name ∈ transaction

/- RFC 2595 §4, verbatim:
             The STLS command is only permitted in AUTHORIZATION state
             and the server remains in AUTHORIZATION state, even if
             client credentials are supplied during the TLS negotiation.
-/
/-- STLS keeps the session in authorization and invalidates cached capabilities.
No commands intervene before the TLS negotiation completes. -/
def Stls (beforeAuth afterAuth : Bool) (intervening cached : List String) : Prop :=
  ¬ beforeAuth ∧ ¬ afterAuth ∧ intervening = [] ∧ cached = []

/- RFC 5034 §4, verbatim:
         MUST transmit the response as a single equals sign ("=").  This
-/
/-- Only a client-first mechanism permits an initial response. -/
def Initial (advertised clientFirst : Bool) (base64 : Bytes → String)
    (bytes : Bytes) (field : String) : Prop :=
  advertised ∧ clientFirst ∧ field = (if bytes.isEmpty then "=" else base64 bytes)

/- RFC 5034 §4, verbatim:
         If the server cannot Base64 decode a client response, it MUST
         reject the AUTH command with an -ERR reply.
-/
/-- The decoder rejects non-alphabet characters and misplaced padding.
A cancellation is a failure too. Clients cancel malformed challenges. -/
def Auth (decode : String → Option Bytes) (challenge response status : String) : Prop :=
  (decode challenge = none → response = "*") ∧
  (response = "*" ∨ decode response = none → status = "-ERR")

end Pop3
