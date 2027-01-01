/-! # Extensions to the IMAP dialogue

Names in these predicates have already undergone the case folding
required by the grammar. The client and server see the same sequence
of complete commands and replies.
-/
namespace Imap

/- RFC 5161 §3.1, verbatim:
   The ENABLE command can be issued multiple times in a session.  It is
   additive;
-/
/-- ENABLE adds precisely supported switches. An empty reply is still
sent. Declarations include any switches implied by a requested switch. -/
def Enable (allowed requested before after : String → Prop)
    (reply : Option (List String)) : Prop :=
  (∀ x, after x ↔ before x ∨ (requested x ∧ allowed x)) ∧
  ∃ names, reply = some names ∧ (∀ x ∈ names, after x) ∧
    ∀ x, after x → ¬ before x → x ∈ names

/- RFC 9051 §6.3.1, verbatim:
   The ENABLE command is only valid in the authenticated state, before
   any mailbox is selected.
-/
/-- The client completes authentication first. Selecting ends this window. -/
def CanEnable (authenticated everSelected : Bool) : Prop :=
  authenticated ∧ ¬ everSelected

/- RFC 2177 §3, verbatim:
   The IDLE command is terminated by the receipt of a "DONE"
-/
/-- Until DONE the client sends no new command. After pending updates
the next reply is the tagged completion. -/
def Idle (advertised : Bool) (clientLines : List String)
    (queued : List String) (completion : String) (finalReplies : List String) : Prop :=
  advertised ∧ clientLines = ["DONE"] ∧ finalReplies = queued ++ [completion]

/- RFC 2342 §4, verbatim:
   IMAP4 servers that support this extension MUST list the keyword
   NAMESPACE in their CAPABILITY response.
-/
/-- There may be multiple personal, other-user or shared prefixes.
Any INBOX available to this user belongs to the personal namespace. -/
def Namespace (caps : List String) (inbox : Option String)
    (personal other shared : List String) (response : List (List String)) : Prop :=
  "NAMESPACE" ∈ caps ∧ response = [personal, other, shared] ∧
  ∀ p, inbox = some p → p ∈ personal

/- RFC 6154 §2, verbatim:
   the LIST command MUST return only those mailboxes that have a
   special-use attribute set.
-/
/-- Selection filters matched names. A return option requests their uses. -/
def SpecialUse (selectUses returnUses : Bool) (matched listed : String → Prop)
    (uses sent : String → List String) : Prop :=
  ∀ n, (listed n ↔ matched n ∧ (selectUses → uses n ≠ [])) ∧
    (returnUses → listed n → ∀ u ∈ uses n, u ∈ sent n)

/- RFC 6154 §3, verbatim:
   defined, for whatever reason, it MUST NOT create the mailbox, and
   MUST respond to the CREATE command with a tagged NO response.
-/
/-- Creation cannot silently drop a requested use. -/
def CreateUses (available created : Bool) (result : String) : Prop :=
  ¬ available → ¬ created ∧ result = "NO"

/- RFC 4315 §2.1, verbatim:
      The UID EXPUNGE command permanently removes all messages that both
      have the \Deleted flag set and have a UID that is included in the
      specified sequence set from the currently selected mailbox.
-/
/-- UID EXPUNGE leaves even deleted messages outside the set alone. -/
def UidExpunge (deleted target : Nat → Bool) (before after : List Nat) : Prop :=
  after = before.filter (fun id => !(deleted id && target id))

/- RFC 4315 §3, verbatim:
         a server MUST NOT send a range such as 123:123.
-/
/-- Appending a single message gives a single UID, without a range. -/
def AppendUid (uid : Nat) (ranges : List (Nat × Option Nat)) : Prop :=
  0 < uid ∧ uid < 2^32 ∧ ranges = [(uid, none)]

/- RFC 6851 §3.3, verbatim:
   returned, response codes for a STORE MUST NOT be generated and the
   \DELETED flag MUST NOT be set for any message.
-/
/-- No intermediate STORE is visible. On failure at least one copy
survives. On success only the moved copy remains. -/
def Move (ok source destination setDeleted storeCode : Bool) : Prop :=
  ¬ setDeleted ∧ ¬ storeCode ∧ (source ∨ destination) ∧
    (ok → destination ∧ ¬ source)

/- RFC 4959 §3, verbatim:
   that implement this extension MUST NOT send an initial client
   response to servers that do not advertise the SASL-IR capability.
-/
/-- None omits the field. A present empty response uses a single equals. -/
def SaslIR (advertised clientFirst : Bool) (base64 : List UInt8 → String)
    (data : Option (List UInt8)) (field : Option String) : Prop :=
  match data with
  | none => field = none
  | some bytes => advertised ∧ clientFirst ∧
      field = some (if bytes.isEmpty then "=" else base64 bytes)

/- RFC 6855 §3, verbatim:
   UTF8=ACCEPT" command, it MUST NOT issue a "SEARCH" command that
   contains a charset specification.
-/
/-- The client enables UTF-8 before use. An enabled search has no charset. -/
def Utf8 (enabled usesQuotedUtf8 charset : Bool) : Prop :=
  (usesQuotedUtf8 → enabled) ∧ (enabled → ¬ charset)

/- RFC 6855 §4, verbatim:
        utf8-literal   = "UTF8" SP "(" literal8 ")"
-/
/-- A UTF-8 header requires the data extension. A premature attempt fails. -/
def Utf8Append (enabled highHeader wrapped : Bool) (result : String) : Prop :=
  highHeader → if enabled then wrapped = true else result = "NO"

/- RFC 2971 §3.3, verbatim:
   Field strings MUST NOT be longer than 30 octets.  Value strings MUST
   NOT be longer than 1024 octets.  Implementations MUST NOT send more
   than 30 field-value pairs.
-/
/-- ID field names are unique after case folding. NIL is a missing value. -/
def IdFields (pairs : List (String × Option String)) : Prop :=
  pairs.length ≤ 30 ∧ (pairs.map fun p => p.1.toLower).Nodup ∧
    ∀ p ∈ pairs, p.1.utf8ByteSize ≤ 30 ∧ (p.2.getD "").utf8ByteSize ≤ 1024

/- RFC 2971 §3, verbatim:
   Implementations MUST NOT make operational changes based on the data
-/
/-- Changing ID information alone cannot change an operational decision. -/
def IgnoreId (decision : Option (List (String × Option String)) → Bool) : Prop :=
  ∀ info, decision info = decision none

/- RFC 7162 §3.1.3, verbatim:
   is successful, the server MUST update the mod-sequence attribute of
   the message.  An untagged FETCH response MUST be sent, even if the
   .SILENT suffix is specified, and the response MUST include the MODSEQ
   message data item.
-/
/-- Each affected item must pass the condition. Here the update changes
metadata and has no independent error. Report failures in MODIFIED. -/
def ConditionalStore (since old new : Nat) (affected : List Nat)
    (modified : Bool) (fetch : Option Nat) : Prop :=
  if affected.all (· ≤ since) then
    ¬ modified ∧ old < new ∧ fetch = some new
  else modified ∧ new = old

/- RFC 7162 §3.2.4, verbatim:
   MUST automatically include both UID and mod-sequence data in all
-/
/-- On a QRESYNC server, a CONDSTORE-aware client receives both items
on updates, including implicit Seen changes. Ordinary reads need only
the requested items and the UID for UID FETCH. -/
def FetchItems (quickServer aware persistent uidCommand update : Bool)
    (items : List String) : Prop :=
  (uidCommand ∨ (quickServer ∧ aware ∧ persistent ∧ update) → "UID" ∈ items) ∧
  (aware ∧ persistent ∧ update → "MODSEQ" ∈ items)

/- RFC 7162 §3.2.6, verbatim:
   The VANISHED UID FETCH modifier MUST only be specified together with
-/
/-- VANISHED needs ENABLE QRESYNC, UID FETCH and CHANGEDSINCE.
Earlier removals precede changed messages. -/
def FetchVanished (quick uid : Bool) (since : Option Nat)
    (earlier fetches : List Nat) : Prop :=
  quick ∧ uid ∧ since ≠ none ∧ ∀ e ∈ earlier, ∀ f ∈ fetches, e < f

/- RFC 7162 §3.2.10.1, verbatim:
   a VANISHED EARLIER response, it MUST NOT decrement message sequence
-/
/-- A historical deletion is already accounted for in EXISTS.
Only current losses change the count. -/
def Vanished (earlier : Bool) (ids : List Nat) (before after : Nat) : Prop :=
  if earlier then before = after else before = after + ids.eraseDups.length

/- RFC 7162 §3.2, verbatim:
   SELECT/EXAMINE, MUST increment the per-mailbox mod-sequence when one
   or more messages are expunged due to EXPUNGE, UID EXPUNGE, CLOSE, or
-/
/-- The expunge history ties the new sequence to the removed UIDs. -/
def ExpungeHistory (old new : Nat) (removed : List Nat) (history : Nat → Nat) : Prop :=
  removed ≠ [] → old < new ∧ ∀ id ∈ removed, history id = new

/- RFC 6851 §4.4, verbatim:
   the server MUST generate and assign new modification sequence numbers
   to the moved messages that are higher than the highest modification
   sequence of the messages originally in the mailbox.
-/
/-- Each moved message gets a fresh destination sequence. On a
persistent source, record removals and report its new high water mark. -/
def MoveChanges (source destination newSource : Nat)
    (moved : List Nat) (record assigned : Nat → Nat) (reported : Option Nat) : Prop :=
  moved ≠ [] → source < newSource ∧ reported = some newSource ∧
    ∀ id ∈ moved, record id = newSource ∧ destination < assigned id

/- RFC 6154 §3, verbatim:
   string defined above, and a server that supports both functions MUST
   advertise both capability strings.
-/
/-- Extended LIST and CREATE USE have separate capability names. -/
def UseCapabilities (list create requested : Bool) (caps : List String) : Prop :=
  (list → "SPECIAL-USE" ∈ caps) ∧
  (create ∨ requested → "CREATE-SPECIAL-USE" ∈ caps)

/- RFC 2342 §2, verbatim:
   Other Users' Namespace, the currently authenticated user MUST be
   explicitly granted access rights.
-/
/-- Access to a mailbox belonging to another user requires a grant. -/
def OtherUsers (access grant : String → Prop) : Prop :=
  ∀ name, access name → grant name

/- RFC 2971 §3, verbatim:
   Implementations MUST NOT send false information in an ID command.
-/
/-- Each disclosed field has to be truthful. Disclosure is optional. -/
def IdTruth (sent : List (String × String)) (trueValue : String → String → Prop) : Prop :=
  ∀ p ∈ sent, trueValue p.1 p.2

end Imap
