/-! # Mailbox names, search results and changes

A name below is resolved in the user's namespace. A message is identified
by its UID within one incarnation of one mailbox.
-/
namespace Imap

/- RFC 9051 §6.3.4, verbatim:
   mailbox name that is not a valid Net-Unicode name, the server MUST
   reject the creation or convert the name to Net-Unicode prior to
   creating the mailbox.
-/
/-- For a successful CREATE the new name was free and the stored name
is valid after any conversion. INBOX is reserved. -/
def NewName (inbox existsAlready : Bool) (requested stored : String)
    (valid : String → Prop) (convert : String → String) : Prop :=
  ¬ inbox ∧ ¬ existsAlready ∧ valid stored ∧
  (¬ valid requested → stored = convert requested)

/- RFC 9051 §6.3.4, verbatim:
   deleted, its unique identifiers MUST be greater than any unique
   identifiers used in the previous incarnation of the mailbox unless
   the new incarnation has a different unique identifier validity value.
-/
/-- Deleting or renaming away a mailbox does not free its UIDs. -/
def Reuse (oldValidity newValidity previousMax : Nat) (assigned : List Nat) : Prop :=
  oldValidity = newValidity → ∀ id ∈ assigned, previousMax < id

/- RFC 9051 §6.3.5, verbatim:
   The DELETE command MUST NOT remove inferior hierarchical names.  For
-/
/-- Descendant names survive. A nonselectable parent with children
cannot be deleted. -/
def DeleteParent (selectable : Bool) (children remaining : List String) : Prop :=
  (children ≠ [] → selectable) ∧ ∀ child ∈ children, child ∈ remaining

/- RFC 9051 §6.3.6, verbatim:
   If the name has inferior hierarchical names, then the inferior
   hierarchical names MUST also be renamed.  For example, a rename of
-/
/-- Renaming an ordinary parent preserves the tree below it. Each
suffix includes its leading hierarchy delimiter. -/
def RenameChildren (old new : String) (suffixes : List String)
    (before after : String → Option Nat) : Prop :=
  ∀ s ∈ suffixes, after (new ++ s) = before (old ++ s) ∧ after (old ++ s) = none

/- RFC 9051 §6.3.9, verbatim:
   information about additional mailbox names other than those that
   match the canonical LIST patterns and selection options.  If no
-/
/-- Return options cannot introduce additional names. -/
def ListNames (pattern selected listed : String → Prop) : Prop :=
  ∀ name, listed name → pattern name ∧ selected name

/- RFC 9051 §6.3.9, verbatim:
   support.  A server MUST respond to options it does not recognize with
   a BAD response.  The client SHOULD NOT specify any option more than
   once; however, if the client does this, the server MUST act as if it
   received the option only once.
-/
/-- Unknown options fail. Ordering and repetitions make no difference. -/
def ListOptions (known : String → Prop) (args : List String)
    (reply : List String → String) : Prop :=
  ((∃ k ∈ args, ¬ known k) → reply args = "BAD") ∧
  ∀ other, (∀ k, k ∈ args ↔ k ∈ other) → reply args = reply other

/- RFC 9051 §6.3.9.1, verbatim:
      The RECURSIVEMATCH option MUST NOT occur as the only selection
      option (or only with REMOTE), as it only makes sense when other
      selection options are also used.
-/
/-- Recursive matching needs a criterion to apply to descendants. -/
def RecursiveMatch (args : List String) (result : String) : Prop :=
  "RECURSIVEMATCH" ∈ args → (∀ k ∈ args, k ∈ ["RECURSIVEMATCH", "REMOTE"]) →
    result = "BAD"

/- RFC 9051 §6.3.9.2, verbatim:
      options, the server MUST return an untagged LIST response followed
      by an untagged STATUS response containing the information
      requested in the STATUS return option, except for some cases
      described below.
-/
/-- For LIST with STATUS, a mailbox that cannot be selected has
NoSelect instead of a following STATUS. Positions are in wire order. -/
def ListStatus (canSelect noSelect : Bool) (listing : Nat) (status : Option Nat) : Prop :=
  if canSelect then ∃ n, status = some n ∧ listing < n
  else noSelect ∧ status = none

/- RFC 9051 §6.3.9.6, verbatim:
   The CHILDINFO extended data item MUST NOT be returned unless the
   client has specified the RECURSIVEMATCH selection option.
-/
/-- CHILDINFO reports a matching descendant. -/
def ChildInfo (sent recursive descendant : Bool) : Prop :=
  sent → recursive ∧ descendant

/- RFC 9051 §6.3.11, verbatim:
      required to be an exact value, but it MUST be equal to or greater
      than the sum of the values of the RFC822.SIZE FETCH message data
      items (see Section 6.4.5) of all messages in the mailbox.
-/
/-- STATUS SIZE may include overhead. -/
def StatusSize (sizes : List Nat) (reported : Nat) : Prop := sizes.sum ≤ reported

/- RFC 9051 §6.4.4.1, verbatim:
   A SEARCH command with the SAVE result option that caused the server
   to return the NO tagged response sets the value of the search result
   variable to the empty sequence.
-/
/-- A syntax error leaves the previous result in place. A successful
SAVE keeps all matches unless only one or both extrema were requested.
The matches here are in ascending order. -/
def SavedResult (opts : List String) (result : String)
    (before found after : List Nat) : Prop :=
  after = if "SAVE" ∉ opts ∨ result = "BAD" then before
    else if result = "NO" then []
    else if "ALL" ∈ opts ∨ "COUNT" ∈ opts ∨ ("MIN" ∉ opts ∧ "MAX" ∉ opts) then found
    else found.filter fun n =>
      (opts.contains "MIN" && found.head? == some n) ||
      (opts.contains "MAX" && found.getLast? == some n)

/- RFC 9051 §6.4.4.1, verbatim:
   When a message listed in the search result variable is EXPUNGEd, it
   is automatically removed from the list.  Implementors are reminded
-/
/-- Saving UIDs keeps the remaining identities stable through expunges.
A new UIDVALIDITY invalidates the whole list. -/
def SavedAfterRemoval (changed : Bool) (removed : Nat → Bool)
    (before after : List Nat) : Prop :=
  after = if changed then [] else before.filter (fun uid => !removed uid)

/- RFC 7162 §3.2.5.2, verbatim:
   and the corresponding UID sets.  Both MUST be provided in ascending
-/
/-- The two sequence match sets pair up in increasing order. -/
def MatchData (sequences uids : List Nat) : Prop :=
  sequences.length = uids.length ∧ sequences.Pairwise (· < ·) ∧ uids.Pairwise (· < ·)

/- RFC 7162 §3.2.6, verbatim:
   MUST be returned before any FETCH responses, otherwise the client
-/
/-- Report historic removals before message changes. -/
def ChangeOrder (vanished fetch : List Nat) : Prop :=
  ∀ v ∈ vanished, ∀ f ∈ fetch, v < f

/- RFC 7162 §6, verbatim:
   the HIGHESTMODSEQ response code is received, the client MUST use it
   even if it has seen higher mod-sequences.  Otherwise, the client
   calculates the highest value among all MODSEQ FETCH data items
-/
/-- At the next tagged response an explicit value takes precedence
over any observed changes. This assumes an unchanged UIDVALIDITY. -/
def HighWater (before after : Nat) (explicitValue : Option Nat)
    (observed : List Nat) : Prop :=
  after = explicitValue.getD (observed.foldl max before)

/- RFC 7162 §3.1, verbatim:
   the session with a mailbox selected MUST cause the server to return
   HIGHESTMODSEQ (Section 3.1.2.1) for the mailbox (if any is selected),
   unless the server has sent a NOMODSEQ (Section 3.1.2.2) response code
-/
/-- The first enabling command on an open persistent mailbox must
report its current modification sequence. -/
def FirstAware (selected noModSeq : Bool) (highest : Nat) (reported : Option Nat) : Prop :=
  selected ∧ ¬ noModSeq → reported = some highest

end Imap
