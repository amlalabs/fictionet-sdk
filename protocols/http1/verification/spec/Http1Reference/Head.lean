import Http1Reference.Lang

/-!
# Finding the head (RFC 9112 2.1, 2.2)

The head of a message is its start-line and field lines, up to the first empty
line. A strict recipient ends every line with CRLF. This file finds the head in
one pass over lines, and says what an unfinished head already amounts to.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- One line read from the front of the octets. -/
inductive LineRead where
  /-- A line ended by CRLF: its octets (no LF; a CR in them is a bare CR), and
  what follows the CRLF. -/
  | line (l rest : Bytes)
  /-- No LF yet: the octets so far. -/
  | unfinished (p : Bytes)
  /-- An LF with no CR before it. No line of a strict recipient holds one. -/
  | bareLF
deriving DecidableEq, Repr

/-- Read to the first LF. -/
def readLine (s : Bytes) : LineRead :=
  let l := s.takeWhile (· != bLF)
  match s.dropWhile (· != bLF) with
  | [] => .unfinished l
  | _ :: rest => if l.getLast? == some bCR then .line l.dropLast rest else .bareLF

/-- What the octets read so far hold of a head. -/
inductive HeadScan where
  /-- The whole head: start-line (empty when more empty lines came than the
  recipient ignores), field lines, and what follows the empty line. -/
  | complete (start : Bytes) (lines : List Bytes) (rest : Bytes)
  /-- The start-line and these field lines are in; `tail` is the unfinished line. -/
  | inFields (start : Bytes) (lines : List Bytes) (tail : Bytes)
  /-- The start-line is unfinished. -/
  | inStart (tail : Bytes)
  /-- An LF with no CR before it: no further octets make this a head. -/
  | bareLF
deriving DecidableEq, Repr

/-- Field lines up to the empty line. `acc` holds the lines read, newest first. -/
def scanFieldLines (start : Bytes) : Nat → List Bytes → Bytes → HeadScan
  | 0, _, _ => .bareLF
  | fuel + 1, acc, s =>
    match readLine s with
    | .line l rest =>
      if l.isEmpty then .complete start acc.reverse rest
      else scanFieldLines start fuel (l :: acc) rest
    | .unfinished p => .inFields start acc.reverse p
    | .bareLF => .bareLF

/-- The head at the front of `s`, after the empty lines the recipient ignores. -/
def scanHead (s : Bytes) : HeadScan :=
  match readLine s with
  | .line start rest => scanFieldLines start (rest.length + 1) [] rest
  | .unfinished p => .inStart p
  | .bareLF => .bareLF

/-- The head of the message a recipient reads at the front of `input`
(`isServer`: a request). -/
def headOf (ch : Choices) (isServer : Bool) (input : Bytes) : HeadScan :=
  scanHead (dropEmptyLines ch (ch.emptyLinesBefore isServer) input)

/-! ## What the scanner finds is the spec's head split -/

/-- A strict recipient's complete head is what the scanner returns. -/
theorem headOf_complete_iff (ch : Choices) (hlf : ch.lfAlone = false) (isServer : Bool)
    (input start : Bytes) (fls : List Bytes) (rest : Bytes) :
    headOf ch isServer input = .complete start fls rest ↔
      HeadSplitAny ch isServer input start fls rest := by
  sorry

/-- A complete head stays the same head when more octets follow. -/
theorem headOf_complete_append (ch : Choices) (isServer : Bool) (input more start : Bytes)
    (fls : List Bytes) (rest : Bytes) (h : headOf ch isServer input = .complete start fls rest) :
    headOf ch isServer (input ++ more) = .complete start fls (rest ++ more) := by
  sorry

/-- Some further octets complete the head, unless an LF came with no CR before it. -/
theorem headOf_completable_iff (ch : Choices) (hlf : ch.lfAlone = false) (isServer : Bool)
    (input : Bytes) :
    (∃ ext start fls rest, HeadSplitAny ch isServer (input ++ ext) start fls rest) ↔
      headOf ch isServer input ≠ .bareLF := by
  sorry

/-- The octets of a complete head: everything before what follows it. -/
theorem headOf_complete_length (ch : Choices) (isServer : Bool) (input start : Bytes)
    (fls : List Bytes) (rest : Bytes) (h : headOf ch isServer input = .complete start fls rest) :
    ∃ head, input = head ++ rest ∧ headOf ch isServer head = .complete start fls [] := by
  sorry

/-! ## Field-line shapes a strict server answers with 400 -/

/-- A line with whitespace between its name and the colon: `token RWS ":"`, and
no CR (RFC 9112 5.1). -/
def wsColonLine (l : Bytes) : Bool :=
  !l.contains bCR && !(l.takeWhile isTchar).isEmpty &&
    match l.dropWhile isTchar with
    | x :: r => isWsp x && (r.dropWhile isWsp).head? == some bColon
    | [] => false

theorem wsColonLine_iff (ch : Choices) (hcr : ch.bareCR = .reject) (raw : Bytes) :
    wsColonLine raw = true ↔
      ∃ norm, NormCR ch raw norm ∧ ∃ n w tail, norm = n ++ w ++ [bColon] ++ tail ∧
        token n ∧ RWS w := by
  sorry

/-- The lines hold an obs-fold: none holds a CR, and a line that does not start
with whitespace is followed by one that does (RFC 9112 5.2). One pass, carrying
whether the line before started with whitespace. -/
def hasFoldGo : Bool → List Bytes → Bool
  | _, [] => false
  | prevField, l :: ls => (prevField && startsWs l) || hasFoldGo (!startsWs l) ls

def hasFoldB (lines : List Bytes) : Bool :=
  lines.all (fun l => !l.contains bCR) && hasFoldGo false lines

theorem hasFoldB_iff (ch : Choices) (hcr : ch.bareCR = .reject) (fls : List Bytes) :
    hasFoldB fls = true ↔
      ∃ norms, Each2 (NormCR ch) fls norms ∧
        ∃ pre a c post, norms = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true := by
  sorry

/-! ## Size limits on the header section (RFC 9110 5.4) -/

/-- A physical field line already over its limit, in the octets after the
start-line: at a line boundary, more than `max` octets with no CR and no LF,
not counting whitespace-led lines before the first field line. -/
def fieldLineTooLongGo (max : Nat) : Nat → Bool → Bytes → Bool
  | 0, _, _ => false
  | fuel + 1, seenField, s =>
    let clean := s.takeWhile (fun x => x != bCR && x != bLF)
    if decide (clean.length > max) && (seenField || !startsWs clean) then true
    else
      match readLine s with
      | .line l rest =>
        if l.isEmpty then false
        else fieldLineTooLongGo max fuel (seenField || (!l.contains bCR && !startsWs l)) rest
      | _ => false

def fieldLineTooLongB (max : Nat) (s : Bytes) : Bool :=
  fieldLineTooLongGo max (s.length + 1) false s

theorem fieldLineTooLongB_iff (ch : Choices) (hlf : ch.lfAlone = false)
    (hcr : ch.bareCR = .reject) (max : Nat) (s : Bytes) :
    fieldLineTooLongB max s = true ↔ FieldLineTooLong ch max s := by
  sorry

/-- The header section, or one field line of it, is over the server's limits. -/
def headerTooLargeB (lim : Limits) (ch : Choices) (input : Bytes) : Bool :=
  let hfb := headFieldBytes ch input
  let sectionLen :=
    match headOf ch true input with
    | .complete _ _ rest => hfb.length - rest.length
    | _ => hfb.length
  decide (sectionLen > lim.maxHeader) || fieldLineTooLongB lim.maxFieldLine hfb

/-- For a strict server (no obs-fold, no whitespace-led lines dropped) the
function is the spec's condition. -/
theorem headerTooLargeB_iff (lim : Limits) (ch : Choices) (hlf : ch.lfAlone = false)
    (hcr : ch.bareCR = .reject) (hws : ch.wsAfterStartLine = .reject)
    (hfold : ch.obsFold = .reject) (hnul : ch.nul = .reject) (hctl : ch.otherCtl = .reject)
    (input : Bytes) :
    headerTooLargeB lim ch input = true ↔ headerTooLargeAt lim ch input := by
  sorry

/-- The limits are passed for good: more octets do not bring the head back
within them. -/
theorem headerTooLargeB_append (lim : Limits) (ch : Choices) (input more : Bytes)
    (h : headerTooLargeB lim ch input = true) : headerTooLargeB lim ch (input ++ more) = true := by
  sorry

end Http1Spec.Ref
