import Http1Reference.FieldValue
import Http1Reference.Head

/-!
# Field sections (RFC 9112 2.2, 5, 5.2; RFC 9110 5.5)

A header or trailer section from its raw lines, for the two recipients of the
strict profile. Both reject a bare CR, a line that starts with whitespace right
after the start-line, NUL and other control characters. A server also rejects
obs-fold; a user agent replaces each obs-fold with one SP (it must replace,
RFC 9112 5.2).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- One line of a section with no obs-fold: no CR, no leading whitespace, and a
field line. -/
def parsePlainLine (l : Bytes) : Option Field :=
  if l.contains bCR || startsWs l then none else parseFieldLine l

/-- A field section with no obs-fold allowed: every line is a field line. -/
def parseFieldsStrict : List Bytes → Option (List Field)
  | [] => some []
  | l :: ls =>
    match parsePlainLine l with
    | none => none
    | some f => (parseFieldsStrict ls).map (f :: ·)

/-- The profile of choices both recipients share for field sections. -/
structure StrictLines (ch : Choices) : Prop where
  lf : ch.lfAlone = false
  cr : ch.bareCR = .reject
  ws : ch.wsAfterStartLine = .reject
  nul : ch.nul = .reject
  ctl : ch.otherCtl = .reject

/-- With no obs-fold allowed, the spec's field section is this function, for a
header section and for a trailer section alike; the physical and the logical
lines are the raw lines. -/
theorem parseFieldsStrict_iff (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls kept logical : List Bytes) (fs : List Field) :
    RecvFieldSectionL ch afterStart false fls kept logical fs ↔
      kept = fls ∧ logical = fls ∧ parseFieldsStrict fls = some fs := by
  sorry

theorem recvFieldSection_strict_iff (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) (fs : List Field) :
    RecvFieldSection ch afterStart false fls fs ↔ parseFieldsStrict fls = some fs := by
  sorry

/-- Join each line that starts with whitespace onto the line before it with one
SP in place of the obs-fold. `cur` is the logical line being built. One pass. -/
def unfoldGo (cur : Bytes) : List Bytes → List Bytes
  | [] => [cur]
  | l :: ls =>
    if startsWs l then unfoldGo (dropWsRight cur ++ [bSP] ++ dropWsLeft l) ls
    else cur :: unfoldGo l ls

/-- The logical lines of a section whose obs-folds are replaced. -/
def unfoldLines : List Bytes → List Bytes
  | [] => []
  | l :: ls => unfoldGo l ls

/-- A field section with each obs-fold replaced by one SP. The first line may
not start with whitespace: there is no field line before it to continue. -/
def parseFieldsFold (fls : List Bytes) : Option (List Field) :=
  if fls.any (fun l => l.contains bCR) then none
  else
    match fls with
    | [] => some []
    | l :: _ => if startsWs l then none else parseFieldsStrictJoined (unfoldLines fls)
where
  parseFieldsStrictJoined : List Bytes → Option (List Field)
    | [] => some []
    | l :: ls =>
      match parseFieldLine l with
      | none => none
      | some f => (parseFieldsStrictJoined ls).map (f :: ·)

/-- What the function returns is a field section of the spec with obs-fold
replaced. -/
theorem parseFieldsFold_sound (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) (fs : List Field) (hp : parseFieldsFold fls = some fs) :
    RecvFieldSection ch afterStart true fls fs := by
  sorry

/-- The spec lets each obs-fold become any number of SP, so a section can decode
in several ways. They differ only in the length of those runs of SP: the names
are the same, the section decodes with one SP exactly when it decodes at all,
and the function's values are the ones with one SP. -/
theorem parseFieldsFold_complete (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) (fs : List Field) (hs : RecvFieldSection ch afterStart true fls fs) :
    ∃ fs0, parseFieldsFold fls = some fs0 ∧ fs0.map Field.name = fs.map Field.name := by
  sorry

/-- A section that decodes with no obs-fold allowed decodes the same way when
obs-fold is replaced: there is none to replace. -/
theorem parseFieldsFold_of_strict (fls : List Bytes) (fs : List Field)
    (h : parseFieldsStrict fls = some fs) : parseFieldsFold fls = some fs := by
  sorry

/-- Field values a strict recipient accepts hold no control characters, so they
are safe in any context (RFC 9110 5.5). -/
theorem parseFieldsStrict_safe (defs : FieldDefs) (fls : List Bytes) (fs : List Field)
    (h : parseFieldsStrict fls = some fs) : FieldsSafe defs fs := by
  sorry

theorem parseFieldsFold_safe (defs : FieldDefs) (fls : List Bytes) (fs : List Field)
    (h : parseFieldsFold fls = some fs) : FieldsSafe defs fs := by
  sorry

end Http1Spec.Ref
