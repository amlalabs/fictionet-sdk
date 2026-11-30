import Dns.Spec.ProtoSpec

section

/-!
Logical traversal costs for DNS decoding. These count wire-label visits,
compression-table probes and section turns, rather than Lean evaluation or
machine instructions. In particular `Table` is an extensional map here;
this model charges one probe per lookup, as an indexed table gives.
It does not assert that evaluating `List.lookup` takes constant time.

The measures follow the same branches and recursive calls as the decoder,
including failed reads. A pointer terminates a field: it costs one cached
probe, independently of how many earlier pointers produced the entry.
-/

namespace Dns.Work

/-- Visits to in-line label tags, including the failing or terminal visit. -/
def nameVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    let b := octet msg pos
    if b = 0 then 1
    else if b < 64 then
      if pos + 1 + b ≤ limit then 1 + nameVisits msg limit (pos + 1 + b) else 1
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

/-- Cached suffix probes. Literal labels recurse forward; pointers do not. -/
def pointerProbes (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    let b := octet msg pos
    if b = 0 then 0
    else if b < 64 then
      if pos + 1 + b ≤ limit then pointerProbes msg limit (pos + 1 + b) else 0
    else if 192 ≤ b ∧ pos + 2 ≤ limit then 1 else 0
  else 0
termination_by limit - pos
decreasing_by omega

/-- List traversal and copying in `suffixEntries`: each entry constructs
the remaining in-line suffix and attaches the cached expanded tail. -/
def suffixWork : List (Nat × Label) → Name → Nat
  | [], _ => 0
  | _ :: rest, tail => rest.length + tail.length + 1 + suffixWork rest tail

/-- Earlier cached names have already passed the wire-name validation.
This describes stored data, not a bound on an execution supplied by a caller. -/
def CacheBounded (tbl : Table) : Prop :=
  ∀ key name, List.lookup key tbl = some name → name.length ≤ 255

/-- Name-decoder work includes tag visits, cached probes, construction and
length checking of the expanded name, and all materialized suffixes. A
failed overlong name pays its traversal but constructs no suffix entries. -/
def nameWork (msg : Bytes) (tbl : Table) (limit pos : Nat) : Nat :=
  nameVisits msg limit pos + pointerProbes msg limit pos +
    match readLabels msg tbl limit pos with
    | .error _ => 0
    | .ok (ls, _, tail, _) =>
      ls.length + tail.length + 1 +
        if Name.wireLength (ls.map Prod.snd ++ tail) > 255 then 0 else suffixWork ls tail

/-- Costed call tree of `decodeRDataNames`, including a failing name. The
result and next position are obtained from the real decoder, not a model
that guesses the lengths of compressed names. -/
def namesWork (msg : Bytes) (compressed : Bool) (limit : Nat) : Nat → Nat → Table → Nat
  | 0, _, _ => 0
  | k + 1, pos, tbl =>
    let context := if compressed then tbl else []
    nameWork msg context limit pos +
      match decodeName msg context limit pos with
      | .error _ => 0
      | .ok (_, next, entries) =>
        namesWork msg compressed limit k next (if compressed then entries else entries ++ tbl)

/-- Section turns follow the actual decoder result; a failed field stops
immediately, rather than iterating through an attacker's declared count. -/
def sectionTurns {α : Type} (step : Table → Nat → Except DecodeError (α × Nat × Table)) :
    Nat → Table → Nat → Nat
  | 0, _, _ => 0
  | k + 1, tbl, pos =>
    match step tbl pos with
    | .error _ => 1
    | .ok (_, e, out) => 1 + sectionTurns step k out e

/-- Character-string visits, following `decodeCharStrings` including errors. -/
def stringVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    if pos + 1 + octet msg pos ≤ limit then
      1 + stringVisits msg limit (pos + 1 + octet msg pos)
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

/-- EDNS option-envelope visits, following `decodeOptions`. -/
def optionVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    if pos + 4 + be16 msg (pos + 2) ≤ limit then
      1 + optionVisits msg limit (pos + 4 + be16 msg (pos + 2))
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

/-- Bitmap-window visits. This deliberately counts the recursive call even
if an earlier key or trailing-bit check would short-circuit it. -/
def bitmapVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    let n := octet msg (pos + 1)
    if pos + 2 ≤ limit ∧ 1 ≤ n ∧ n ≤ 32 ∧ pos + 2 + n ≤ limit then
      1 + bitmapVisits msg limit (pos + 2 + n)
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

/-- SVCB parameter-envelope visits, including zero-length parameters. -/
def paramVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    let n := be16 msg (pos + 2)
    if pos + 4 ≤ limit ∧ pos + 4 + n ≤ limit then
      1 + paramVisits msg limit (pos + 4 + n)
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

/-- Message-level field turns. The control flow is exactly `decodeWith`:
later sections are visited only when preceding sections and section-kind
checks succeed. The failing field, if any, is counted. -/
def messageTurns (opq : Bool) (msg : Bytes) : Nat :=
  if msg.length < 12 then 1 else
  1 + sectionTurns (decodeQuestion msg) (be16 msg 4) [] 12 +
    match decodeQuestions msg (be16 msg 4) [] 12 with
    | .error _ => 0
    | .ok (_, p, tbl) =>
      sectionTurns (fun t p => decodeRecord msg opq t p) (be16 msg 6) tbl p +
        match decodeRecords msg opq (be16 msg 6) tbl p with
        | .error _ => 0
        | .ok (an, p, tbl) =>
          match plainRRs an with
          | .error _ => 0
          | .ok _ =>
            sectionTurns (fun t p => decodeRecord msg opq t p) (be16 msg 8) tbl p +
              match decodeRecords msg opq (be16 msg 8) tbl p with
              | .error _ => 0
              | .ok (ns, p, tbl) =>
                match plainRRs ns with
                | .error _ => 0
                | .ok _ =>
                  sectionTurns (fun t p => decodeRecord msg opq t p) (be16 msg 10) tbl p

end Dns.Work

end
