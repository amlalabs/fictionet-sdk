import DnsProtoSpec

/-!
Logical traversal costs for DNS decoding. These count wire-label visits,
compression-table probes and section turns, rather than Lean evaluation or
machine instructions. In particular `Table` is an extensional map here;
this model requires indexed lookup, as in Rust's 16384-slot suffix table.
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

/-- Every recursive visit consumes at least one new in-line byte, even
when the name is malformed or too long. No successful-decode premise. -/
theorem nameVisits_bound (msg : Bytes) (limit pos : Nat) :
    nameVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction nameVisits msg limit pos <;> omega

/-- Arbitrarily deep chains of prior pointers still require at most one
probe for this name field. This includes unknown and truncated pointers. -/
theorem pointerProbes_bound (msg : Bytes) (limit pos : Nat) :
    pointerProbes msg limit pos ≤ 1 := by
  fun_induction pointerProbes msg limit pos <;> omega

/-- List traversal and copying in `suffixEntries`: each entry constructs
the remaining in-line suffix and attaches the cached expanded tail. -/
def suffixWork : List (Nat × Label) → Name → Nat
  | [], _ => 0
  | _ :: rest, tail => rest.length + tail.length + 1 + suffixWork rest tail

theorem name_length_le_wireLength (name : Name) : name.length ≤ name.wireLength := by
  induction name with
  | nil => simp [Name.wireLength]
  | cons label rest ih =>
    simp only [List.length_cons, Name.wireLength, List.foldr_cons] at *
    omega

/-- The coefficient comes from RFC 1035's existing expanded-name limit,
not a new limit on accepted pointer depth or configuration. -/
theorem suffixWork_bound (ls : List (Nat × Label)) (tail : Name)
    (h : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255) :
    suffixWork ls tail ≤ 256 * ls.length := by
  have hl := name_length_le_wireLength (ls.map Prod.snd ++ tail)
  have lengths : ls.length + tail.length ≤ 255 := by
    simp only [List.length_append, List.length_map] at hl
    omega
  suffices ∀ ls : List (Nat × Label), ls.length + tail.length ≤ 255 →
      suffixWork ls tail ≤ 256 * ls.length from this ls lengths
  intro ls
  induction ls with
  | nil => intro _; simp [suffixWork]
  | cons entry rest ih =>
    intro h
    have restBound := ih (by simp only [List.length_cons] at h; omega)
    simp only [suffixWork, List.length_cons, Nat.mul_add, Nat.mul_one]
    have width : rest.length + tail.length + 1 ≤ 256 := by
      simp only [List.length_cons] at h
      omega
    omega

/-- Each stored literal occurrence paid for a distinct input tag. -/
theorem readLabels_entries {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    ls.length + 1 ≤ e - pos := by
  fun_induction readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first | (cases h; done) | skip
  · cases h; simp
  · rename_i p hp b hb0 hb64 hfit rest tpos' tail' e' hr ih
    cases h
    have hh := ih hr
    have hh' : rest.length + 1 ≤ e' - (p + 1 + octet msg p) := hh
    simp only [List.length_cons]
    omega
  · cases h; simp

/-- Materializing every suffix of one successfully decoded name is bounded
by its consumed bytes. Cached pointer depth is absent from the bound. -/
theorem decoded_suffix_work {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e))
    (hn : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255) :
    suffixWork ls tail ≤ 256 * (e - pos) :=
  Nat.le_trans (suffixWork_bound ls tail hn)
    (Nat.mul_le_mul_left 256 (by have := readLabels_entries h; omega))

/-- Successful reads consume new wire bytes monotonically. -/
theorem readLabels_progress {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    pos < e ∧ e ≤ limit ∧ nameVisits msg limit pos ≤ e - pos := by
  fun_induction readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first | (cases h; done) | skip
  · rename_i p hp b hb
    cases h
    rw [nameVisits, dite_eq_left hp, ite_eq_left hb]
    omega
  · rename_i p hp b hb0 hb64 hfit ls' tpos' tail' e' hr ih
    cases h
    obtain ⟨hstart, he, hc⟩ := ih hr
    have hstart' : p + 1 + octet msg p < e' := hstart
    have hc' : nameVisits msg limit (p + 1 + octet msg p) ≤
        e' - (p + 1 + octet msg p) := hc
    rw [nameVisits, dite_eq_left hp, ite_eq_right hb0, ite_eq_left hb64, ite_eq_left hfit]
    omega
  · rename_i p hp b hb0 hb64 hb192 hfit name hlook
    cases h
    rw [nameVisits, dite_eq_left hp, ite_eq_right hb0, ite_eq_right hb64]
    omega

/-- Earlier cached names have already passed the wire-name validation.
This describes stored data, not a bound on an execution supplied by a caller. -/
def CacheBounded (tbl : Table) : Prop :=
  ∀ key name, List.lookup key tbl = some name → name.length ≤ 255

theorem readLabels_tail {msg : Bytes} {tbl : Table} (ht : CacheBounded tbl) {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) : tail.length ≤ 255 := by
  fun_induction readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first | (cases h; done) | skip
  · cases h; simp
  · rename_i p hp b hb0 hb64 hfit rest tpos' tail' e' hr ih
    cases h
    exact ih hr
  · rename_i p hp b hb0 hb64 hb192 hfit name hlook
    cases h
    exact ht _ _ hlook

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

/-- Linear in the available wire region, for malformed names as well as
valid ones. The constant uses only the RFC expanded-name limit. -/
theorem nameWork_bound (msg : Bytes) (tbl : Table) (ht : CacheBounded tbl) (limit pos : Nat) :
    nameWork msg tbl limit pos ≤ 260 * (limit - pos + 1) := by
  have visits := nameVisits_bound msg limit pos
  have probes := pointerProbes_bound msg limit pos
  unfold nameWork
  split
  · omega
  · rename_i ls tpos tail e hr
    have progress := readLabels_progress hr
    have entries := readLabels_entries hr
    have cached := readLabels_tail ht hr
    split
    · have construction : ls.length + tail.length + 1 + 0 ≤ limit - pos + 256 := by omega
      change nameVisits msg limit pos + pointerProbes msg limit pos +
        (ls.length + tail.length + 1 + 0) ≤ 260 * (limit - pos + 1)
      omega
    · rename_i valid
      have hvalid : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 := by omega
      have suffix := decoded_suffix_work hr hvalid
      have suffix' : suffixWork ls tail ≤ 256 * (limit - pos) :=
        Nat.le_trans suffix (Nat.mul_le_mul_left 256 (by omega))
      have construction : ls.length + tail.length + 1 + suffixWork ls tail ≤
          257 * (limit - pos) + 256 := by omega
      change nameVisits msg limit pos + pointerProbes msg limit pos +
        (ls.length + tail.length + 1 + suffixWork ls tail) ≤ 260 * (limit - pos + 1)
      omega

/-- A terminated in-line scan pays only for its own consumed region,
including cached suffix construction. This is the amortization needed
when many adjacent names share a message. -/
theorem nameWork_consumed {msg : Bytes} {tbl : Table} (ht : CacheBounded tbl)
    {limit pos : Nat} {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (hr : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    nameWork msg tbl limit pos ≤ 520 * (e - pos) := by
  have progress := readLabels_progress hr
  have probes := pointerProbes_bound msg limit pos
  have entries := readLabels_entries hr
  have cached := readLabels_tail ht hr
  rw [nameWork, hr]
  simp only
  split
  · change nameVisits msg limit pos + pointerProbes msg limit pos +
      (ls.length + tail.length + 1 + 0) ≤ 520 * (e - pos)
    omega
  · rename_i valid
    have hvalid : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 := by omega
    have suffix := decoded_suffix_work hr hvalid
    change nameVisits msg limit pos + pointerProbes msg limit pos +
      (ls.length + tail.length + 1 + suffixWork ls tail) ≤ 520 * (e - pos)
    omega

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

theorem decodeName_progress {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {n : Name} {e : Nat} {out : Table}
    (h : decodeName msg tbl limit pos = .ok (n, e, out)) : pos < e ∧ e ≤ limit := by
  simp only [decodeName, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hr
    obtain ⟨ls, tpos, tail, endPos⟩ := result
    split at h
    · cases h
    · cases h
      exact (readLabels_progress hr).imp_right And.left

theorem decodeQuestion_progress {msg : Bytes} {tbl : Table} {pos : Nat}
    {q : Question} {e : Nat} {out : Table}
    (h : decodeQuestion msg tbl pos = .ok (q, e, out)) : pos < e ∧ e ≤ msg.length := by
  simp only [decodeQuestion, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hr
    obtain ⟨name, endPos, table⟩ := result
    have hp := decodeName_progress hr
    simp only at h
    split at h
    · cases h
    · cases h
      omega

theorem decodeRecord_progress {msg : Bytes} {opq : Bool} {tbl : Table} {pos : Nat}
    {r : AdditionalRecord} {e : Nat} {out : Table}
    (h : decodeRecord msg opq tbl pos = .ok (r, e, out)) : pos < e ∧ e ≤ msg.length := by
  simp only [decodeRecord, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hr
    obtain ⟨name, endPos, table⟩ := result
    have hp := decodeName_progress hr
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; omega
        · split at h
          · cases h
          · cases h; omega

/-- Section turns follow the actual decoder result; a failed field stops
immediately, rather than iterating through an attacker's declared count. -/
def sectionTurns {α : Type} (step : Table → Nat → Except DecodeError (α × Nat × Table)) :
    Nat → Table → Nat → Nat
  | 0, _, _ => 0
  | k + 1, tbl, pos =>
    match step tbl pos with
    | .error _ => 1
    | .ok (_, e, out) => 1 + sectionTurns step k out e

/-- The bound is on bytes available, not the untrusted section count.
The generic premise is instantiated below with the real field decoders. -/
theorem sectionTurns_bound {α : Type}
    (step : Table → Nat → Except DecodeError (α × Nat × Table)) (limit : Nat)
    (progress : ∀ tbl pos a e out, step tbl pos = .ok (a, e, out) → pos < e ∧ e ≤ limit) :
    ∀ k tbl pos, sectionTurns step k tbl pos ≤ limit - pos + 1
  | 0, _, _ => Nat.zero_le _
  | k + 1, tbl, pos => by
    rw [sectionTurns]
    split
    · omega
    · rename_i a e out hr
      have hp := progress tbl pos a e out hr
      have ih := sectionTurns_bound step limit progress k out e
      omega

theorem questionTurns_bound (msg : Bytes) (k : Nat) (tbl : Table) (pos : Nat) :
    sectionTurns (decodeQuestion msg) k tbl pos ≤ msg.length - pos + 1 :=
  sectionTurns_bound _ _ (fun _ _ _ _ _ => decodeQuestion_progress) _ _ _

theorem recordTurns_bound (msg : Bytes) (opq : Bool) (k : Nat) (tbl : Table) (pos : Nat) :
    sectionTurns (fun t p => decodeRecord msg opq t p) k tbl pos ≤ msg.length - pos + 1 :=
  sectionTurns_bound _ _ (fun _ _ _ _ _ => decodeRecord_progress) _ _ _

/-- Character-string visits, following `decodeCharStrings` including errors. -/
def stringVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    if pos + 1 + octet msg pos ≤ limit then
      1 + stringVisits msg limit (pos + 1 + octet msg pos)
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

theorem stringVisits_bound (msg : Bytes) (limit pos : Nat) :
    stringVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction stringVisits msg limit pos <;> omega

/-- EDNS option-envelope visits, following `decodeOptions`. -/
def optionVisits (msg : Bytes) (limit pos : Nat) : Nat :=
  if _h : pos < limit then
    if pos + 4 + be16 msg (pos + 2) ≤ limit then
      1 + optionVisits msg limit (pos + 4 + be16 msg (pos + 2))
    else 1
  else 1
termination_by limit - pos
decreasing_by omega

theorem optionVisits_bound (msg : Bytes) (limit pos : Nat) :
    optionVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction optionVisits msg limit pos <;> omega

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

theorem bitmapVisits_bound (msg : Bytes) (limit pos : Nat) :
    bitmapVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction bitmapVisits msg limit pos <;> omega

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

theorem paramVisits_bound (msg : Bytes) (limit pos : Nat) :
    paramVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction paramVisits msg limit pos <;> omega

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

/-- Any octets, any declared section counts, either decompression profile.
No valid-input or successful-parse hypothesis hides malformed traffic. -/
theorem messageTurns_bound (opq : Bool) (msg : Bytes) :
    messageTurns opq msg ≤ 4 * (msg.length + 1) + 1 := by
  have hq : sectionTurns (decodeQuestion msg) (be16 msg 4) [] 12 ≤ msg.length + 1 :=
    Nat.le_trans (questionTurns_bound msg (be16 msg 4) [] 12)
      (Nat.add_le_add_right (Nat.sub_le _ _) _)
  have hr : ∀ k tbl pos, sectionTurns (fun t p => decodeRecord msg opq t p) k tbl pos ≤
      msg.length + 1 := fun k tbl pos => Nat.le_trans (recordTurns_bound msg opq k tbl pos)
        (Nat.add_le_add_right (Nat.sub_le _ _) _)
  have combine : ∀ {a b c : Nat}, a ≤ msg.length + 1 → b ≤ msg.length + 1 →
      c ≤ msg.length + 1 →
      1 + sectionTurns (decodeQuestion msg) (be16 msg 4) [] 12 + (a + (b + c)) ≤
        4 * (msg.length + 1) + 1 := by intros; omega
  unfold messageTurns
  split
  · omega
  · split
    · simpa only [Nat.add_zero] using combine (a := 0) (b := 0) (c := 0)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    · rename_i qs p tbl hqs
      have ha := hr (be16 msg 6) tbl p
      split
      · simpa only [Nat.add_zero] using combine ha (b := 0) (c := 0)
          (Nat.zero_le _) (Nat.zero_le _)
      · rename_i an p' tbl' han
        split
        · simpa only [Nat.add_zero] using combine ha (b := 0) (c := 0)
            (Nat.zero_le _) (Nat.zero_le _)
        · split
          · have hn := hr (be16 msg 8) tbl' p'
            simpa only [Nat.add_zero] using combine ha hn (c := 0) (Nat.zero_le _)
          · rename_i ns p'' tbl'' hns
            have hn := hr (be16 msg 8) tbl' p'
            split
            · simpa only [Nat.add_zero] using combine ha hn (c := 0) (Nat.zero_le _)
            · exact combine ha hn (hr (be16 msg 10) tbl'' p'')

#print axioms nameVisits_bound
#print axioms pointerProbes_bound
#print axioms suffixWork_bound
#print axioms decoded_suffix_work
#print axioms nameWork_bound
#print axioms readLabels_progress
#print axioms questionTurns_bound
#print axioms recordTurns_bound
#print axioms stringVisits_bound
#print axioms optionVisits_bound
#print axioms bitmapVisits_bound
#print axioms paramVisits_bound
#print axioms messageTurns_bound

end Dns.Work
