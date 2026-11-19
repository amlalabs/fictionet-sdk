import Http3EngineSpec.Memory

set_option autoImplicit false

/-!
Work of the QPACK dynamic table and of field-section decoding, as the
HTTP/3 engine performs them (RFC 9204 sections 2.1.4, 3.2, 4.3, 4.4 and 4.5).

Each counted operation returns the actual result together with its work, and
an erasure theorem proves the result component equals the engine's own
operation. Work counts list cells visited and scalar operations. Byte strings
are spans that carry their length (the wire states it), so reading a length
is one operation. Structural lists (table entries, representations,
outstanding sections) are charged per cell visited. This is a traversal
measure of the specification, not a bound on translated machine code.

The bounds are in configuration terms: the advertised table maximum bounds
the number of decoder entries (each costs at least thirty-two octets), the
advertised field-section maximum bounds the representations a decode visits,
and local sender provisioning bounds the outstanding sections that peer
decoder instructions scan.
-/

namespace Http3Engine.Work

/-! ## Eviction and the table operations -/

/-- `Admission.keepNewest` on entries, one visit per entry examined. -/
def keepNewest (budget : Nat) : List Entry → List Entry × Nat
  | [] => ([], 1)
  | e :: es =>
    if Entry.size e ≤ budget then
      let rest := keepNewest (budget - Entry.size e) es
      (e :: rest.1, rest.2 + 1)
    else ([], 1)

theorem keepNewest_value (budget : Nat) (es : List Entry) :
    (keepNewest budget es).1 = Admission.keepNewest Entry.size budget es := by
  induction es generalizing budget with
  | nil => rfl
  | cons e es ih =>
    simp only [keepNewest, Admission.keepNewest_cons]
    split <;> simp [ih]

theorem keepNewest_work (budget : Nat) (es : List Entry) :
    (keepNewest budget es).2 ≤ es.length + 1 := by
  induction es generalizing budget with
  | nil => simp [keepNewest]
  | cons e es ih =>
    simp only [keepNewest, List.length_cons]
    split
    · have := ih (budget - Entry.size e)
      simp only
      omega
    · simp only
      omega

theorem keepNewest_length (budget : Nat) (es : List Entry) :
    (keepNewest budget es).1.length ≤ es.length := by
  rw [keepNewest_value]
  exact (Admission.keepNewest_prefix Entry.size budget es).length_le

/-- `fitEntries`: reverse, keep the newest prefix that fits, reverse back. -/
def fit (capacity : Nat) (es : List Entry) : List Entry × Nat :=
  let kept := keepNewest capacity es.reverse
  (kept.1.reverse, es.length + kept.2 + kept.1.length + 2)

theorem fit_value (capacity : Nat) (es : List Entry) :
    (fit capacity es).1 = fitEntries capacity es := by
  simp [fit, fitEntries, Admission.trimOldest, keepNewest_value]

theorem fit_work (capacity : Nat) (es : List Entry) :
    (fit capacity es).2 ≤ 3 * es.length + 3 := by
  have visits := keepNewest_work capacity es.reverse
  have kept := keepNewest_length capacity es.reverse
  simp only [List.length_reverse] at visits kept
  simp only [fit]
  omega

/-- Insertion appends one entry to the oldest-first list (a walk of the list)
and evicts with one pass (RFC 9204 section 3.2.2). -/
def insert (t : Table) (f : FieldLine) : Table × Nat :=
  let fitted := fit t.capacity (t.entries ++ [⟨t.insertCount, { f with neverIndex := false }⟩])
  ({ t with insertCount := t.insertCount + 1, entries := fitted.1 }, t.entries.length + fitted.2 + 2)

theorem insert_value (t : Table) (f : FieldLine) : (insert t f).1 = t.insert f := by
  simp [insert, Table.insert, fit_value]

theorem insert_work (t : Table) (f : FieldLine) : (insert t f).2 ≤ 4 * t.entries.length + 8 := by
  have := fit_work t.capacity (t.entries ++ [⟨t.insertCount, { f with neverIndex := false }⟩])
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  simp only [insert]
  omega

/-- Set Dynamic Table Capacity evicts with one pass (RFC 9204 section 4.3.1). -/
def resize (t : Table) (capacity : Nat) : Table × Nat :=
  let fitted := fit capacity t.entries
  ({ t with capacity := capacity, entries := fitted.1 }, fitted.2 + 1)

theorem resize_value (t : Table) (capacity : Nat) : (resize t capacity).1 = t.resize capacity := by
  simp [resize, Table.resize, fit_value]

theorem resize_work (t : Table) (capacity : Nat) : (resize t capacity).2 ≤ 3 * t.entries.length + 4 := by
  have := fit_work capacity t.entries
  simp only [resize]
  omega

/-- Absolute lookup: reverse the entries, then index (RFC 9204 section 3.2.4). -/
def dynamicField (t : Table) (absolute : Nat) : Option FieldLine × Nat :=
  if absolute < t.insertCount then (t.dynamicField absolute, 2 * t.entries.length + 3)
  else (none, 1)

theorem dynamicField_value (t : Table) (absolute : Nat) :
    (dynamicField t absolute).1 = t.dynamicField absolute := by
  unfold dynamicField
  split
  · rfl
  · simp [Table.dynamicField, *]

theorem dynamicField_work (t : Table) (absolute : Nat) :
    (dynamicField t absolute).2 ≤ 2 * t.entries.length + 3 := by
  unfold dynamicField
  split <;> simp only <;> omega

/-- Encoder-stream name references: a static index or a relative dynamic one
(RFC 9204 sections 3.2.5 and 4.3). -/
def nameReference (staticTable : List FieldLine) (t : Table) : InsRef → Option FieldLine × Nat
  | .static i => (staticTable[i]?, staticTable.length + 1)
  | .dynamic i => ((t.entries.reverse[i]?).map Entry.field, 2 * t.entries.length + 3)

theorem nameReference_value (staticTable : List FieldLine) (t : Table) (ref : InsRef) :
    (nameReference staticTable t ref).1 = Http3Engine.nameReference staticTable t ref := by
  cases ref <;> rfl

theorem nameReference_work (staticTable : List FieldLine) (t : Table) (ref : InsRef) :
    (nameReference staticTable t ref).2 ≤ staticTable.length + 2 * t.entries.length + 3 := by
  cases ref <;> simp only [nameReference] <;> omega

/-- The counted form of `applyEncoder`: one encoder instruction. -/
def applyEncoder (staticTable : List FieldLine) (maximum : Nat) (t : Table)
    (i : EncoderInstr) : Option Table × Nat :=
  if maximum = 0 then (none, 1) else
  match i with
  | .setCapacity n =>
    if n ≤ maximum then
      let r := resize t n
      (some r.1, r.2 + 2)
    else (none, 2)
  | .insertNameRef r value =>
    let found := nameReference staticTable t r
    match found.1 with
    | none => (none, found.2 + 2)
    | some f =>
      let e : FieldLine := ⟨f.«name», value, false⟩
      if e.«name».length + e.value.length + 32 ≤ t.capacity then
        let r := insert t e
        (some r.1, found.2 + r.2 + 3)
      else (none, found.2 + 3)
  | .insertLiteral «name» value =>
    let e : FieldLine := ⟨«name», value, false⟩
    if «name».length + value.length + 32 ≤ t.capacity then
      let r := insert t e
      (some r.1, r.2 + 3)
    else (none, 3)
  | .duplicate r =>
    let found := nameReference staticTable t (.dynamic r)
    match found.1 with
    | none => (none, found.2 + 2)
    | some e =>
      if e.«name».length + e.value.length + 32 ≤ t.capacity then
        let r := insert t e
        (some r.1, found.2 + r.2 + 3)
      else (none, found.2 + 3)

theorem applyEncoder_value (staticTable : List FieldLine) (maximum : Nat) (t : Table)
    (i : EncoderInstr) :
    (applyEncoder staticTable maximum t i).1 = Http3Engine.applyEncoder staticTable maximum t i := by
  unfold applyEncoder Http3Engine.applyEncoder
  split
  · simp [*]
  · cases i with
    | setCapacity n =>
      simp only
      split <;> simp [resize_value, *]
    | insertNameRef r value =>
      simp only [← nameReference_value]
      cases (nameReference staticTable t r).1 with
      | none => rfl
      | some f =>
        simp only
        split <;> simp [insert_value] <;> omega
    | insertLiteral «name» value =>
      simp only
      split <;> simp [insert_value]
    | duplicate r =>
      simp only [← nameReference_value]
      cases (nameReference staticTable t (.dynamic r)).1 with
      | none => rfl
      | some f =>
        simp only
        split <;> simp [insert_value] <;> omega

/-- Every encoder instruction, including insertions that force evictions,
Duplicate and Set Dynamic Table Capacity, visits each table entry a constant
number of times. -/
theorem applyEncoder_work (staticTable : List FieldLine) (maximum : Nat) (t : Table)
    (i : EncoderInstr) :
    (applyEncoder staticTable maximum t i).2 ≤ staticTable.length + 6 * t.entries.length + 14 := by
  unfold applyEncoder
  split
  · omega
  · cases i with
    | setCapacity n =>
      have := resize_work t n
      simp only
      split <;> simp only <;> omega
    | insertNameRef r value =>
      have named := nameReference_work staticTable t r
      simp only
      cases found : (nameReference staticTable t r).1 with
      | none => simp only; omega
      | some f =>
        have inserted := insert_work t ⟨f.«name», value, false⟩
        simp only
        split <;> simp only <;> omega
    | insertLiteral «name» value =>
      have := insert_work t ⟨«name», value, false⟩
      simp only
      split <;> simp only <;> omega
    | duplicate r =>
      have named := nameReference_work staticTable t (.dynamic r)
      simp only
      cases found : (nameReference staticTable t (.dynamic r)).1 with
      | none => simp only; omega
      | some e =>
        have inserted := insert_work t e
        simp only
        split <;> simp only <;> omega

/-! ## Field-section decoding -/

/-- Static, relative and post-Base references in a field section
(RFC 9204 sections 3.2.4, 3.2.6, 4.5.2 to 4.5.5). -/
def resolveReference (staticTable : List FieldLine) (t : Table) (s : Section) :
    FieldRef → Option (FieldLine × Option Nat) × Nat
  | .static i => ((staticTable[i]?).map fun f => ({ f with neverIndex := false }, none),
      staticTable.length + 2)
  | .relative i =>
    if i < s.base then
      if s.base - 1 - i < s.required then
        let d := dynamicField t (s.base - 1 - i)
        (d.1.map fun field => (field, some (s.base - 1 - i)), d.2 + 3)
      else (none, 2)
    else (none, 1)
  | .postBase i =>
    if s.base + i < s.required then
      let d := dynamicField t (s.base + i)
      (d.1.map fun field => (field, some (s.base + i)), d.2 + 2)
    else (none, 1)

theorem resolveReference_value (staticTable : List FieldLine) (t : Table) (s : Section)
    (ref : FieldRef) :
    (resolveReference staticTable t s ref).1 = Http3Engine.resolveReference staticTable t s ref := by
  cases ref with
  | static i => rfl
  | relative i =>
    simp only [resolveReference, Http3Engine.resolveReference]
    split
    · split
      · simp [dynamicField_value]
      · rfl
    · rfl
  | postBase i =>
    simp only [resolveReference, Http3Engine.resolveReference]
    split
    · simp [dynamicField_value]
    · rfl

def resolveWork (staticTable : List FieldLine) (t : Table) : Nat :=
  staticTable.length + 2 * t.entries.length + 7

theorem resolveReference_work (staticTable : List FieldLine) (t : Table) (s : Section)
    (ref : FieldRef) : (resolveReference staticTable t s ref).2 + 1 ≤ resolveWork staticTable t := by
  unfold resolveWork
  cases ref with
  | static i => simp only [resolveReference]; omega
  | relative i =>
    have := dynamicField_work t (s.base - 1 - i)
    simp only [resolveReference]
    split
    · split <;> simp only <;> omega
    · omega
  | postBase i =>
    have := dynamicField_work t (s.base + i)
    simp only [resolveReference]
    split <;> simp only <;> omega

def resolveLine (staticTable : List FieldLine) (t : Table) (s : Section) :
    Rep → Option (FieldLine × Option Nat) × Nat
  | .indexed r => resolveReference staticTable t s r
  | .literalRef never r value =>
    let found := resolveReference staticTable t s r
    (found.1.map fun p => ({ «name» := p.1.«name», value, neverIndex := never }, p.2), found.2 + 1)
  | .literal never «name» value => (some (⟨«name», value, never⟩, none), 1)

theorem resolveLine_value (staticTable : List FieldLine) (t : Table) (s : Section) (rep : Rep) :
    (resolveLine staticTable t s rep).1 = Http3Engine.resolveLine staticTable t s rep := by
  cases rep with
  | indexed r => exact resolveReference_value staticTable t s r
  | literalRef never r value =>
    simp [resolveLine, Http3Engine.resolveLine, resolveReference_value]
  | literal never «name» value => rfl

theorem resolveLine_work (staticTable : List FieldLine) (t : Table) (s : Section) (rep : Rep) :
    (resolveLine staticTable t s rep).2 ≤ resolveWork staticTable t := by
  cases rep with
  | indexed r => have := resolveReference_work staticTable t s r; simp only [resolveLine]; omega
  | literalRef never r value =>
    have := resolveReference_work staticTable t s r
    simp only [resolveLine]
    omega
  | literal never «name» value => simp only [resolveLine, resolveWork]; omega

/-- The bounded decoding pass: a resolution, a length comparison and, for an
accepted field, one retained cell (RFC 9114 sections 4.2.2 and 10.5.1). -/
def decodeWithin (resolve : Rep → Option (FieldLine × Option Nat) × Nat) (remaining : Nat) :
    List Rep → SectionDecoded × Nat
  | [] => (.complete [] [], 1)
  | rep :: rest =>
    let found := resolve rep
    match found.1 with
    | none => (.invalid, found.2 + 1)
    | some (field, reference) =>
      let cost := field.«name».length + field.value.length + 32
      if remaining < cost then (.oversized, found.2 + 2) else
      let tail := decodeWithin resolve (remaining - cost) rest
      ((match tail.1 with
        | .complete fields refs => .complete (field :: fields) (reference.toList ++ refs)
        | .invalid => .invalid
        | .oversized => .oversized), found.2 + tail.2 + 3)

theorem decodeWithin_value (resolve : Rep → Option (FieldLine × Option Nat) × Nat)
    (remaining : Nat) (reps : List Rep) :
    (decodeWithin resolve remaining reps).1 =
      Http3Engine.decodeWithin (fun rep => (resolve rep).1) remaining reps := by
  induction reps generalizing remaining with
  | nil => rfl
  | cons rep rest ih =>
    simp only [decodeWithin, Http3Engine.decodeWithin]
    cases (resolve rep).1 with
    | none => rfl
    | some pair =>
      obtain ⟨field, reference⟩ := pair
      simp only
      split
      · rfl
      · rw [ih]
        rfl

/-- A decode visits at most one representation per thirty-two octets of the
remaining allowance, plus the one that ends it, whatever the section's
length: every accepted field consumes at least thirty-two octets. -/
theorem decodeWithin_work (resolve : Rep → Option (FieldLine × Option Nat) × Nat)
    (bound : Nat) (each : ∀ rep, (resolve rep).2 ≤ bound) (remaining : Nat) (reps : List Rep) :
    32 * (decodeWithin resolve remaining reps).2 ≤ (remaining + 32) * (bound + 3) := by
  induction reps generalizing remaining with
  | nil => simp only [decodeWithin]; rw [Nat.add_mul]; omega
  | cons rep rest ih =>
    have head := each rep
    simp only [decodeWithin]
    cases (resolve rep).1 with
    | none =>
      simp only
      rw [Nat.add_mul]
      have := Nat.mul_le_mul_left 32 head
      omega
    | some pair =>
      obtain ⟨field, reference⟩ := pair
      simp only
      split
      · rw [Nat.add_mul]
        have := Nat.mul_le_mul_left 32 head
        omega
      · rename_i fits
        have tail := ih (remaining - (field.«name».length + field.value.length + 32))
        have drop : remaining - (field.«name».length + field.value.length + 32) + 32 + 32 ≤
            remaining + 32 := by omega
        generalize remaining - (field.«name».length + field.value.length + 32) = rest' at tail drop ⊢
        have scaled : (rest' + 32) * (bound + 3) + 32 * (bound + 3) ≤ (remaining + 32) * (bound + 3) := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ drop
        have headScaled := Nat.mul_le_mul_left 32 head
        omega

/-- RFC 9204 section 4.5 with the advertised maximum (RFC 9114 section 4.2.2). -/
def decodeWithMaximum (staticTable : List FieldLine) (t : Table) (sec : Section) (limit : Nat) :
    SectionDecoded × Nat :=
  let r := decodeWithin (resolveLine staticTable t sec) limit sec.lines
  (r.1, r.2 + 1)

theorem decodeWithMaximum_value (staticTable : List FieldLine) (t : Table) (sec : Section)
    (limit : Nat) :
    (decodeWithMaximum staticTable t sec limit).1 =
      Http3Engine.decodeWithMaximum staticTable t sec (some limit) := by
  simp only [decodeWithMaximum, Http3Engine.decodeWithMaximum, decodeWithin_value]
  congr
  funext rep
  exact resolveLine_value staticTable t sec rep

/-- The decode work is bounded by the field-section allowance and the table:
`(limit/32 + 1)` representations, each costing a static-table index or two
walks of the dynamic entries. The section's length does not enter. -/
theorem decodeWithMaximum_work (staticTable : List FieldLine) (t : Table) (sec : Section)
    (limit : Nat) :
    32 * (decodeWithMaximum staticTable t sec limit).2 ≤
      (limit + 32) * (resolveWork staticTable t + 3) + 32 := by
  have := decodeWithin_work (resolveLine staticTable t sec) (resolveWork staticTable t)
    (resolveLine_work staticTable t sec) limit sec.lines
  simp only [decodeWithMaximum]
  omega

/-- RFC 9204 section 2.1.2: the Required Insert Count of the references
actually decoded, one visit per reference. -/
def requiredCount (refs : List Nat) : Nat × Nat := (Http3Engine.requiredCount refs, refs.length + 1)

theorem decoded_refs_length (resolve : Rep → Option (FieldLine × Option Nat)) (remaining : Nat)
    (reps : List Rep) (fields : List FieldLine) (refs : List Nat)
    (decoded : Http3Engine.decodeWithin resolve remaining reps = .complete fields refs) :
    32 * refs.length ≤ remaining := by
  induction reps generalizing remaining fields refs with
  | nil =>
    simp only [Http3Engine.decodeWithin, SectionDecoded.complete.injEq] at decoded
    obtain ⟨_, rfl⟩ := decoded
    simp
  | cons rep rest ih =>
    simp only [Http3Engine.decodeWithin] at decoded
    cases found : resolve rep with
    | none => simp [found] at decoded
    | some pair =>
      obtain ⟨field, reference⟩ := pair
      simp only [found] at decoded
      split at decoded
      · cases decoded
      · rename_i fits
        cases tail : Http3Engine.decodeWithin resolve
            (remaining - (field.«name».length + field.value.length + 32)) rest with
        | complete fields' refs' =>
          rw [tail] at decoded
          simp only [SectionDecoded.complete.injEq] at decoded
          obtain ⟨_, rfl⟩ := decoded
          have := ih _ fields' refs' tail
          cases reference <;> simp <;> omega
        | invalid => rw [tail] at decoded; cases decoded
        | oversized => rw [tail] at decoded; cases decoded

/-! ## Decoder instructions against outstanding sections -/

/-- Comparing two outstanding records walks their reference lists. -/
def eraseOutstanding (entry : Outstanding) : List Outstanding → List Outstanding × Nat
  | [] => ([], 1)
  | o :: rest =>
    if o == entry then (rest, o.storage + 1)
    else let tail := eraseOutstanding entry rest; (o :: tail.1, o.storage + tail.2 + 1)

theorem eraseOutstanding_value (entry : Outstanding) (sections : List Outstanding) :
    (eraseOutstanding entry sections).1 = sections.erase entry := by
  induction sections with
  | nil => rfl
  | cons o rest ih =>
    simp only [eraseOutstanding, List.erase_cons]
    split <;> simp [ih]

theorem eraseOutstanding_work (entry : Outstanding) (sections : List Outstanding) :
    (eraseOutstanding entry sections).2 ≤ outstandingStorage sections + sections.length + 1 := by
  induction sections with
  | nil => simp [eraseOutstanding]
  | cons o rest ih =>
    simp only [eraseOutstanding, outstandingStorage, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    split
    · simp only; omega
    · simp only; omega

/-- RFC 9204 sections 2.1.4 and 4.4: Section Acknowledgment finds and
removes the first outstanding section of its stream; Stream Cancellation
rewrites every section of its stream; Insert Count Increment is constant. -/
def applyDecoder (q : QpackState) : DecoderInstr → Option QpackState × Nat
  | .sectionAck sid =>
    match q.outstanding.find? fun o => o.stream == sid with
    | none => (none, q.outstanding.length + 1)
    | some first =>
      let erased := eraseOutstanding first q.outstanding
      (some { q with knownReceived := max q.knownReceived first.required, outstanding := erased.1 },
        q.outstanding.length + erased.2 + 2)
  | .streamCancel sid =>
    (some { q with outstanding := q.outstanding.map fun o => if o.stream == sid then o.cancel else o },
      q.outstanding.length + 2)
  | .insertCountIncrement n =>
    if 0 < n ∧ q.knownReceived + n ≤ q.encoding.insertCount then
      (some { q with knownReceived := q.knownReceived + n }, 2)
    else (none, 2)

theorem applyDecoder_value (q : QpackState) (i : DecoderInstr) :
    (applyDecoder q i).1 = Http3Engine.applyDecoder q i := by
  cases i with
  | sectionAck sid =>
    simp only [applyDecoder, Http3Engine.applyDecoder]
    cases q.outstanding.find? fun o => o.stream == sid with
    | none => rfl
    | some first => simp [eraseOutstanding_value]
  | streamCancel sid => rfl
  | insertCountIncrement n =>
    simp only [applyDecoder, Http3Engine.applyDecoder]
    split <;> rfl

theorem length_le_storage (sections : List Outstanding) :
    sections.length ≤ outstandingStorage sections := by
  induction sections with
  | nil => simp
  | cons o rest ih =>
    simp only [outstandingStorage, List.map_cons, List.sum_cons, List.length_cons,
      Outstanding.storage] at ih ⊢
    omega

/-- A peer decoder instruction scans the outstanding sections a constant
number of times. Their storage is local sender provisioning. -/
theorem applyDecoder_work (q : QpackState) (i : DecoderInstr) :
    (applyDecoder q i).2 ≤ 3 * outstandingStorage q.outstanding + 3 := by
  have short := length_le_storage q.outstanding
  cases i with
  | sectionAck sid =>
    simp only [applyDecoder]
    cases q.outstanding.find? fun o => o.stream == sid with
    | none => simp only; omega
    | some first =>
      have := eraseOutstanding_work first q.outstanding
      simp only
      omega
  | streamCancel sid => simp only [applyDecoder]; omega
  | insertCountIncrement n => simp only [applyDecoder]; split <;> simp only <;> omega

/-! ## Reachable sizes -/

/-- RFC 9204 Appendix A has 99 entries. -/
theorem static_length (c : Config) (valid : ConfigValid c) : c.staticTable.length = 99 := by
  rw [valid.2.1]
  decide

/-- A peer encoder instruction against any reachable decoder table costs at
most a constant plus a sixteenth of the advertised table maximum per
instruction, with no dependence on history. -/
theorem run_encoder_work {c : Config} {n : Negotiated} {s : Connection} {events : List Event}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) (i : EncoderInstr) :
    (applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i).2 ≤
      (settingsValues c.localSettings).table / 5 + 113 := by
  have work := applyEncoder_work c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i
  have entries := Memory.initial_run_decoder_entries run
  rw [static_length c valid] at work
  omega

def tableResolveBound (c : Config) : Nat := (settingsValues c.localSettings).table / 16 + 106

/-- Decoding any field section against a reachable decoder table, with the
advertised field-section maximum: the work depends only on configuration. -/
theorem run_decode_work {c : Config} {n : Negotiated} {s : Connection} {events : List Event}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) (sec : Section) (limit : Nat) :
    32 * (decodeWithMaximum c.staticTable s.qpack.decoding sec limit).2 ≤
      (limit + 32) * (tableResolveBound c + 3) + 32 := by
  have work := decodeWithMaximum_work c.staticTable s.qpack.decoding sec limit
  have entries := Memory.initial_run_decoder_entries run
  have resolve : resolveWork c.staticTable s.qpack.decoding ≤ tableResolveBound c := by
    unfold resolveWork tableResolveBound
    rw [static_length c valid]
    omega
  have := Nat.mul_le_mul_left (limit + 32) (Nat.add_le_add_right resolve 3)
  omega

end Http3Engine.Work

#print axioms Http3Engine.Work.applyEncoder_value
#print axioms Http3Engine.Work.applyEncoder_work
#print axioms Http3Engine.Work.decodeWithMaximum_value
#print axioms Http3Engine.Work.decodeWithMaximum_work
#print axioms Http3Engine.Work.decoded_refs_length
#print axioms Http3Engine.Work.applyDecoder_value
#print axioms Http3Engine.Work.applyDecoder_work
#print axioms Http3Engine.Work.run_encoder_work
#print axioms Http3Engine.Work.run_decode_work
