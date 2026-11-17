import Http2EngineSpec.HpackTableMemory
import Http2EngineSpec.HpackSender
import Http2EngineSpec.HpackTraversalWork

namespace Hpack.Sender

open Http2Spec.Interface.Satisfiable (contEnc intEnc)

theorem cont_length (value : Nat) : (contEnc value).length ≤ value + 1 := by
  induction value using Nat.strongRecOn with
  | _ value ih =>
    rw [contEnc]
    split
    · simp
    · have smaller : value / 128 < value := by omega
      have bound := ih (value / 128) smaller
      simp only [List.length_cons]
      omega

theorem integer_length (bits flags value : Nat) :
    (intEnc bits flags value).length ≤ value + 2 := by
  unfold intEnc
  split
  · simp
  · have bound := cont_length (value - (2 ^ bits - 1))
    simp only [List.length_cons]
    omega

theorem huffman_bits_upper (bytes : Bytes) :
    (Fictionet.Spec.Huffman.huffBits bytes).length ≤ 30 * bytes.length := by
  have symbol : ∀ byte : UInt8,
      (Fictionet.Spec.Huffman.symBits (Fictionet.Spec.Huffman.octetSym byte)).length ≤ 30 := by
    intro byte
    have all : ∀ i : Fin 256,
        (Fictionet.Spec.Huffman.codeTable.getD i.val (0, 0)).2 ≤ 30 := by decide +kernel
    simpa only [Fictionet.Spec.Huffman.symBits, Fictionet.Spec.Huffman.length_bitsOf,
      Fictionet.Spec.Huffman.code, Fictionet.Spec.Huffman.octetSym] using
      all ⟨byte.toNat, byte.toNat_lt⟩
  induction bytes with
  | nil => simp [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits]
  | cons byte bytes ih =>
    have head := symbol byte
    simp only [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits,
      List.map_cons, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem huffman_length {decoded encoded : Bytes} (wire : HuffDecodes encoded decoded) :
    encoded.length ≤ 4 * decoded.length := by
  obtain ⟨padding, bits, valid⟩ := wire
  have bound := huffman_bits_upper decoded
  have lengths := congrArg List.length bits
  rw [Fictionet.Spec.Huffman.length_octetsBits, List.length_append] at lengths
  have short : padding.length ≤ 7 := valid.1
  omega

theorem string_length {decoded encoded : Bytes} (wire : StringWire decoded encoded) :
    encoded.length ≤ 8 * decoded.length + 2 := by
  obtain ⟨huffman, data, payload, rfl⟩ := wire
  have header := integer_length 7 (if huffman then 1 else 0) data.length
  simp only [List.length_append]
  cases huffman with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at payload; subst data; omega
  | true => have bound := huffman_length payload; omega

def fieldOctets (field : Field) : Nat := field.name.length + field.value.length

def decodedOctets (fields : List Decoded) : Nat :=
  (fields.map (fun field => fieldOctets field.field)).sum

def inputOctets (fields : List Input) : Nat :=
  (fields.map (fun field => fieldOctets field.field)).sum

def instructionLimit (limit : Nat) : Nat := limit + 65

theorem lookup_index {ctx : Ctx} {index : Nat} {field : Field} {limit : Nat}
    (bounded : Memory.Bounded limit ctx) (found : lookup ctx.table index = some field) :
    index ≤ limit + 61 := by
  have allocation := Memory.allocation_bound bounded
  unfold lookup at found
  split at found
  · cases found
  · rename_i positive
    obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp found
    simp only [List.length_append, staticTable_length] at fits
    omega

/-- Each canonical representation has bounded encoding work and wire length.
    Indexed names are charged against the current table; string payloads are
    charged against the field actually appended by the real HPACK step. -/
theorem representation_length {ctx next : Ctx} {rep : Rep} {out : Option Decoded}
    {bytes : Bytes} {limit : Nat} (bounded : Memory.Bounded limit ctx)
    (wire : RepWire rep bytes) (stepped : step ctx rep = some (out, next)) :
    bytes.length ≤ instructionLimit limit + 8 * decodedOctets out.toList := by
  cases rep with
  | indexed index =>
    obtain ⟨_, rfl⟩ := wire
    cases found : lookup ctx.table index with
    | none => simp [step, found] at stepped
    | some field =>
      have indexBound := lookup_index bounded found
      have header := integer_length 7 1 index
      simp only [step, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      unfold instructionLimit
      omega
  | sizeUpdate size =>
    subst bytes
    simp only [step] at stepped
    split at stepped
    · rename_i fits
      have limitBound := bounded.2.2.1
      have header := integer_length 5 1 size
      unfold instructionLimit
      omega
    · cases stepped
  | literal kind source value =>
    cases source with
    | literal nm =>
      obtain ⟨encodedName, encodedValue, names, values, rfl⟩ := wire
      have nameBound := string_length names
      have valueBound := string_length values
      have header : (intEnc kind.prefixBits kind.pattern 0).length = 1 := by
        cases kind <;> rfl
      simp only [step, Option.map_some, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      simp only [List.length_append, header, decodedOctets, Option.toList_some,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        fieldOctets, instructionLimit]
      omega
    | index index =>
      obtain ⟨_, encoded, str, rfl⟩ := wire
      have valueBound := string_length str
      have header := integer_length kind.prefixBits kind.pattern index
      cases found : lookup ctx.table index with
      | none => simp [step, found] at stepped
      | some field =>
        have indexBound := lookup_index bounded found
        simp only [step, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at stepped
        obtain ⟨rfl, rfl⟩ := stepped
        simp only [List.length_append, decodedOctets, Option.toList_some,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          fieldOctets, instructionLimit]
        omega

theorem block_length {ctx next : Ctx} {reps : List Rep} {out : List Decoded}
    {bytes : Bytes} {limit : Nat} (bounded : Memory.Bounded limit ctx)
    (wire : BlockWire reps bytes) (ran : run ctx reps = some (out, next)) :
    bytes.length ≤ instructionLimit limit * reps.length + 8 * decodedOctets out := by
  induction reps generalizing ctx out bytes with
  | nil => subst bytes; simp
  | cons rep reps ih =>
    obtain ⟨first, rest, rfl, head, tail⟩ := wire
    simp only [run, Option.bind_eq_bind] at ran
    cases stepped : step ctx rep with
    | none => simp [stepped] at ran
    | some result =>
      obtain ⟨field, mid⟩ := result
      simp only [stepped, Option.bind_some] at ran
      cases restRun : run mid reps with
      | none => simp [restRun] at ran
      | some result =>
        obtain ⟨fields, final⟩ := result
        simp only [restRun, Option.bind_some] at ran
        obtain ⟨rfl, rfl⟩ := ran
        have firstBound := representation_length bounded head stepped
        have restBound := ih (Memory.step_bounded bounded stepped) tail restRun
        simp only [List.length_append, List.length_cons, Nat.mul_succ, decodedOctets,
          List.map_append, List.sum_append, Nat.mul_add] at firstBound restBound ⊢
        omega

theorem step_count {ctx next : Ctx} {rep : Rep} {out : Option Decoded}
    (stepped : step ctx rep = some (out, next)) :
    out.toList.length + (if rep.isSizeUpdate then 1 else 0) = 1 := by
  cases rep with
  | indexed index =>
    cases found : lookup ctx.table index <;> simp [step, found] at stepped
    obtain ⟨rfl, rfl⟩ := stepped
    rfl
  | sizeUpdate size =>
    simp only [step] at stepped
    split at stepped
    · cases stepped; rfl
    · cases stepped
  | literal kind source value =>
    cases source with
    | literal nm =>
      simp only [step, Option.map_some, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      rfl
    | index index =>
      cases found : lookup ctx.table index <;> simp [step, found] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      rfl

theorem run_count {ctx next : Ctx} {reps : List Rep} {out : List Decoded}
    (ran : run ctx reps = some (out, next)) :
    reps.length = out.length + (reps.filter Rep.isSizeUpdate).length := by
  induction reps generalizing ctx out with
  | nil => simp only [run, Option.some.injEq, Prod.mk.injEq] at ran; obtain ⟨rfl, rfl⟩ := ran; rfl
  | cons rep reps ih =>
    simp only [run, Option.bind_eq_bind] at ran
    cases stepped : step ctx rep with
    | none => simp [stepped] at ran
    | some result =>
      obtain ⟨field, mid⟩ := result
      simp only [stepped, Option.bind_some] at ran
      cases restRun : run mid reps with
      | none => simp [restRun] at ran
      | some result =>
        obtain ⟨fields, final⟩ := result
        simp only [restRun, Option.bind_some] at ran
        obtain ⟨rfl, rfl⟩ := ran
        have count := step_count stepped
        have rest := ih restRun
        simp only [List.length_cons, List.length_append, List.filter_cons]
        cases updated : rep.isSizeUpdate <;>
          simp only [updated, Bool.false_eq_true, ↓reduceIte, List.length_cons] at count ⊢ <;> omega

theorem fields_octets_agree (out : List Decoded) (fields : List Input)
    (count : out.length = fields.length)
    (same : ∀ pair ∈ out.zip fields, pair.1.field = pair.2.field) :
    decodedOctets out = inputOctets fields := by
  induction out generalizing fields with
  | nil => cases fields <;> simp_all [decodedOctets, inputOctets]
  | cons first rest ih =>
    cases fields with
    | nil => simp at count
    | cons field fields =>
      have head := same (first, field) (by simp)
      have tail := ih fields (by simpa using count)
        (fun pair member => same pair (by simp [member]))
      simp only [decodedOctets, inputOctets, List.map_cons, List.sum_cons] at tail ⊢
      rw [head, tail]

/-- Sender wire size is bounded by the offered fields and the permitted
    dynamic table capacity. No encoded-size limit is assumed: the bound
    follows from canonical integer production and the two-update policy. -/
theorem Writes.length_bound {ctx next : Ctx} {fields : List Input} {bytes : Bytes}
    {limit : Nat} (bounded : Memory.Bounded limit ctx)
    (written : Writes ctx fields bytes next) :
    bytes.length ≤ instructionLimit limit * (fields.length + 2) + 8 * inputOctets fields := by
  obtain ⟨reps, wire, updates, _, _, out, mid, ran, _, count, same⟩ := written
  have bound := block_length bounded wire ran
  have repsCount := run_count ran
  have octets := fields_octets_agree out fields count (fun pair member => (same pair member).1)
  have countBound : reps.length ≤ fields.length + 2 := by omega
  have multiplied := Nat.mul_le_mul_left (instructionLimit limit) countBound
  rw [octets] at bound
  omega

theorem literal_input_le {ctx next : Ctx} {rep : Rep} {out : Option Decoded}
    (stepped : step ctx rep = some (out, next)) :
    Hpack.Work.literalOctets rep ≤ decodedOctets out.toList := by
  cases rep with
  | indexed index => simp [Hpack.Work.literalOctets]
  | sizeUpdate size => simp [Hpack.Work.literalOctets]
  | literal kind source value =>
    cases source with
    | literal nm =>
      simp only [step, Option.map_some, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      simp [Hpack.Work.literalOctets, decodedOctets, fieldOctets]
    | index index =>
      cases found : lookup ctx.table index <;> simp [step, found] at stepped
      obtain ⟨rfl, rfl⟩ := stepped
      simp [Hpack.Work.literalOctets, decodedOctets, fieldOctets]

theorem run_literal_le {ctx next : Ctx} {reps : List Rep} {out : List Decoded}
    (ran : run ctx reps = some (out, next)) :
    (reps.map Hpack.Work.literalOctets).sum ≤ decodedOctets out := by
  induction reps generalizing ctx out with
  | nil => simp
  | cons rep reps ih =>
    simp only [run, Option.bind_eq_bind] at ran
    cases stepped : step ctx rep with
    | none => simp [stepped] at ran
    | some result =>
      obtain ⟨field, mid⟩ := result
      simp only [stepped, Option.bind_some] at ran
      cases restRun : run mid reps with
      | none => simp [restRun] at ran
      | some result =>
        obtain ⟨fields, final⟩ := result
        simp only [restRun, Option.bind_some] at ran
        obtain ⟨rfl, rfl⟩ := ran
        have head := literal_input_le stepped
        have tail := ih restRun
        simp only [List.map_cons, List.sum_cons, decodedOctets, List.map_append,
          List.sum_append] at head tail ⊢
        omega

/-- Every permitted sender execution has a counted HPACK run using the actual
    instruction step. Its result ends at the promised context, and its work
    depends only on offered field octets and the table capacity. -/
theorem Writes.work_bound {ctx next : Ctx} {fields : List Input} {bytes : Bytes}
    {limit : Nat} (bounded : Memory.Bounded limit ctx)
    (written : Writes ctx fields bytes next) :
    ∃ reps, BlockWire reps bytes ∧
      (Hpack.Work.runWork ctx reps).1.map (fun result => result.2.endBlock) = some next ∧
      (Hpack.Work.runWork ctx reps).2 ≤
        Hpack.Work.perInstruction limit * (fields.length + 2) + 2 * inputOctets fields + 1 := by
  obtain ⟨reps, wire, updates, _, _, out, mid, ran, rfl, count, same⟩ := written
  have work := Hpack.Work.run_work_bound bounded reps
  have repsCount := run_count ran
  have literals := run_literal_le ran
  have octets := fields_octets_agree out fields count (fun pair member => (same pair member).1)
  have countBound : reps.length ≤ fields.length + 2 := by omega
  have multiplied := Nat.mul_le_mul_left (Hpack.Work.perInstruction limit) countBound
  rw [octets] at literals
  refine ⟨reps, wire, ?_, ?_⟩
  · rw [Hpack.Work.runWork_result, ran]
    rfl
  · omega

#print axioms representation_length
#print axioms block_length
#print axioms Writes.length_bound
#print axioms Writes.work_bound

end Hpack.Sender
