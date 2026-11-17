import Http2EngineSpec.ContextMemory

namespace Hpack.Work

/-- Work returned by the eviction operation used by HPACK is linear in the
    stored table's RFC allocation measure, even for an initially oversized
    table. A field contributes its name/value octets and entry overhead. -/
theorem eviction_work (limit : Nat) (table : List Field) :
    (evictPrefix limit table).2 ≤ tableSize table + 1 := by
  induction table generalizing limit with
  | nil => simp [evictPrefix, tableSize]
  | cons field rest ih =>
    simp only [evictPrefix]
    split
    · have bound := ih (limit - entrySize field)
      simp only [tableSize, List.map_cons, List.sum_cons] at bound ⊢
      omega
    · simp only [tableSize, List.map_cons, List.sum_cons]
      omega

/-- Eviction preserves field order and removes an oldest suffix. -/
theorem eviction_prefix (limit : Nat) (table : List Field) :
    ∃ removed, table = evictTo limit table ++ removed := by
  induction table generalizing limit with
  | nil => exact ⟨[], rfl⟩
  | cons field rest ih =>
    simp only [evictTo, evictPrefix]
    split
    · obtain ⟨removed, same⟩ := ih (limit - entrySize field)
      exact ⟨removed, congrArg (List.cons field) same⟩
    · exact ⟨field :: rest, rfl⟩

/-- If any field is removed, the next oldest candidate would exceed the
    capacity. This and `eviction_prefix` characterize RFC 7541 eviction. -/
theorem eviction_maximal (limit : Nat) (table : List Field) :
    ∀ field rest, table = evictTo limit table ++ field :: rest →
      limit < tableSize (evictTo limit table) + entrySize field := by
  induction table generalizing limit with
  | nil => simp [evictTo, evictPrefix]
  | cons head tail ih =>
    unfold evictTo
    simp only [evictPrefix]
    split
    · rename_i fits
      intro field rest same
      have eq : tail = evictTo (limit - entrySize head) tail ++ field :: rest :=
        List.cons.inj same |>.2
      have bound := ih (limit - entrySize head) field rest eq
      simp only [tableSize, List.map_cons, List.sum_cons]
      change limit < entrySize head + tableSize (evictTo (limit - entrySize head) tail) +
        entrySize field
      omega
    · intro field rest same
      have eq : head = field := List.cons.inj same |>.1
      subst field
      simp only [tableSize, List.map_nil, List.sum_nil, Nat.zero_add]
      omega

/-- Octets provided directly by an instruction, before table references are
    resolved. Indexed expansion is charged separately against the table. -/
def literalOctets : Rep → Nat
  | .literal _ (.literal nm) value => nm.length + value.length
  | .literal _ (.index _) value => value.length
  | _ => 0

/-- The static-list append visits 61 entries; indexing visits at most the
    requested prefix or the whole address space. -/
def lookupWork (table : List Field) (index : Nat) : Nat :=
  62 + min index (62 + table.length)

/-- Structural work of the actual HPACK instruction. Includes table indexing,
    expanded field octets, literal octets and the work returned by eviction.
    Natural-number arithmetic and record operations count as unit operations;
    this is a specification traversal bound, not a rustc instruction count. -/
def stepWork (ctx : Ctx) : Rep → Nat
  | .indexed index =>
    lookupWork ctx.table index + 1 +
      ((lookup ctx.table index).map entrySize).getD 0
  | .literal kind source value =>
    let (resolved, work) := match source with
      | .index index => ((lookup ctx.table index).map Field.name, lookupWork ctx.table index)
      | .literal bytes => (some bytes, 1)
    match resolved with
    | none => work + 1
    | some bytes =>
      let size := entrySize ⟨bytes, value⟩
      work + size + 1 +
        if kind = .incremental ∧ size ≤ ctx.maxSize then
          (evictPrefix (ctx.maxSize - size) ctx.table).2 else 0
  | .sizeUpdate size =>
    1 + if size ≤ ctx.limit then (evictPrefix size ctx.table).2 else 0

/-- A counted run uses the same `step` as `run`; rejection stops work rather
    than evaluating an unconsumed suffix. -/
def runWork (ctx : Ctx) : List Rep → Option (List Decoded × Ctx) × Nat
  | [] => (some ([], ctx), 1)
  | rep :: reps =>
    let cost := stepWork ctx rep
    match step ctx rep with
    | none => (none, cost + 1)
    | some (out, next) =>
      let (result, work) := runWork next reps
      (result.map (fun (fields, final) => (out.toList ++ fields, final)), cost + work + 1)

/-- Erasing work yields the engine's actual HPACK transition, including errors. -/
theorem runWork_result (ctx : Ctx) (reps : List Rep) :
    (runWork ctx reps).1 = run ctx reps := by
  induction reps generalizing ctx with
  | nil => rfl
  | cons rep reps ih =>
    simp only [runWork, run]
    cases hs : step ctx rep with
    | none => rfl
    | some result =>
      obtain ⟨out, next⟩ := result
      simp only [Option.bind_eq_bind, Option.bind_some, ← ih next]
      cases runWork next reps with
      | mk result work => cases result <;> rfl

theorem table_length (table : List Field) : table.length ≤ tableSize table := by
  induction table with
  | nil => rfl
  | cons field rest ih =>
    simp only [tableSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    unfold entrySize at *
    omega

theorem member_size (table : List Field) (field : Field) (member : field ∈ table) :
    entrySize field ≤ tableSize table := by
  induction table with
  | nil => cases member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    simp only [tableSize, List.map_cons, List.sum_cons]
    rcases member with rfl | member
    · omega
    · have := ih member
      change entrySize field ≤ entrySize head + tableSize tail
      omega

theorem lookup_size (table : List Field) (index : Nat) (field : Field)
    (found : lookup table index = some field) :
    entrySize field ≤ tableSize staticTable + tableSize table := by
  unfold lookup at found
  split at found
  · cases found
  · have := member_size _ _ (List.mem_of_getElem? found)
    simpa [tableSize, List.map_append, List.sum_append] using this

/-- Table-dependent constant; no dependence on stream history or instruction
    count is hidden in it. The static table is fixed by RFC 7541 Appendix A. -/
def perInstruction (limit : Nat) : Nat := 4 * (limit + tableSize staticTable + 128)

theorem step_work_bound {limit : Nat} {ctx : Ctx}
    (bounded : Memory.Bounded limit ctx) (rep : Rep) :
    stepWork ctx rep + 1 ≤ perInstruction limit + literalOctets rep := by
  have tableBound : tableSize ctx.table ≤ limit := Nat.le_trans bounded.1 bounded.2.1
  have lengthBound := table_length ctx.table
  have lookBound (index : Nat) : lookupWork ctx.table index ≤ 124 + limit := by
    have := Nat.min_le_right index (62 + ctx.table.length)
    unfold lookupWork
    omega
  cases rep with
  | indexed index =>
    have lb := lookBound index
    cases found : lookup ctx.table index with
    | none => simp [stepWork, found, perInstruction, literalOctets]; omega
    | some field =>
      have size := lookup_size _ _ _ found
      simp only [stepWork, found, Option.map_some, Option.getD_some, literalOctets]
      unfold perInstruction
      omega
  | sizeUpdate size =>
    simp only [stepWork, literalOctets]
    split
    · have work := eviction_work size ctx.table
      unfold perInstruction
      omega
    · unfold perInstruction; omega
  | literal kind source value =>
    cases source with
    | literal bytes =>
      simp only [stepWork, literalOctets]
      split
      · have work := eviction_work (ctx.maxSize - entrySize ⟨bytes, value⟩) ctx.table
        simp only [entrySize] at *
        unfold perInstruction
        omega
      · simp only [entrySize]
        unfold perInstruction
        omega
    | index index =>
      have lb := lookBound index
      cases found : lookup ctx.table index with
      | none => simp [stepWork, found, literalOctets, perInstruction]; omega
      | some field =>
        have size := lookup_size _ _ _ found
        simp only [stepWork, found, Option.map_some, literalOctets]
        split
        · have work := eviction_work (ctx.maxSize - entrySize ⟨field.name, value⟩) ctx.table
          simp only [entrySize] at *
          unfold perInstruction
          omega
        · simp only [entrySize] at size ⊢
          unfold perInstruction
          omega

/-- All instruction sequences, including the first rejected instruction and
    arbitrary unread suffixes, have linear structural work. -/
theorem run_work_bound {limit : Nat} {ctx : Ctx}
    (bounded : Memory.Bounded limit ctx) (reps : List Rep) :
    (runWork ctx reps).2 ≤
      perInstruction limit * reps.length + (reps.map literalOctets).sum + 1 := by
  induction reps generalizing ctx with
  | nil => simp [runWork]
  | cons rep reps ih =>
    have bound := step_work_bound bounded rep
    simp only [runWork]
    cases stepped : step ctx rep with
    | none =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.mul_succ]
      omega
    | some result =>
      obtain ⟨out, next⟩ := result
      have rest := ih (Memory.step_bounded bounded stepped)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.mul_succ]
      omega
/-- Every Appendix B code has at least five bits, so Huffman literals cannot
    expand without a bound charged to their actual input octets. -/
theorem huffman_bits_lower (bytes : Bytes) :
    5 * bytes.length ≤ (Fictionet.Spec.Huffman.huffBits bytes).length := by
  have symbol : ∀ byte : UInt8,
      5 ≤ (Fictionet.Spec.Huffman.symBits (Fictionet.Spec.Huffman.octetSym byte)).length := by
    intro byte
    have all : ∀ i : Fin 256,
        5 ≤ (Fictionet.Spec.Huffman.codeTable.getD i.val (0, 0)).2 := by decide +kernel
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

theorem huffman_expansion {encoded decoded : Bytes} (wire : HuffDecodes encoded decoded) :
    decoded.length ≤ 8 * encoded.length := by
  obtain ⟨padding, bits, _⟩ := wire
  have lengths := congrArg List.length bits
  rw [Fictionet.Spec.Huffman.length_octetsBits, List.length_append] at lengths
  have lower := huffman_bits_lower decoded
  omega

theorem int_nonempty {n hi value : Nat} {bytes : Bytes}
    (wire : IntWire n hi value bytes) : 1 ≤ bytes.length := by
  cases bytes with
  | nil => cases wire
  | cons => simp

theorem string_expansion {policy : IntPolicy} {decoded encoded : Bytes}
    (wire : StrWire policy decoded encoded) : decoded.length ≤ 8 * encoded.length := by
  obtain ⟨huffman, size, header, data, rfl, integer, _, payload⟩ := wire
  cases huffman with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at payload; subst data; simp; omega
  | true =>
    have bound := huffman_expansion payload
    simp only [List.length_append]
    omega

/-- Every instruction consumes its own integer prefix. Literal expansion
    cannot hide the instruction count inside a short compressed input. -/
theorem representation_units {policy : IntPolicy} {rep : Rep} {bytes : Bytes}
    (wire : RepWire policy rep bytes) :
    literalOctets rep + 1 ≤ 8 * bytes.length := by
  cases rep with
  | indexed index =>
    have first := int_nonempty wire.2.1
    simp only [literalOctets]
    omega
  | sizeUpdate size =>
    have first := int_nonempty wire.1
    simp only [literalOctets]
    omega
  | literal kind source value =>
    cases source with
    | index index =>
      obtain ⟨_, a, b, rfl, integer, str⟩ := wire
      have first := int_nonempty integer.1
      have expansion := string_expansion str
      simp only [literalOctets, List.length_append]
      omega
    | literal nm =>
      obtain ⟨a, b, c, rfl, integer, strName, strValue⟩ := wire
      have first := int_nonempty integer
      have names := string_expansion strName
      have values := string_expansion strValue
      simp only [literalOctets, List.length_append]
      omega

theorem block_units {policy : IntPolicy} {reps : List Rep} {bytes : Bytes}
    (wire : BlockWire policy reps bytes) :
    reps.length + (reps.map literalOctets).sum ≤ 8 * bytes.length := by
  induction reps generalizing bytes with
  | nil => simp
  | cons rep reps ih =>
    obtain ⟨a, b, rfl, head, tail⟩ := wire
    have h := representation_units head
    have t := ih tail
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_append]
    omega

/-- The instruction interpreter's structural work is linear in wire octets,
    with its constant determined by the allowed dynamic table size. -/
theorem wire_work_bound {limit : Nat} {ctx : Ctx} {policy : IntPolicy}
    {reps : List Rep} {bytes : Bytes} (bounded : Memory.Bounded limit ctx)
    (wire : BlockWire policy reps bytes) :
    (runWork ctx reps).2 ≤ (perInstruction limit + 1) * (8 * bytes.length) + 1 := by
  have work := run_work_bound bounded reps
  have units := block_units wire
  have scaled := Nat.mul_le_mul_left (perInstruction limit + 1) units
  have lower : perInstruction limit * reps.length + (reps.map literalOctets).sum ≤
      (perInstruction limit + 1) * (reps.length + (reps.map literalOctets).sum) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_trans work (Nat.add_le_add_right (Nat.le_trans lower scaled) 1)

#print axioms eviction_work
#print axioms eviction_prefix
#print axioms eviction_maximal
#print axioms runWork_result
#print axioms step_work_bound
#print axioms run_work_bound
#print axioms wire_work_bound

end Hpack.Work

namespace Http2Spec.Interface.HpackMemory

/-- No context-size premise is imposed on an adversarial engine input: the
    existing reachable-context theorem supplies both compression bounds.
    Parsing/Huffman codec execution has its separate codec work obligation;
    this theorem covers instruction interpretation and table churn. -/
theorem reachable_hpack_work {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) (policy : Hpack.IntPolicy)
    (reps : List Hpack.Rep) (bytes : Bytes) (wire : Hpack.BlockWire policy reps bytes) :
    (Hpack.Work.runWork (engine.decoder state) reps).1 = Hpack.run (engine.decoder state) reps ∧
    (Hpack.Work.runWork (engine.decoder state) reps).2 ≤
      (Hpack.Work.perInstruction tableLimit + 1) * (8 * bytes.length) + 1 ∧
    (Hpack.Work.runWork (engine.encoder state) reps).1 = Hpack.run (engine.encoder state) reps ∧
    (Hpack.Work.runWork (engine.encoder state) reps).2 ≤
      (Hpack.Work.perInstruction tableLimit + 1) * (8 * bytes.length) + 1 := by
  obtain ⟨decoder, encoder⟩ := reachable_contexts_bounded engine obligations cfg state reachable
  exact ⟨Hpack.Work.runWork_result _ _, Hpack.Work.wire_work_bound decoder wire,
    Hpack.Work.runWork_result _ _, Hpack.Work.wire_work_bound encoder wire⟩

#print axioms reachable_hpack_work

end Http2Spec.Interface.HpackMemory
