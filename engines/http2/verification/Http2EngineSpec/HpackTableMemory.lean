import Http2EngineSpec.Hpack

namespace Hpack.Memory

/-- RFC 7541 sections 4.3 and 4.4: eviction reaches its target after at most
    one removal per entry. This includes a table that starts over its limit. -/
theorem evictLoop_bound (limit fuel : Nat) (table : List Field)
    (enough : table.length ≤ fuel) : tableSize (evictLoop limit fuel table) ≤ limit := by
  induction fuel generalizing table with
  | zero =>
    have empty : table = [] := by cases table <;> simp_all
    simp [empty, evictLoop, tableSize]
  | succ fuel ih =>
    simp only [evictLoop]
    split
    · assumption
    · apply ih
      simp only [List.length_dropLast]
      omega

theorem evictTo_bound (limit : Nat) (table : List Field) :
    tableSize (evictTo limit table) ≤ limit := by
  induction table generalizing limit with
  | nil => simp [evictTo, evictPrefix, tableSize]
  | cons field rest ih =>
    simp only [evictTo, evictPrefix]
    split
    · rename_i fits
      have bound := ih (limit - entrySize field)
      simp only [evictTo, tableSize, List.map_cons, List.sum_cons] at bound ⊢
      omega
    · simp [tableSize]

theorem insertEntry_bound (limit : Nat) (field : Field) (table : List Field) :
    tableSize (insertEntry limit field table) ≤ limit := by
  unfold insertEntry
  split
  · rename_i fits
    have tail := evictTo_bound (limit - entrySize field) table
    simp only [tableSize, List.map_cons, List.sum_cons]
    change entrySize field + tableSize (evictTo (limit - entrySize field) table) ≤ limit
    omega
  · simp [tableSize]

/-- The stored table is charged by HPACK's entry size, which includes names,
    values, and 32 bytes per entry (RFC 7541 section 4.1). -/
def Bounded (limit : Nat) (ctx : Ctx) : Prop :=
  tableSize ctx.table ≤ ctx.maxSize ∧ ctx.maxSize ≤ limit ∧ ctx.limit ≤ limit ∧
    ∀ size ∈ ctx.pendingMin, size ≤ limit

theorem initial_bounded (limit : Nat) : Bounded limit (Ctx.initial limit) := by
  simp [Bounded, Ctx.initial, tableSize]

theorem setLimit_bounded {limit : Nat} {ctx : Ctx} (bounded : Bounded limit ctx)
    (newLimit : Nat) (fits : newLimit ≤ limit) : Bounded limit (ctx.setLimit newLimit) := by
  refine ⟨bounded.1, bounded.2.1, fits, ?_⟩
  intro size member
  simp only [Ctx.setLimit] at member
  split at member
  · cases old : ctx.pendingMin <;> simp only [old, Option.mem_some_iff] at member
    · subst size; exact fits
    · subst size; omega
  · exact bounded.2.2.2 size member

theorem endBlock_bounded {limit : Nat} {ctx : Ctx} (bounded : Bounded limit ctx) :
    Bounded limit ctx.endBlock := by
  exact ⟨bounded.1, bounded.2.1, bounded.2.2.1, by simp [Ctx.endBlock]⟩

theorem step_bounded {limit : Nat} {ctx next : Ctx} {rep : Rep} {out : Option Decoded}
    (bounded : Bounded limit ctx) (stepped : step ctx rep = some (out, next)) :
    Bounded limit next := by
  cases rep with
  | indexed index =>
    simp only [step] at stepped
    cases found : lookup ctx.table index <;> simp only [found, Option.map_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at stepped
    obtain ⟨-, rfl⟩ := stepped
    exact bounded
  | literal kind nameSrc value =>
    simp only [step] at stepped
    cases nameSrc with
    | literal bytes =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨-, rfl⟩ := stepped
      split
      · exact ⟨insertEntry_bound _ _ _, bounded.2⟩
      · exact bounded
    | index index =>
      cases found : lookup ctx.table index <;> simp only [found, Option.map_none,
        Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at stepped
      obtain ⟨-, rfl⟩ := stepped
      split
      · exact ⟨insertEntry_bound _ _ _, bounded.2⟩
      · exact bounded
  | sizeUpdate size =>
    simp only [step] at stepped
    split at stepped
    · rename_i fits
      cases stepped
      exact ⟨evictTo_bound _ _, by change size ≤ limit; have := bounded.2.2.1; omega,
        bounded.2.2⟩
    · cases stepped

theorem run_bounded {limit : Nat} {ctx next : Ctx} {reps : List Rep}
    {out : List Decoded} (bounded : Bounded limit ctx)
    (ran : run ctx reps = some (out, next)) : Bounded limit next := by
  induction reps generalizing ctx out with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl⟩ := ran
    exact bounded
  | cons rep reps ih =>
    simp only [run, Option.bind_eq_bind] at ran
    cases stepped : step ctx rep with
    | none => simp [stepped] at ran
    | some result =>
      obtain ⟨head, mid⟩ := result
      simp only [stepped, Option.bind_some] at ran
      cases rest : run mid reps with
      | none => simp [rest] at ran
      | some result =>
        obtain ⟨tail, final⟩ := result
        simp only [rest, Option.bind_some] at ran
        injection ran with same
        obtain ⟨_, same⟩ := Prod.mk.inj same
        cases same
        exact ih (step_bounded bounded stepped) rest

theorem decodes_bounded {limit : Nat} {ctx next : Ctx} {limits : Limits}
    {strict : Bool} {bytes : Bytes} {out : List Decoded}
    (bounded : Bounded limit ctx) (decoded : Decodes limits strict ctx bytes out next) :
    Bounded limit next := by
  obtain ⟨reps, -, -, -, mid, ran, rfl⟩ := decoded
  exact endBlock_bounded (run_bounded bounded ran)

theorem encoder_bounded {limit : Nat} {ctx next : Ctx} {fields : List Input} {bytes : Bytes}
    (bounded : Bounded limit ctx) (encoded : EncoderAllowed ctx fields bytes next) :
    Bounded limit next := by
  obtain ⟨reps, -, -, -, out, mid, ran, rfl, -⟩ := encoded
  exact endBlock_bounded (run_bounded bounded ran)

/-- HPACK's accounting also bounds the number of allocations and every octet
    kept in names and values; it is not merely an entry-count bound. -/
theorem table_allocations (table : List Field) :
    32 * table.length + (table.map (fun field => field.name.length + field.value.length)).sum =
      tableSize table := by
  induction table with
  | nil => rfl
  | cons field rest ih =>
    simp only [tableSize, List.map_cons, List.sum_cons, List.length_cons, entrySize] at ih ⊢
    omega

theorem allocation_bound {limit : Nat} {ctx : Ctx} (bounded : Bounded limit ctx) :
    32 * ctx.table.length +
      (ctx.table.map (fun field => field.name.length + field.value.length)).sum ≤ limit := by
  rw [table_allocations]
  have table := bounded.1
  have size := bounded.2.1
  omega

#print axioms evictTo_bound
#print axioms insertEntry_bound
#print axioms decodes_bounded
#print axioms encoder_bounded
#print axioms allocation_bound

end Hpack.Memory
