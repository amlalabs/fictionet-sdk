import Http2EngineSpec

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

namespace Http2Spec.Interface.HpackMemory

/-- Only HEADER_TABLE_SIZE changes HPACK allocation. The other settings
    affect other resources (RFC 9113 section 6.5.2). -/
def SettingsWithin (limit : Nat) (entries : List Http2Spec.Setting) : Prop :=
  ∀ entry ∈ entries, match entry with
    | .headerTableSize size => size ≤ limit
    | _ => True

theorem applyTableSizes_bounded {limit : Nat} {ctx : Hpack.Ctx}
    (entries : List Http2Spec.Setting) (bounded : Hpack.Memory.Bounded limit ctx)
    (within : SettingsWithin limit entries) :
    Hpack.Memory.Bounded limit (Layers.applyTableSizes ctx entries) := by
  unfold Layers.applyTableSizes
  induction entries generalizing ctx with
  | nil => exact bounded
  | cons entry entries ih =>
    simp only [List.foldl_cons]
    apply ih
    · cases entry <;> first
        | exact bounded
        | exact Hpack.Memory.setLimit_bounded bounded _ (within (.headerTableSize _) (by simp))
    · intro entry member
      exact within entry (by simp [member])

def NoticeWithin (limit : Nat) (notice : Notice) : Prop :=
  match notice.event with
  | .decoderSettings entries | .encoderSettings entries => SettingsWithin limit entries
  | _ => True

theorem decoderAfter_bounded {limit : Nat} {ctx : Hpack.Ctx} (notice : Notice)
    (bounded : Hpack.Memory.Bounded limit ctx) (within : NoticeWithin limit notice) :
    Hpack.Memory.Bounded limit (Layers.decoderAfter ctx notice) := by
  unfold Layers.decoderAfter
  cases event : notice.event <;> first
    | exact bounded
    | exact applyTableSizes_bounded _ bounded (by simpa [NoticeWithin, event] using within)

theorem encoderAfter_bounded {limit : Nat} {ctx : Hpack.Ctx} (notice : Notice)
    (bounded : Hpack.Memory.Bounded limit ctx) (within : NoticeWithin limit notice) :
    Hpack.Memory.Bounded limit (Layers.encoderAfter ctx notice) := by
  unfold Layers.encoderAfter
  cases event : notice.event <;> first
    | exact bounded
    | exact applyTableSizes_bounded _ bounded (by simpa [NoticeWithin, event] using within)

theorem decoderNotices_bounded {limit : Nat} {ctx : Hpack.Ctx} (notices : List Notice)
    (bounded : Hpack.Memory.Bounded limit ctx)
    (within : ∀ notice ∈ notices, NoticeWithin limit notice) :
    Hpack.Memory.Bounded limit (notices.foldl Layers.decoderAfter ctx) := by
  induction notices generalizing ctx with
  | nil => exact bounded
  | cons notice rest ih =>
    exact ih (decoderAfter_bounded notice bounded (within notice (by simp)))
      (fun note member => within note (by simp [member]))

theorem encoderNotices_bounded {limit : Nat} {ctx : Hpack.Ctx} (notices : List Notice)
    (bounded : Hpack.Memory.Bounded limit ctx)
    (within : ∀ notice ∈ notices, NoticeWithin limit notice) :
    Hpack.Memory.Bounded limit (notices.foldl Layers.encoderAfter ctx) := by
  induction notices generalizing ctx with
  | nil => exact bounded
  | cons notice rest ih =>
    exact ih (encoderAfter_bounded notice bounded (within notice (by simp)))
      (fun note member => within note (by simp [member]))

/-- Polling and draining never invent encoder table state: ordinary frames
    preserve it and field sections perform the HPACK encoding relation. -/
theorem pending_encoder_bounded {limit : Nat} {ctx next : Hpack.Ctx} {state : State}
    {out : Outgoing} (bounded : Hpack.Memory.Bounded limit ctx)
    (pending : Pending state ctx out next) : Hpack.Memory.Bounded limit next := by
  cases queue : state.wire with
  | nil =>
    simp only [Pending, queue] at pending
    rw [pending.2]
    exact bounded
  | cons transmission rest =>
    cases transmission <;> simp only [Pending, queue, TransmissionOctets] at pending
    case frame =>
      obtain ⟨_, _, _, rfl⟩ := pending
      exact bounded
    case closeTransport =>
      rw [pending.2]
      exact bounded
    all_goals
      obtain ⟨_, _, fields, _, _, encoded, _⟩ := pending
      exact Hpack.Memory.encoder_bounded bounded encoded.2

#print axioms pending_encoder_bounded

/-- The operational codec obligations preserve HPACK allocation through one
    step once the SETTINGS instructions emitted by that step fit their wire
    words. The caller supplies instruction validity, not a context bound. -/
theorem step_contexts_bounded {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (input : Input) (limit : Nat)
    (reachable : engine.Reachable cfg state)
    (decoder : Hpack.Memory.Bounded limit (engine.decoder state))
    (encoder : Hpack.Memory.Bounded limit (engine.encoder state))
    (within : ∀ note ∈ newNotices (engine.view state)
      (engine.view (engine.step state input).2) input, NoticeWithin limit note) :
    Hpack.Memory.Bounded limit (engine.decoder (engine.step state input).2) ∧
      Hpack.Memory.Bounded limit (engine.encoder (engine.step state input).2) := by
  constructor
  · cases input with
    | receive frame decoded =>
      obtain ⟨ctx, effect, result⟩ := obligations.decoderReceive cfg state frame decoded reachable
      rw [result]
      apply decoderNotices_bounded _ _ within
      rcases effect with rfl | ⟨fields, decoded⟩
      · exact decoder
      · exact Hpack.Memory.decodes_bounded decoder decoded
    | _ =>
      rw [obligations.decoder cfg state _ reachable (by intro f d impossible; cases impossible)]
      exact decoderNotices_bounded _ decoder within
  · by_cases draining : input = .drainWire
    · subst input
      exact pending_encoder_bounded encoder (obligations.poll cfg state reachable)
    · rw [obligations.encoder cfg state input reachable draining]
      exact encoderNotices_bounded _ encoder within

/-- The largest value of a SETTINGS word, not a new implementation cap
    (RFC 9113 sections 6.5.1 and 6.5.2). -/
def tableLimit : Nat := 2^32 - 1

theorem start_contexts_bounded {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (started : engine.start cfg = some state) :
    Hpack.Memory.Bounded tableLimit (engine.decoder state) ∧
      Hpack.Memory.Bounded tableLimit (engine.encoder state) := by
  obtain ⟨decoder, encoder⟩ := obligations.contexts cfg state started
  rw [decoder, encoder]
  constructor <;> norm_num [Hpack.Memory.Bounded, Hpack.Ctx.initial,
    Hpack.tableSize, tableLimit, Http2.defaultHeaderTableSize]

#print axioms step_contexts_bounded
#print axioms start_contexts_bounded

end Http2Spec.Interface.HpackMemory
