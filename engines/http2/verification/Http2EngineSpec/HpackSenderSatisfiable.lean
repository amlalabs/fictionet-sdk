import Http2EngineSpec.HpackSender

namespace Http2Spec.Interface.Satisfiable

open Hpack (Ctx Limits Rep LitKind NameSrc Field Bytes)

/-! ## The HPACK writer -/

/-- RFC 7541 §6.2.2, §6.3: the two representations the writer uses. -/
def writeRep : Rep → Bytes
  | .sizeUpdate m => intEnc 5 1 m
  | .literal _ (.literal nm) v => [0] ++ strEnc nm ++ strEnc v
  | _ => []

/-- RFC 7541 §6.2.2: each field as a literal without indexing, new name. -/
def fieldReps (fs : List Field) : List Rep :=
  fs.map fun f => .literal .withoutIndexing (.literal f.name) f.value

/-- RFC 7541 §4.2, RFC 9113 §4.3.1: a size update first when a reduction is
pending, no larger than the smallest limit since the last block nor the
current limit. -/
def blockReps (c : Ctx) (fs : List Field) : List Rep :=
  (match c.pendingMin with
   | some m => [Rep.sizeUpdate (min m c.limit)]
   | none => []) ++ fieldReps fs

def blockBytesOf (c : Ctx) (fs : List Field) : Bytes := (blockReps c fs).flatMap writeRep

def blockCtxOf (c : Ctx) (fs : List Field) : Ctx :=
  match Hpack.run c (blockReps c fs) with
  | some (_, c₁) => c₁.endBlock
  | none => c

theorem blockReps_wire (c : Ctx) (fs : List Field) :
    Hpack.BlockWire Hpack.anyInt (blockReps c fs) (blockBytesOf c fs) := by
  have fields : ∀ gs : List Field,
      Hpack.BlockWire Hpack.anyInt (fieldReps gs) ((fieldReps gs).flatMap writeRep) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      refine ⟨writeRep (.literal .withoutIndexing (.literal g.name) g.value), _, rfl, ?_, ih⟩
      exact ⟨[0], strEnc g.name, strEnc g.value, rfl, by decide, strEnc_wire _, strEnc_wire _⟩
  unfold blockBytesOf blockReps
  cases c.pendingMin with
  | none => exact fields fs
  | some m =>
    exact ⟨intEnc 5 1 (min m c.limit), _, rfl,
      ⟨intEnc_wire 5 1 _ (by decide) (by decide), trivial⟩, fields fs⟩

theorem run_fieldReps (c : Ctx) (fs : List Field) :
    Hpack.run c (fieldReps fs) = some (fs.map (fun f => ⟨f, false⟩), c) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [fieldReps, List.map_cons] at ih ⊢
    simp [Hpack.run, Hpack.step, ih]

/-- The encoder inputs the writer encodes for a field list: none marked
never-indexed. -/
def inputsOf (fs : List Field) : List Hpack.Input := fs.map fun f => ⟨f, false⟩

theorem blockReps_allowed (c : Ctx) (fs : List Field) :
    Hpack.EncoderAllowed c (inputsOf fs) (blockBytesOf c fs) (blockCtxOf c fs) := by
  refine ⟨blockReps c fs, blockReps_wire c fs, ?_, ?_, ?_⟩
  · unfold blockReps
    refine ⟨_, fieldReps fs, rfl, ?_, ?_⟩
    · cases c.pendingMin <;> simp [Rep.isSizeUpdate]
    · intro r hr
      simp only [fieldReps, List.mem_map] at hr
      obtain ⟨f, -, rfl⟩ := hr
      rfl
  · unfold blockReps Hpack.PendingMet
    cases c.pendingMin with
    | none => trivial
    | some m => exact ⟨_, _, rfl, Nat.min_le_left _ _⟩
  · have hrun : Hpack.run c (blockReps c fs) =
        some (fs.map (fun f => ⟨f, false⟩),
          match c.pendingMin with
          | some m => { c with maxSize := min m c.limit,
                               table := Hpack.evictTo (min m c.limit) c.table }
          | none => c) := by
      obtain ⟨t, ms, lim, pm⟩ := c
      unfold blockReps
      cases pm with
      | none => simpa using run_fieldReps _ fs
      | some m =>
        simp only [List.singleton_append, Hpack.run, Hpack.step, Nat.min_le_right,
          ↓reduceIte, run_fieldReps]
        rfl
    refine ⟨_, _, hrun, ?_, by simp [inputsOf], ?_⟩
    · simp only [blockCtxOf, hrun]
    · intro p hp
      simp only [inputsOf, List.zip_map', List.mem_map] at hp
      obtain ⟨f, -, rfl⟩ := hp
      exact ⟨rfl, fun h => nomatch h⟩

/-- The model's existing raw literal writer also satisfies the sender's
    canonical integer and two-size-update policy. -/
theorem blockReps_sender (c : Ctx) (fs : List Field) :
    Hpack.Sender.Writes c (inputsOf fs) (blockBytesOf c fs) (blockCtxOf c fs) := by
  have fields : ∀ gs : List Field,
      Hpack.Sender.BlockWire (fieldReps gs) ((fieldReps gs).flatMap writeRep) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      refine ⟨writeRep (.literal .withoutIndexing (.literal g.name) g.value), _, rfl, ?_, ih⟩
      exact ⟨strEnc g.name, strEnc g.value, ⟨false, g.name, rfl, rfl⟩,
        ⟨false, g.value, rfl, rfl⟩, rfl⟩
  have noUpdates : ∀ gs : List Field, (fieldReps gs).filter Hpack.Rep.isSizeUpdate = [] := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih => simpa only [fieldReps, List.map_cons, List.filter_cons,
        Hpack.Rep.isSizeUpdate, Bool.false_eq_true, ↓reduceIte] using ih
  refine ⟨blockReps c fs, ?_, ?_, ?_, ?_, ?_⟩
  · unfold blockBytesOf blockReps
    cases c.pendingMin with
    | none => exact fields fs
    | some m => exact ⟨intEnc 5 1 (min m c.limit), _, rfl, rfl, fields fs⟩
  · unfold blockReps
    cases c.pendingMin with
    | none =>
      rw [List.nil_append, noUpdates]
      decide
    | some m =>
      simp only [List.singleton_append, List.filter_cons, Hpack.Rep.isSizeUpdate,
        ↓reduceIte, noUpdates, List.length_cons, List.length_nil]
      decide
  · unfold blockReps
    refine ⟨_, fieldReps fs, rfl, ?_, ?_⟩
    · cases c.pendingMin <;> simp [Hpack.Rep.isSizeUpdate]
    · intro r hr
      simp only [fieldReps, List.mem_map] at hr
      obtain ⟨f, _, rfl⟩ := hr
      rfl
  · unfold blockReps Hpack.PendingMet
    cases c.pendingMin with
    | none => trivial
    | some m => exact ⟨_, _, rfl, Nat.min_le_left _ _⟩
  · have hrun : Hpack.run c (blockReps c fs) =
        some (fs.map (fun f => ⟨f, false⟩),
          match c.pendingMin with
          | some m => { c with maxSize := min m c.limit,
                               table := Hpack.evictTo (min m c.limit) c.table }
          | none => c) := by
      obtain ⟨t, ms, lim, pm⟩ := c
      unfold blockReps
      cases pm with
      | none => simpa using run_fieldReps _ fs
      | some m =>
        simp only [List.singleton_append, Hpack.run, Hpack.step, Nat.min_le_right,
          ↓reduceIte, run_fieldReps]
        rfl
    refine ⟨_, _, hrun, ?_, by simp [inputsOf], ?_⟩
    · simp only [blockCtxOf, hrun]
    · intro pair member
      simp only [inputsOf, List.zip_map', List.mem_map] at member
      obtain ⟨f, _, rfl⟩ := member
      exact ⟨rfl, fun never => nomatch never⟩

#print axioms blockReps_sender

end Http2Spec.Interface.Satisfiable

