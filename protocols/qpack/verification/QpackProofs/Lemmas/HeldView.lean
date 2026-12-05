module

public import FictionetProtoQpack
public import QpackProofs.Lemmas.HeldRows
public import Qpack.Spec.DecodeState
public import Qpack.Facts.DecodeTable

@[expose] public section

set_option autoImplicit false

/-! # Held rows as the spec's held sections

The decoder keeps, for each section it holds on a blocked stream, its
stream, Required Insert Count and Base (`decoder.Held`); the spec's
`Qpack.BlockedSection` also carries the section's representations, which the
caller keeps. `HeldMatch rows blocked` says the rows are the sections'
stream, count and Base, in order. Under it, every question the spec asks of
the held sections (which streams hold one, which are blocked, the earliest on
a stream) has the same answer on the rows. -/

open Aeneas Aeneas.Std
open fictionet_proto_qpack

namespace QpackRefines

def heldView (r : decoder.Held) : Nat × Nat × Nat := (r.stream.val, r.required.val, r.base.val)

def blockedView (b : Qpack.BlockedSection) : Nat × Nat × Nat := (b.streamId, b.ric, b.base)

/-- The rows are the held sections' stream, Required Insert Count and Base,
in order. -/
def HeldMatch (rows : List decoder.Held) (blocked : List Qpack.BlockedSection) : Prop :=
  rows.map heldView = blocked.map blockedView

theorem HeldMatch.nil : HeldMatch [] [] := rfl

theorem HeldMatch.cons {r : decoder.Held} {b : Qpack.BlockedSection} {rs bs}
    (h : HeldMatch (r :: rs) (b :: bs)) :
    r.stream.val = b.streamId ∧ r.required.val = b.ric ∧ r.base.val = b.base ∧ HeldMatch rs bs := by
  simp only [HeldMatch, List.map_cons, List.cons.injEq, heldView, blockedView,
    Prod.mk.injEq] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

theorem HeldMatch.length {rs bs} (h : HeldMatch rs bs) : rs.length = bs.length := by
  have := congrArg List.length h
  simpa using this

theorem HeldMatch.cases {rs : List decoder.Held} {bs : List Qpack.BlockedSection}
    (h : HeldMatch rs bs) :
    (rs = [] ∧ bs = []) ∨ ∃ r rs' b bs', rs = r :: rs' ∧ bs = b :: bs' := by
  cases rs with
  | nil =>
    cases bs with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons b bs => simp [HeldMatch] at h
  | cons r rs =>
    cases bs with
    | nil => simp [HeldMatch] at h
    | cons b bs => exact Or.inr ⟨r, rs, b, bs, rfl, rfl⟩

theorem HeldMatch.append {rs bs r b} (h : HeldMatch rs bs)
    (hr : heldView r = blockedView b) : HeldMatch (rs ++ [r]) (bs ++ [b]) := by
  simp only [HeldMatch, List.map_append, List.map_cons, List.map_nil] at h ⊢
  rw [h, hr]

/-- The streams of the rows. -/
theorem streams_eq {rs bs} (h : HeldMatch rs bs) :
    rs.map (fun r => r.stream.val) = bs.map (·.streamId) := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def, heldView, blockedView] using this

theorem holds_iff {rs bs} (h : HeldMatch rs bs) (stream : U64) :
    (rs.any fun r => r.stream = stream) = true ↔ stream.val ∈ Qpack.streamIds bs := by
  rw [Qpack.streamIds, List.mem_eraseDups, ← streams_eq h]
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, UScalar.val_eq_imp _ _ he⟩

theorem filter_match {rs bs} (h : HeldMatch rs bs) (ic : Nat) :
    HeldMatch (rs.filter fun r => decide (r.required.val > ic))
      (bs.filter fun b => decide (b.ric > ic)) := by
  induction rs generalizing bs with
  | nil =>
    rcases h.cases with ⟨_, rfl⟩ | ⟨_, _, _, _, h1, _⟩
    · rfl
    · cases h1
  | cons r rs ih =>
    rcases h.cases with ⟨h1, _⟩ | ⟨r', rs', b, bs', h1, rfl⟩
    · cases h1
    · cases h1
      obtain ⟨hs, hreq, hb, rest⟩ := h.cons
      simp only [List.filter_cons, hreq]
      split
      · have := ih rest
        simp only [HeldMatch, List.map_cons, heldView, blockedView] at this ⊢
        rw [this, hs, hreq, hb]
      · exact ih rest

/-- `Qpack.blockedStreamIds` on the rows. -/
theorem blockedStreamIds_eq {rs bs} (h : HeldMatch rs bs) (ic : Nat) :
    Qpack.blockedStreamIds bs ic =
      ((rs.filter fun r => decide (r.required.val > ic)).map fun r => r.stream.val).eraseDups := by
  rw [Qpack.blockedStreamIds, Qpack.streamIds, streams_eq (filter_match h ic)]

theorem blocks_iff {rs bs} (h : HeldMatch rs bs) (stream : U64) (ic : Nat) :
    (rs.any fun r => r.stream = stream && decide (r.required.val > ic)) = true ↔
      stream.val ∈ Qpack.blockedStreamIds bs ic := by
  rw [blockedStreamIds_eq h, List.mem_eraseDups]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_map,
    List.mem_filter]
  constructor
  · rintro ⟨r, hr, rfl, hgt⟩; exact ⟨r, ⟨hr, hgt⟩, rfl⟩
  · rintro ⟨r, ⟨hr, hgt⟩, he⟩
    exact ⟨r, hr, UScalar.val_eq_imp _ _ he, hgt⟩

/-- `DecoderState.streamUnblocked` on the rows. -/
theorem unblocked_iff {rs bs} (h : HeldMatch rs bs) (stream : U64) (ic : Nat) :
    (bs.all fun b => b.streamId != stream.val || decide (b.ric ≤ ic)) = true ↔
      (rs.any fun r => r.stream = stream && decide (r.required.val > ic)) = false := by
  induction rs generalizing bs with
  | nil =>
    rcases h.cases with ⟨_, rfl⟩ | ⟨_, _, _, _, h1, _⟩
    · simp
    · cases h1
  | cons r rs ih =>
    rcases h.cases with ⟨h1, _⟩ | ⟨r', rs', b, bs', h1, rfl⟩
    · cases h1
    · cases h1
      obtain ⟨hs, hreq, _, rest⟩ := h.cons
      simp only [List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_false_iff]
      rw [ih rest]
      have e : (r.stream = stream) ↔ (b.streamId = stream.val) := by
        rw [← hs]
        exact ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩
      by_cases hst : r.stream = stream
      · have hb : b.streamId = stream.val := e.mp hst
        simp [hst, hb, hreq]
      · have hb : b.streamId ≠ stream.val := fun x => hst (e.mpr x)
        simp [hst, hb]

/-- The earliest row on a stream is the earliest held section on it. -/
theorem findIdx_eq {rs bs} (h : HeldMatch rs bs) (stream : U64) :
    (rs.findIdx fun r => r.stream = stream) = bs.findIdx (·.streamId == stream.val) := by
  induction rs generalizing bs with
  | nil =>
    rcases h.cases with ⟨_, rfl⟩ | ⟨_, _, _, _, h1, _⟩
    · rfl
    · cases h1
  | cons r rs ih =>
    rcases h.cases with ⟨h1, _⟩ | ⟨r', rs', b, bs', h1, rfl⟩
    · cases h1
    · cases h1
      obtain ⟨hs, _, _, rest⟩ := h.cons
      simp only [List.findIdx_cons]
      have e : decide (r.stream = stream) = (b.streamId == stream.val) := by
        rw [← hs]
        by_cases hst : r.stream = stream
        · simp [hst]
        · have : r.stream.val ≠ stream.val := fun x => hst (UScalar.val_eq_imp _ _ x)
          simp [hst, this]
      rw [e, ih rest]

theorem find_eq {rs bs} (h : HeldMatch rs bs) (stream : U64) (i : Nat)
    (hi : i = rs.findIdx fun r => r.stream = stream) (lt : i < rs.length) :
    ∃ r b, rs[i]? = some r ∧ bs.find? (·.streamId == stream.val) = some b ∧
      heldView r = blockedView b := by
  induction rs generalizing bs i with
  | nil => simp at lt
  | cons r rs ih =>
    rcases h.cases with ⟨h1, _⟩ | ⟨r', rs', b, bs', h1, rfl⟩
    · cases h1
    · cases h1
      obtain ⟨hs, hreq, hb, rest⟩ := h.cons
      by_cases hst : r.stream = stream
      · have hbs : (b.streamId == stream.val) = true := by simp [← hs, hst]
        simp only [List.findIdx_cons, hst, decide_true, ↓reduceIte] at hi
        subst hi
        refine ⟨r, b, rfl, ?_, ?_⟩
        · simp [hbs]
        · simp [heldView, blockedView, hs, hreq, hb]
      · have hbs : (b.streamId == stream.val) = false := by
          have : r.stream.val ≠ stream.val := fun x => hst (UScalar.val_eq_imp _ _ x)
          simp [← hs, this]
        simp only [List.findIdx_cons, hst, decide_false, Bool.false_eq_true, ↓reduceIte] at hi
        subst hi
        simp only [List.length_cons] at lt
        obtain ⟨r1, b1, h1, h2, h3⟩ := ih rest _ rfl (by omega)
        refine ⟨r1, b1, by simpa using h1, ?_, h3⟩
        simp [hbs, h2]

theorem eraseIdx_match {rs bs} (h : HeldMatch rs bs) (stream : U64)
    (hi : (rs.findIdx fun r => r.stream = stream) < rs.length) :
    HeldMatch (rs.eraseIdx (rs.findIdx fun r => r.stream = stream))
      (bs.eraseP (·.streamId == stream.val)) := by
  induction rs generalizing bs with
  | nil => simp at hi
  | cons r rs ih =>
    rcases h.cases with ⟨h1, _⟩ | ⟨r', rs', b, bs', h1, rfl⟩
    · cases h1
    · cases h1
      obtain ⟨hs, _, _, rest⟩ := h.cons
      by_cases hst : r.stream = stream
      · have hbs : (b.streamId == stream.val) = true := by simp [← hs, hst]
        simp only [List.findIdx_cons, hst, decide_true, ↓reduceIte, List.eraseIdx_cons_zero,
          List.eraseP_cons, hbs]
        exact rest
      · have hbs : (b.streamId == stream.val) = false := by
          have : r.stream.val ≠ stream.val := fun x => hst (UScalar.val_eq_imp _ _ x)
          simp [← hs, this]
        simp only [List.findIdx_cons, hst, decide_false, Bool.false_eq_true, ↓reduceIte, List.eraseIdx_cons_succ,
          List.eraseP_cons, hbs] at hi ⊢
        have := ih rest (by simp only [List.length_cons] at hi; omega)
        simp only [HeldMatch, List.map_cons] at h this ⊢
        rw [this]
        simp only [List.cons.injEq, and_true]
        exact (List.cons.inj h).1

theorem filter_stream_match {rs bs} (h : HeldMatch rs bs) (stream : U64) :
    HeldMatch (rs.filter fun r => r.stream != stream) (bs.filter (·.streamId != stream.val)) := by
  induction rs generalizing bs with
  | nil =>
    rcases h.cases with ⟨_, rfl⟩ | ⟨_, _, _, _, h1, _⟩
    · rfl
    · cases h1
  | cons r rs ih =>
    rcases h.cases with ⟨h1, _⟩ | ⟨r', rs', b, bs', h1, rfl⟩
    · cases h1
    · cases h1
      obtain ⟨hs, _, _, rest⟩ := h.cons
      have e : (r.stream != stream) = (b.streamId != stream.val) := by
        rw [← hs]
        have iff : r.stream = stream ↔ r.stream.val = stream.val :=
          ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩
        rw [Bool.eq_iff_iff]
        simp only [bne_iff_ne, ne_eq]
        exact not_congr iff
      simp only [List.filter_cons, e]
      split
      · have := ih rest
        simp only [HeldMatch, List.map_cons] at h this ⊢
        rw [this, (List.cons.inj h).1]
      · exact ih rest

end QpackRefines
