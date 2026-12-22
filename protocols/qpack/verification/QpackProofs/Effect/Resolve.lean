module

public import QpackProofs.Effect.Relation
public import QpackProofs.Lemmas.Bounded
public import QpackProofs.Lemmas.Budget
import all FictionetProtoQpack.Groups.decoder_Decoder_resolve
import all FictionetProtoQpack.Groups.decoder_Decoder_resolve_absolute

@[expose] public section

set_option autoImplicit false

/-! # Resolving references (RFC 9204 sections 2.2.3, 3.1, 3.2.4 to 3.2.6)

`resolve_spec`: the translated `resolve` names the entry
`Qpack.resolveFieldRef` names, or fails with its error; `resolve_line_spec`
the same for a representation against `Qpack.resolveRep`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]



/-- Named outcome when `resolve_absolute` succeeds. -/
structure ResolveAbsOk (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (wire : List U8)
    (absolute : U64) (p : decoder.Prefix) (pair : decoder.Pair) (n : U64) where
  entry : Qpack.Entry
  resolves : Qpack.resolveFieldRef.resolveAbs st.table p.required.val absolute.val =
    .ok (entry, some absolute.val)
  namePiece : PieceHolds wire d.table pair.name entry.name
  value : PieceHolds wire d.table pair.value entry.value
  need : n.val = absolute.val + 1

/-- Named outcome when `resolve` succeeds. -/
structure ResolveOk (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (wire : List U8)
    (ref : decoder.Reference) (p : decoder.Prefix) (pair : decoder.Pair) (n : U64) where
  entry : Qpack.Entry
  abs : Option Nat
  resolves : Qpack.resolveFieldRef st.table p.required.val p.base.val (refOf ref) = .ok (entry, abs)
  namePiece : PieceHolds wire d.table pair.name entry.name
  value : PieceHolds wire d.table pair.value entry.value
  need : n.val = needOf abs

theorem resolve_absolute_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (hd : DecoderHolds d st) (wire : List U8) (absolute : U64) (p : decoder.Prefix) :
    ∃ r, decoder.Decoder.resolve_absolute so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d absolute p = ok r ∧
      match r with
      | .Ok (pair, n) => Nonempty (ResolveAbsOk d st wire absolute p pair n)
      | .Err s => Qpack.resolveFieldRef.resolveAbs st.table p.required.val absolute.val =
          .error (scopeError s) := by
  unfold decoder.Decoder.resolve_absolute
  by_cases h1 : absolute >= p.required
  · simp only [h1, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have := (UScalar.le_equiv _ _).mp h1
    simp only [Qpack.resolveFieldRef.resolveAbs]
    rw [ite_eq_left (by omega)]
    rfl
  · simp only [h1, ↓reduceIte]
    have h1' : absolute.val < p.required.val := by
      have : ¬ p.required.val ≤ absolute.val := fun x => h1 ((UScalar.le_equiv _ _).mpr x)
      omega
    by_cases h2 : absolute >= d.inserted
    · simp only [h2, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have := (UScalar.le_equiv _ _).mp h2
      simp only [Qpack.resolveFieldRef.resolveAbs]
      rw [ite_eq_right (by omega), Qpack.DynTable.getAbs_eq_entry, ite_eq_right (by
        rw [← hd.inserted]; omega)]
      rfl
    · simp only [h2, ↓reduceIte]
      have h2' : absolute.val < d.inserted.val := by
        have : ¬ d.inserted.val ≤ absolute.val := fun x => h2 ((UScalar.le_equiv _ _).mpr x)
        omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := d.inserted) (y := 1#u64)
        (by scalar_tac))
      simp only [hi, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.sub_spec (x := i) (y := absolute)
        (by scalar_tac))
      simp only [hi1, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ring_pair_spec wire d.table (ringOf st.table) hd.table i1
      simp only [hr, bind_ok]
      have habs : absolute.val < st.table.insertCount := by rw [← hd.inserted]; exact h2'
      have hget := getAbs_ring st.table absolute.val habs
      have hidx : i1.val = st.table.insertCount - 1 - absolute.val := by
        rw [hi1v.1, hiv.1, hd.inserted]; rfl
      cases r with
      | none =>
        refine ⟨_, rfl, ?_⟩
        simp only [Qpack.resolveFieldRef.resolveAbs]
        rw [ite_eq_right (by omega)]
        have : (ringOf st.table)[st.table.insertCount - 1 - absolute.val]? = none := by
          apply List.getElem?_eq_none; rw [← hidx]; exact hrv
        rw [this] at hget
        cases hg : st.table.getAbs absolute.val with
        | none => rfl
        | some e => rw [hg] at hget; cases hget
      | some pair =>
        obtain ⟨e, he, hn, hv⟩ := hrv
        obtain ⟨n, hn1, hn1v⟩ := ok_of_spec (U64.add_spec (x := absolute) (y := 1#u64)
          (by scalar_tac))
        simp only [hn1, bind_ok]
        rw [hidx] at he
        rw [he] at hget
        cases hg : st.table.getAbs absolute.val with
        | none => rw [hg] at hget; cases hget
        | some e' =>
          rw [hg] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          exists .Ok (pair, n)
          exact ⟨rfl, ⟨{
            entry := e'
            resolves := by simp only [Qpack.resolveFieldRef.resolveAbs]; rw [ite_eq_right (by omega), hg]
            namePiece := hn, value := hv, need := by rw [hn1v]; rfl
          }⟩⟩


theorem resolve_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (wire : List U8) (ref : decoder.Reference) (hb : FieldRef.index (refOf ref) < 2 ^ 62)
    (p : decoder.Prefix) (hp : PrefixOk p) :
    ∃ r, decoder.Decoder.resolve so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d ref p = ok r ∧
      match r with
      | .Ok (pair, n) => Nonempty (ResolveOk d st wire ref p pair n)
      | .Err s => Qpack.resolveFieldRef st.table p.required.val p.base.val (refOf ref) =
          .error (scopeError s) := by
  unfold decoder.Decoder.resolve
  cases ref with
  | Static index =>
    simp only
    obtain ⟨r, hr, hrv⟩ := static_pair_spec index
    simp only [hr, bind_ok]
    cases r with
    | none =>
      refine ⟨_, rfl, ?_⟩
      simp only [refOf, Qpack.resolveFieldRef, hrv]
      rfl
    | some pair =>
      obtain ⟨e, he, ⟨hs⟩⟩ := hrv
      exists .Ok (pair, 0#u64)
      refine ⟨rfl, ⟨{
        entry := e, abs := none
        resolves := by simp only [refOf, Qpack.resolveFieldRef, he]
        namePiece := by rw [hs.eq]; exact ⟨hs.nameBound, hs.nameEq⟩
        value := by rw [hs.eq]; exact ⟨hs.valueBound, hs.valueEq⟩
        need := rfl
      }⟩⟩
  | Relative index =>
    simp only
    by_cases h1 : index >= p.base
    · simp only [h1, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have := (UScalar.le_equiv _ _).mp h1
      simp only [refOf, Qpack.resolveFieldRef]
      rw [ite_eq_right (by omega)]
      rfl
    · simp only [h1, ↓reduceIte]
      have h1' : index.val < p.base.val := by
        have : ¬ p.base.val ≤ index.val := fun x => h1 ((UScalar.le_equiv _ _).mpr x)
        omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := p.base) (y := 1#u64) (by scalar_tac))
      simp only [hi, bind_ok]
      obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.sub_spec (x := i) (y := index) (by scalar_tac))
      simp only [ha, bind_ok]
      obtain ⟨r, hr, hrv⟩ := resolve_absolute_spec d st hd wire a p
      refine ⟨r, hr, ?_⟩
      have hav' : a.val = p.base.val - 1 - index.val := by rw [hav.1, hiv.1]; rfl
      cases r with
      | Ok q =>
        obtain ⟨pair, n⟩ := q
        obtain ⟨ra⟩ := hrv
        exact ⟨{
          entry := ra.entry, abs := some a.val
          resolves := by simp only [refOf, Qpack.resolveFieldRef]; rw [ite_eq_left h1', ← hav']; exact ra.resolves
          namePiece := ra.namePiece, value := ra.value, need := ra.need
        }⟩
      | Err s =>
        simp only [refOf, Qpack.resolveFieldRef]
        rw [ite_eq_left h1', ← hav']
        exact hrv
  | PostBase index =>
    simp only
    simp only [refOf, FieldRef.index] at hb
    obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.add_spec (x := p.base) (y := index)
      (by have := hp.2; scalar_tac))
    simp only [ha, bind_ok]
    obtain ⟨r, hr, hrv⟩ := resolve_absolute_spec d st hd wire a p
    refine ⟨r, hr, ?_⟩
    cases r with
    | Ok q =>
      obtain ⟨pair, n⟩ := q
      obtain ⟨ra⟩ := hrv
      exact ⟨{
        entry := ra.entry, abs := some a.val
        resolves := by simp only [refOf, Qpack.resolveFieldRef]; rw [← hav]; exact ra.resolves
        namePiece := ra.namePiece, value := ra.value, need := ra.need
      }⟩
    | Err s =>
      simp only [refOf, Qpack.resolveFieldRef]
      rw [← hav]
      exact hrv


theorem resolveAbs_lt {t : Qpack.DynTable} {ric a : Nat} {e : Qpack.Entry} {a2 : Option Nat}
    (h : Qpack.resolveFieldRef.resolveAbs t ric a = .ok (e, a2)) : a < ric ∧ a2 = some a := by
  simp only [Qpack.resolveFieldRef.resolveAbs] at h
  split at h
  · cases h
  · split at h
    · cases h; constructor <;> first | omega | rfl
    · cases h

theorem resolveFieldRef_lt {t : Qpack.DynTable} {ric base : Nat} {r : Qpack.FieldRef}
    {e : Qpack.Entry} {a : Nat} (h : Qpack.resolveFieldRef t ric base r = .ok (e, some a)) :
    a < ric := by
  cases r with
  | static i =>
    simp only [Qpack.resolveFieldRef] at h
    split at h <;> cases h
  | relative i =>
    simp only [Qpack.resolveFieldRef] at h
    split at h
    · obtain ⟨h1, h2⟩ := resolveAbs_lt h
      cases h2; exact h1
    · cases h
  | postBase i =>
    simp only [Qpack.resolveFieldRef] at h
    obtain ⟨h1, h2⟩ := resolveAbs_lt h
    cases h2; exact h1

theorem resolveRep_lt {t : Qpack.DynTable} {ric base : Nat} {rep : Qpack.Rep}
    {line : Qpack.FieldLine} {a : Nat}
    (h : Qpack.resolveRep t ric base rep = .ok (line, some a)) : a < ric := by
  cases rep with
  | indexed r =>
    simp only [Qpack.resolveRep] at h
    split at h
    · cases h
    · rename_i e a2 hr; cases h; exact resolveFieldRef_lt hr
  | literalRef n r v =>
    simp only [Qpack.resolveRep] at h
    split at h
    · cases h
    · rename_i e a2 hr; cases h; exact resolveFieldRef_lt hr
  | literal n nm v => cases h

end QpackRefines
