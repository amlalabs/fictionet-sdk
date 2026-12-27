module

public import HpackProofs.Lemmas.Rep
import all FictionetProtoHpack.Groups.decoder_Decoder_indexed
import all FictionetProtoHpack.Groups.decoder_Decoder_literal
import all FictionetProtoHpack.Groups.decoder_Decoder_name
import all FictionetProtoHpack.Groups.decoder_Decoder_representation
import all FictionetProtoHpack.Groups.decoder_Decoder_size_update
import all FictionetProtoHpack.Groups.decoder_meets

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for HPACK representation decoding

Single owning `Effect` module for `decoder.meets`,
`decoder.Decoder.size_update`, `decoder.Decoder.indexed`,
`decoder.Decoder.name`, `decoder.Decoder.literal`, and
`decoder.Decoder.representation`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

theorem meets_spec (m : Option Usize) (v : Usize) :
    decoder.meets m v = ok (meetsSpec (m.map (·.val)) v.val) := by
  cases m with
  | none => rfl
  | some least =>
    simp only [decoder.meets, Option.map_some, meetsSpec, ok.injEq]
    rw [decide_eq_decide, UScalar.le_equiv]

section
variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- Named result of `decoder.Decoder.size_update`. -/
structure SizeUpdateOut (d : decoder.Decoder O R) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) (done : List Hpack.Decoded) where
  res : core.result.Result Unit decoder.DecodeError
  decoder' : decoder.Decoder O R
  cursor' : decoder.Cursor
  eq : decoder.Decoder.size_update so.r so.m sr.r sr.m d block cursor = ok (res, decoder', cursor')
  rep_res : RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) cursor.started cursor.met (ctxOf d)
    (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf decoder')
    (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out res
  on_ok : res = .Ok () → RepOkStep d decoder' block cursor cursor'

theorem size_update_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) {done : List Hpack.Decoded}
    (ha : Arena out done []) (hat : cursor.at.val < block.length)
    (hb1 : 32 ≤ block.val[cursor.at.val].val) (hb2 : block.val[cursor.at.val].val < 64) :
    Nonempty (SizeUpdateOut d block cursor out done) := by
  have hcons := here_cons block cursor.at hat
  have hrep := readRep_update (limitsOf d.limits) cursor.started block.val[cursor.at.val]
    (octs (block.val.drop (cursor.at.val + 1))) hb1 hb2
  rw [← hcons] at hrep
  cases hs : cursor.started with
  | true =>
    exact ⟨{
      res := .Err .Compression
      decoder' := d
      cursor' := cursor
      eq := by unfold decoder.Decoder.size_update; simp only [hs, ↓reduceIte]
      rep_res := Or.inl (by rw [hs] at hrep ⊢; rw [hrep]; rfl)
      on_ok := fun h => by cases h
    }⟩
  | false =>
    rw [hs] at hrep
    simp only [Bool.false_eq_true, ↓reduceIte] at hrep
    obtain ⟨ri, hri, hres⟩ := read_integer_spec (limitsOf d.limits) .maxSize block cursor.at 5#u8
      Hpack.Reference.N5 rfl d.limits.max_size rfl rfl (by simp only [Slice.length] at hat; omega)
    cases ri with
    | Err e =>
      obtain ⟨rfl, hnone⟩ := hres
      exact ⟨{
        res := .Err .Compression
        decoder' := d
        cursor' := cursor
        eq := by
          unfold decoder.Decoder.size_update
          simp only [hs, Bool.false_eq_true, ↓reduceIte, hri, bind_ok,
            Library.result_branch_err, Library.result_residual_same]
        rep_res := Or.inl (by
          rw [hs, hrep]
          show (match Hpack.Reference.readInt (limitsOf d.limits) .maxSize Hpack.Reference.N5.n _ with
            | none => none | some (m, rest) => some (Hpack.Rep.sizeUpdate m, rest)) = none
          rw [hnone])
        on_ok := fun h => by cases h
      }⟩
    | Ok p =>
      obtain ⟨v, p1⟩ := p
      obtain ⟨hint, hlt1, hle1⟩ := hres
      have hrd : Hpack.Reference.readRep (limitsOf d.limits) false
          (octs (block.val.drop cursor.at.val)) =
          some (.sizeUpdate v.val, octs (block.val.drop p1.val)) := by
        rw [hrep]
        show (match Hpack.Reference.readInt (limitsOf d.limits) .maxSize Hpack.Reference.N5.n _ with
          | none => none | some (m, rest) => some (Hpack.Rep.sizeUpdate m, rest)) = _
        rw [hint]
      have hlim : (UScalar.cast .U64 d.limit).val = d.limit.val := cast_u64_usize d.limit
      by_cases big : v.val > d.limit.val
      · have c : v > UScalar.cast .U64 d.limit := (UScalar.lt_equiv _ _).mpr (by omega)
        exact ⟨{
          res := .Err .Compression
          decoder' := d
          cursor' := { cursor with «at» := p1 }
          eq := by
            unfold decoder.Decoder.size_update
            simp only [hs, Bool.false_eq_true, ↓reduceIte, hri, bind_ok,
              Library.result_branch_ok, uncurry_apply_pair, lift, c]
          rep_res := Or.inr ⟨_, _, by rw [hs]; exact hrd, by
            simp only [Hpack.step]
            rw [ite_eq_right_iff]
            intro h; simp only [ctxOf] at h; omega⟩
          on_ok := fun h => by cases h
        }⟩
      have c : ¬ v > UScalar.cast .U64 d.limit := fun c => big (by
        have := (UScalar.lt_equiv _ _).mp c; omega)
      have hsz := cast_usize_le v d.limit (by omega)
      obtain ⟨t', het, hht, hlen⟩ := ok_of_spec (table_evict_to_spec hd.table (UScalar.cast .Usize v))
      have hte := hht.tableOf_eq
      let d' : decoder.Decoder O R := { d with table := t', max_size := UScalar.cast .Usize v }
      have hstep : Hpack.step (ctxOf d) (.sizeUpdate v.val) = some (none, ctxOf d') := by
        simp only [Hpack.step, ctxOf, d', hte, hsz]
        simp only [show v.val ≤ d.limit.val by omega, ↓reduceIte]
      have hholds : BlockHolds d' := {
        table := hht.self
        size := by show Hpack.tableSize (tableOf t') ≤ (UScalar.cast .Usize v).val
                   rw [hte, hsz]; exact tableSize_evictTo_le _ _
        max_room := by show (UScalar.cast .Usize v).val ≤ (so.view t'.octets).val.length
                       have := hd.limit_room; simp only [Slice.length] at hlen; omega
        limit_room := by show d.limit.val ≤ (so.view t'.octets).val.length
                         have := hd.limit_room; simp only [Slice.length] at hlen; omega
        pending_le := hd.pending_le
        one := hd.one
      }
      by_cases h0 : cursor.at.val = 0
      · have c0 : cursor.at = 0#usize := UScalar.val_eq_imp _ _ (by rw [h0]; rfl)
        have hm := meets_spec d.pending_min (UScalar.cast .Usize v)
        rw [hsz] at hm
        exact ⟨{
          res := .Ok ()
          decoder' := d'
          cursor' := { cursor with «at» := p1, met := meetsSpec (d.pending_min.map (·.val)) v.val }
          eq := by
            unfold decoder.Decoder.size_update
            simp only [hs, Bool.false_eq_true, ↓reduceIte, hri, bind_ok,
              Library.result_branch_ok, uncurry_apply_pair, lift, c, het]
            simp only [c0, ↓reduceIte, hm, bind_ok]
            rfl
          rep_res := ⟨{
            rep := .sizeUpdate v.val
            out_opt := none
            read_eq := by rw [hs]; exact hrd
            step_eq := hstep
            arena := by simpa using ha
            started_eq := by simp [hs, Hpack.Rep.isSizeUpdate]
            met_eq := by simp [h0, metAfter, ctxOf]
          }⟩
          on_ok := fun _ => {
            holds := hholds, limit_eq := rfl, pending_eq := rfl, limits_eq := rfl
            at_lt := hlt1, at_le := hle1
            met_ok := fun _ => by show (UScalar.cast .Usize v).val ≤ d.limit.val; omega
          }
        }⟩
      · have c0 : ¬ cursor.at = 0#usize := fun e => h0 (by rw [e]; rfl)
        exact ⟨{
          res := .Ok ()
          decoder' := d'
          cursor' := { cursor with «at» := p1 }
          eq := by
            unfold decoder.Decoder.size_update
            simp only [hs, Bool.false_eq_true, ↓reduceIte, hri, bind_ok,
              Library.result_branch_ok, uncurry_apply_pair, lift, c, c0, het]
            rfl
          rep_res := ⟨{
            rep := .sizeUpdate v.val
            out_opt := none
            read_eq := by rw [hs]; exact hrd
            step_eq := hstep
            arena := by simpa using ha
            started_eq := by simp [hs, Hpack.Rep.isSizeUpdate]
            met_eq := by simp [h0, metAfter]
          }⟩
          on_ok := fun _ => {
            holds := hholds, limit_eq := rfl, pending_eq := rfl, limits_eq := rfl
            at_lt := hlt1, at_le := hle1
            met_ok := fun _ => by show (UScalar.cast .Usize v).val ≤ d.limit.val; omega
          }
        }⟩

/-- Named result of `decoder.Decoder.indexed`. -/
structure IndexedOut (d : decoder.Decoder O R) (block : Slice U8) (cursor : decoder.Cursor)
    (out : decoder.Fields) (done : List Hpack.Decoded) (s0 : Bool) where
  res : core.result.Result Unit decoder.DecodeError
  cursor' : decoder.Cursor
  out' : decoder.Fields
  eq : decoder.Decoder.indexed so.r so.m sr.r sr.m d block cursor out = ok (res, cursor', out')
  budget_eq : out'.budget = out.budget
  holds : FieldsHolds out'
  rep_res : RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) s0 cursor.met (ctxOf d)
    (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf d)
    (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' res
  on_ok : res = .Ok () → cursor.at.val < cursor'.at.val ∧ cursor'.at.val ≤ block.length ∧
    cursor'.met = cursor.met

theorem indexed_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) {done : List Hpack.Decoded}
    (ha : Arena out done []) (hat : cursor.at.val < block.length)
    (hb : 128 ≤ block.val[cursor.at.val].val) (s0 : Bool) (hst : cursor.started = true) :
    Nonempty (IndexedOut d block cursor out done s0) := by
  have hcons := here_cons block cursor.at hat
  have hrep := readRep_indexed (limitsOf d.limits) s0 block.val[cursor.at.val]
    (octs (block.val.drop (cursor.at.val + 1))) hb
  rw [← hcons] at hrep
  have hu := ha.used
  obtain ⟨ri, hri, hres⟩ := read_integer_spec (limitsOf d.limits) .fieldIndex block cursor.at 7#u8
    Hpack.Reference.N7 rfl d.limits.field_index rfl rfl (by simp only [Slice.length] at hat; omega)
  cases ri with
  | Err e =>
    obtain ⟨rfl, hnone⟩ := hres
    exact ⟨{
      res := .Err .Compression
      cursor' := cursor
      out' := out
      eq := by
        unfold decoder.Decoder.indexed
        simp only [hri, bind_ok, Library.result_branch_err, Library.result_residual_same]
      budget_eq := rfl
      holds := ha.holds
      rep_res := Or.inl (by
        rw [hrep]
        show (match Hpack.Reference.readInt (limitsOf d.limits) .fieldIndex Hpack.Reference.N7.n _ with
          | none => none | some (i, rest) => if i = 0 then none else some (Hpack.Rep.indexed i, rest)) = none
        rw [hnone])
      on_ok := fun h => by cases h
    }⟩
  | Ok p =>
    obtain ⟨i, p1⟩ := p
    obtain ⟨hint, hlt1, hle1⟩ := hres
    have hrd : i.val ≠ 0 → Hpack.Reference.readRep (limitsOf d.limits) s0
        (octs (block.val.drop cursor.at.val)) =
        some (.indexed i.val, octs (block.val.drop p1.val)) := by
      intro h0
      rw [hrep]
      show (match Hpack.Reference.readInt (limitsOf d.limits) .fieldIndex Hpack.Reference.N7.n _ with
        | none => none | some (i, rest) => if i = 0 then none else some (Hpack.Rep.indexed i, rest)) = _
      rw [hint]; simp only [h0, ↓reduceIte]
    have hr0 : i.val = 0 → Hpack.Reference.readRep (limitsOf d.limits) s0
        (octs (block.val.drop cursor.at.val)) = none := by
      intro h0
      rw [hrep]
      show (match Hpack.Reference.readInt (limitsOf d.limits) .fieldIndex Hpack.Reference.N7.n _ with
        | none => none | some (i, rest) => if i = 0 then none else some (Hpack.Rep.indexed i, rest)) = _
      rw [hint]; simp only [h0, ↓reduceIte]
    obtain ⟨pi⟩ := put_indexed_spec d hd.table i true out ha
    have hres1 := pi.idx_res
    cases hpr : pi.res with
    | Ok n =>
      rw [hpr] at hres1
      obtain ⟨e, hl, hn, ha1'⟩ := hres1
      have hi0 : i.val ≠ 0 := fun h0 => by rw [h0, lookup_zero] at hl; cases hl
      simp only [List.nil_append, ↓reduceIte] at ha1'
      obtain ⟨cl⟩ := close_spec pi.out' out.used n false ha1'
        (by rw [hu]; simp) (by rw [hn]; simp)
      have hstep : Hpack.step (ctxOf d) (.indexed i.val) = some (some ⟨e, false⟩, ctxOf d) := by
        simp only [Hpack.step]; show (Hpack.lookup (tableOf d.table) i.val).map _ = _; rw [hl]; rfl
      rcases cl.outcome with ⟨hfit, hr2, ha2⟩ | ⟨hov, hr2, hf2⟩
      · exact ⟨{
          res := .Ok ()
          cursor' := { cursor with «at» := p1 }
          out' := cl.fields'
          eq := by
            unfold decoder.Decoder.indexed
            simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
              pi.eq, hpr, cl.eq, hr2]
          budget_eq := cl.budget_eq.trans pi.budget_eq
          holds := ha2.holds
          rep_res := ⟨{
            rep := .indexed i.val
            out_opt := some ⟨e, false⟩
            read_eq := hrd hi0
            step_eq := hstep
            arena := by rw [hn, pending_split] at ha2; simpa using ha2
            started_eq := by simp [hst, Hpack.Rep.isSizeUpdate]
            met_eq := by simp [metAfter]
          }⟩
          on_ok := fun _ => ⟨hlt1, hle1, rfl⟩
        }⟩
      · exact ⟨{
          res := .Err .TooLarge
          cursor' := { cursor with «at» := p1 }
          out' := pi.out'
          eq := by
            unfold decoder.Decoder.indexed
            simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
              pi.eq, hpr, cl.eq, hr2, hf2]
          budget_eq := pi.budget_eq
          holds := ha1'.holds
          rep_res := Or.inr ⟨{
            rep := .indexed i.val
            rest := octs (block.val.drop p1.val)
            field := ⟨e, false⟩
            ctx'' := ctxOf d
            read_eq := hrd hi0
            step_eq := hstep
            over := by
              rw [pi.budget_eq] at hov
              simp only [List.length_append, Hpack.entrySize] at hov ⊢; omega
          }⟩
          on_ok := fun h => by cases h
        }⟩
    | Err e1 =>
      rw [hpr] at hres1
      obtain ⟨c1, ha1c⟩ := pi.arena_any
      cases e1 with
      | Compression =>
        have hl : Hpack.lookup (tableOf d.table) i.val = none := hres1
        exact ⟨{
          res := .Err .Compression
          cursor' := { cursor with «at» := p1 }
          out' := pi.out'
          eq := by
            unfold decoder.Decoder.indexed
            simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair, pi.eq, hpr]
          budget_eq := pi.budget_eq
          holds := ha1c.holds
          rep_res := by
            by_cases hi0 : i.val = 0
            · exact Or.inl (hr0 hi0)
            · refine Or.inr ⟨_, _, hrd hi0, ?_⟩
              simp only [Hpack.step]; show (Hpack.lookup (tableOf d.table) i.val).map _ = _; rw [hl]; rfl
          on_ok := fun h => by cases h
        }⟩
      | TooLarge =>
        obtain ⟨e, hl, hov⟩ := hres1
        have hi0 : i.val ≠ 0 := fun h0 => by rw [h0, lookup_zero] at hl; cases hl
        exact ⟨{
          res := .Err .TooLarge
          cursor' := { cursor with «at» := p1 }
          out' := pi.out'
          eq := by
            unfold decoder.Decoder.indexed
            simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair, pi.eq, hpr]
          budget_eq := pi.budget_eq
          holds := ha1c.holds
          rep_res := Or.inr ⟨{
            rep := .indexed i.val
            rest := octs (block.val.drop p1.val)
            field := ⟨e, false⟩
            ctx'' := ctxOf d
            read_eq := hrd hi0
            step_eq := by
              simp only [Hpack.step]; show (Hpack.lookup (tableOf d.table) i.val).map _ = _; rw [hl]; rfl
            over := by
              have := flat_le_charge done
              simp only [↓reduceIte, List.length_nil, Hpack.entrySize] at hov ⊢; omega
          }⟩
          on_ok := fun h => by cases h
        }⟩

/-- Named result of `decoder.Decoder.name`. -/
structure NameOut (d : decoder.Decoder O R) (block : Slice U8) (i : U64) (p1 : Usize)
    (out : decoder.Fields) (done : List Hpack.Decoded) where
  res : core.result.Result (Usize × Usize) decoder.DecodeError
  out' : decoder.Fields
  eq : decoder.Decoder.name so.r so.m sr.r sr.m d block i p1 out = ok (res, out')
  budget_eq : out'.budget = out.budget
  holds : FieldsHolds out'
  name_res : NameResult (limitsOf d.limits) (tableOf d.table) i.val block p1.val out.budget.val
    (flat done).length done out' res

theorem name_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8) (i : U64) (p1 : Usize)
    (out : decoder.Fields) {done : List Hpack.Decoded} (ha : Arena out done [])
    (hp1 : p1.val ≤ block.length) :
    Nonempty (NameOut d block i p1 out done) := by
  have hu := ha.used
  by_cases h0 : i.val = 0
  · have c : i = 0#u64 := UScalar.val_eq_imp _ _ (by rw [h0]; rfl)
    obtain ⟨rs⟩ := read_string_spec (limitsOf d.limits) block p1 d.limits.string_length rfl rfl out hp1 ha
    have hn : nameRead (limitsOf d.limits) (tableOf d.table) i.val (octs (block.val.drop p1.val)) =
        Hpack.Reference.readStr (limitsOf d.limits) (octs (block.val.drop p1.val)) := by
      simp [nameRead, h0]
    have hres := rs.str_res
    obtain ⟨c1, ha1⟩ := rs.arena_any
    cases hrr : rs.res with
    | Ok e =>
      rw [hrr] at hres
      obtain ⟨so_⟩ := hres
      have hu1 := so_.arena.used
      obtain ⟨n, hn1, hnv, -⟩ := ok_of_spec (Usize.sub_spec (x := rs.out'.used) (y := out.used)
        (by simp only [List.nil_append, List.length_nil, Nat.add_zero] at hu hu1; omega))
      exact ⟨{
        res := .Ok (n, e)
        out' := rs.out'
        eq := by
          unfold decoder.Decoder.name
          simp only [c, ↓reduceIte, rs.eq, hrr, bind_ok, uncurry_apply_pair, hn1]
        budget_eq := rs.budget_eq
        holds := so_.arena.holds
        name_res := ⟨{
          nm := so_.str
          read_eq := by rw [hn, so_.read_eq]
          len_eq := by simp only [List.nil_append, List.length_nil, Nat.add_zero] at hu hu1; omega
          arena := by simpa using so_.arena
          p1_le := by have := so_.start_lt; omega
          p2_le := so_.e_le
        }⟩
      }⟩
    | Err e1 =>
      rw [hrr] at hres
      cases e1 with
      | Compression =>
        exact ⟨{
          res := .Err .Compression
          out' := rs.out'
          eq := by
            unfold decoder.Decoder.name
            simp only [c, ↓reduceIte, rs.eq, hrr, bind_ok, uncurry_apply_pair]
          budget_eq := rs.budget_eq
          holds := ha1.holds
          name_res := by show nameRead _ _ _ _ = none; rw [hn]; exact hres
        }⟩
      | TooLarge =>
        exact ⟨{
          res := .Err .TooLarge
          out' := rs.out'
          eq := by
            unfold decoder.Decoder.name
            simp only [c, ↓reduceIte, rs.eq, hrr, bind_ok, uncurry_apply_pair]
          budget_eq := rs.budget_eq
          holds := ha1.holds
          name_res := by
            rcases hres with h | ⟨s, r', hs, hov⟩
            · exact Or.inl (by rw [hn]; exact h)
            · exact Or.inr ⟨s, r', by rw [hn, hs], by simpa using hov⟩
        }⟩
  · have c : ¬ i = 0#u64 := fun e => h0 (by rw [e]; rfl)
    obtain ⟨pi⟩ := put_indexed_spec d hd.table i false out ha
    have hn : nameRead (limitsOf d.limits) (tableOf d.table) i.val (octs (block.val.drop p1.val)) =
        (Hpack.lookup (tableOf d.table) i.val).map fun e => (e.name, octs (block.val.drop p1.val)) := by
      simp [nameRead, h0]
    have hres := pi.idx_res
    obtain ⟨c1, ha1⟩ := pi.arena_any
    cases hpr : pi.res with
    | Ok n =>
      rw [hpr] at hres
      obtain ⟨e, hl, hnv, has⟩ := hres
      exact ⟨{
        res := .Ok (n, p1)
        out' := pi.out'
        eq := by
          unfold decoder.Decoder.name
          simp only [c, ↓reduceIte, pi.eq, hpr, bind_ok, uncurry_apply_pair]
        budget_eq := pi.budget_eq
        holds := has.holds
        name_res := ⟨{
          nm := e.name
          read_eq := by rw [hn, hl]; rfl
          len_eq := hnv
          arena := by simpa using has
          p1_le := Nat.le_refl _
          p2_le := hp1
        }⟩
      }⟩
    | Err e1 =>
      rw [hpr] at hres
      cases e1 with
      | Compression =>
        exact ⟨{
          res := .Err .Compression
          out' := pi.out'
          eq := by
            unfold decoder.Decoder.name
            simp only [c, ↓reduceIte, pi.eq, hpr, bind_ok, uncurry_apply_pair]
          budget_eq := pi.budget_eq
          holds := ha1.holds
          name_res := by
            show nameRead _ _ _ _ = none
            rw [hn, show Hpack.lookup (tableOf d.table) i.val = none from hres]; rfl
        }⟩
      | TooLarge =>
        obtain ⟨e, hl, hov⟩ := hres
        exact ⟨{
          res := .Err .TooLarge
          out' := pi.out'
          eq := by
            unfold decoder.Decoder.name
            simp only [c, ↓reduceIte, pi.eq, hpr, bind_ok, uncurry_apply_pair]
          budget_eq := pi.budget_eq
          holds := ha1.holds
          name_res := Or.inr ⟨e.name, _, by rw [hn, hl]; rfl, by
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil] at hov; omega⟩
        }⟩

/-- Named decoder/cursor preservation postcondition when a literal succeeds. -/
structure LitOkStep (d d' : decoder.Decoder O R) (block : Slice U8)
    (cursor cursor' : decoder.Cursor) : Prop where
  holds : BlockHolds d'
  limit_eq : d'.limit = d.limit
  pending_eq : d'.pending_min = d.pending_min
  limits_eq : d'.limits = d.limits
  max_eq : d'.max_size = d.max_size
  at_lt : cursor.at.val < cursor'.at.val
  at_le : cursor'.at.val ≤ block.length
  met_eq : cursor'.met = cursor.met

/-- Named result of `decoder.Decoder.literal`. -/
structure LiteralOut (d : decoder.Decoder O R) (block : Slice U8) (cursor : decoder.Cursor)
    (p : U8) (k : Hpack.LitKind) (out : decoder.Fields) (done : List Hpack.Decoded) (s0 : Bool) where
  res : core.result.Result Unit decoder.DecodeError
  decoder' : decoder.Decoder O R
  cursor' : decoder.Cursor
  out' : decoder.Fields
  eq : decoder.Decoder.literal so.r so.m sr.r sr.m d block cursor p (ixOf k) out =
    ok (res, decoder', cursor', out')
  budget_eq : out'.budget = out.budget
  holds : FieldsHolds out'
  rep_res : RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) s0 cursor.met (ctxOf d)
    (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf decoder')
    (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' res
  on_ok : res = .Ok () → LitOkStep d decoder' block cursor cursor'

theorem literal_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (p : U8) (k : Hpack.LitKind) (hp : p.val = k.prefixBits)
    (out : decoder.Fields) {done : List Hpack.Decoded} (ha : Arena out done [])
    (hat : cursor.at.val < block.length) (s0 : Bool) (hst : cursor.started = true)
    (hrep : Hpack.Reference.readRep (limitsOf d.limits) s0 (octs (block.val.drop cursor.at.val)) =
      Hpack.Reference.readLiteral (limitsOf d.limits) k (octs (block.val.drop cursor.at.val))) :
    Nonempty (LiteralOut d block cursor p k out done s0) := by
  set L := limitsOf d.limits with hL
  set here := octs (block.val.drop cursor.at.val) with hhere
  have hu := ha.used
  have hfc := flat_le_charge done
  obtain ⟨ri, hri, hres⟩ := read_integer_spec L .nameIndex block cursor.at p
    (Hpack.Reference.litSize k) (by rw [hp, Hpack.Reference.litSize_n]) d.limits.name_index rfl rfl
    (by simp only [Slice.length] at hat; omega)
  rw [Hpack.Reference.litSize_n] at hres
  cases ri with
  | Err e =>
    obtain ⟨rfl, hnone⟩ := hres
    exact ⟨{
      res := .Err .Compression
      decoder' := d
      cursor' := cursor
      out' := out
      eq := by
        unfold decoder.Decoder.literal
        simp only [hri, bind_ok, Library.result_branch_err, Library.result_residual_same]
      budget_eq := rfl
      holds := ha.holds
      rep_res := Or.inl (by rw [hrep, Hpack.Reference.readLiteral_eq, hnone])
      on_ok := fun h => by cases h
    }⟩
  | Ok q =>
    obtain ⟨i, p1⟩ := q
    obtain ⟨hint, hlt1, hle1⟩ := hres
    obtain ⟨nm_out⟩ := name_spec d hd block i p1 out ha (by simp only [Slice.length]; omega)
    have hres1 := nm_out.name_res
    cases hnr1 : nm_out.res with
    | Ok np =>
      obtain ⟨n, p2⟩ := np
      rw [hnr1] at hres1
      obtain ⟨nok⟩ := hres1
      obtain ⟨rs2⟩ := read_string_spec L block p2 d.limits.string_length rfl rfl nm_out.out'
        nok.p2_le nok.arena
      have hres2 := rs2.str_res
      obtain ⟨c2, ha2c⟩ := rs2.arena_any
      have hbt : rs2.out'.budget = out.budget := rs2.budget_eq.trans nm_out.budget_eq
      cases hrr2 : rs2.res with
      | Ok e =>
        rw [hrr2] at hres2
        obtain ⟨sv⟩ := hres2
        let v := sv.str
        have hv := sv.read_eq
        have ha2 := sv.arena
        have hp2e := sv.start_lt
        have hel := sv.e_le
        obtain ⟨rep, hrl, hstep, hsz⟩ := lit_read L k (ctxOf d) here i.val _ hint nok.nm _ v _
          nok.read_eq hv
        have hrd : Hpack.Reference.readRep L s0 here = some (rep, octs (block.val.drop e.val)) := by
          rw [hrep, hrl]
        have hnl : n.val ≤ (nok.nm ++ v).length := by simp [nok.len_eq]
        have hst0 : out.used.val = (flat done).length := by simp at hu; omega
        have hpend : ∀ nv, pending (nok.nm ++ v) n.val nv = ⟨⟨nok.nm, v⟩, nv⟩ := by
          intro nv; rw [nok.len_eq]; exact pending_split nok.nm v nv
        have hbig : out.budget.val < charge done + (nok.nm ++ v).length + 32 →
            Nonempty (RepTooLarge L s0 (ctxOf d) here out.budget.val done) := fun hov =>
          lit_too_large L k (ctxOf d) here s0 i.val _ out.budget.val done hrep hint nok.nm _ v _
            nok.read_eq hv (by simp only [List.length_append] at hov; omega)
        have hmet_rep : metAfter (decide (cursor.at.val = 0)) rep (ctxOf d).pendingMin cursor.met =
            cursor.met := by
          simp [metAfter]; cases rep <;> simp_all [Hpack.Rep.isSizeUpdate]
        cases k with
        | incremental =>
          obtain ⟨cl⟩ := close_spec rs2.out' out.used n false ha2 hst0 hnl
          rcases cl.outcome with ⟨hfit, hr3, ha3⟩ | ⟨hov, hr3, hf3⟩
          · rw [hpend] at ha3
            have hu3 := ha3.used
            have ho3 := ha3.octets
            simp only [flat_append, flat_singleton, List.length_append, List.length_nil,
              Nat.add_zero] at hu3
            obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (Usize.sub_spec (x := cl.fields'.used)
              (y := out.used) (by omega))
            obtain ⟨vl, hvl, hvlv, -⟩ := ok_of_spec (Usize.sub_spec (x := i3) (y := n)
              (by rw [hi3v, nok.len_eq]; omega))
            have hvl' : vl.val = v.length := by rw [hvlv, hi3v, nok.len_eq]; omega
            obtain ⟨h1, h2⟩ := last_field cl.fields' done nok.nm v false ha3
            obtain ⟨t, hins, hth, htl⟩ := ok_of_spec (table_insert_spec hd.table d.max_size
              (by simpa using hd.max_room) (alloc.vec.Vec.deref cl.fields'.octets) out.used n vl
              (by have hder : (alloc.vec.Vec.deref cl.fields'.octets).length = cl.fields'.octets.val.length := by
                    simp [alloc.vec.Vec.deref, Slice.length, Slice.from_val]
                  rw [hder, hvl', nok.len_eq, hst0]; have := ha3.room; omega))
            have hfield : (⟨octs (((alloc.vec.Vec.deref cl.fields'.octets).val.drop out.used.val).take n.val),
                octs (((alloc.vec.Vec.deref cl.fields'.octets).val.drop (out.used.val + n.val)).take
                  vl.val)⟩ : Hpack.Field) = ⟨nok.nm, v⟩ := by
              have hder : (alloc.vec.Vec.deref cl.fields'.octets).val = cl.fields'.octets.val := by
                simp [alloc.vec.Vec.deref, Slice.from_val]
              rw [hder, hst0, nok.len_eq, hvl', h1, h2]
            rw [hfield] at hth
            have hte := hth.tableOf_eq
            exact ⟨{
              res := .Ok ()
              decoder' := { d with table := t }
              cursor' := { cursor with «at» := e }
              out' := cl.fields'
              eq := by
                unfold decoder.Decoder.literal
                simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                  nm_out.eq, hnr1, rs2.eq, hrr2, ixOf, cl.eq, hr3, hi3, hvl, hins]
              budget_eq := cl.budget_eq.trans hbt
              holds := ha3.holds
              rep_res := ⟨{
                rep := rep
                out_opt := some ⟨⟨nok.nm, v⟩, false⟩
                read_eq := hrd
                step_eq := by rw [hstep]; simp [litStep, ctxOf, hte]
                arena := by simpa using ha3
                started_eq := by simp [hst, hsz]
                met_eq := hmet_rep.symm
              }⟩
              on_ok := fun _ => {
                holds := {
                  table := hth.self
                  size := by show Hpack.tableSize (tableOf t) ≤ d.max_size.val
                             rw [hte]; exact tableSize_insertEntry_le _ _ _
                  max_room := by show d.max_size.val ≤ (so.view t.octets).val.length
                                 have := hd.max_room; simp only [Slice.length] at htl; omega
                  limit_room := by show d.limit.val ≤ (so.view t.octets).val.length
                                   have := hd.limit_room; simp only [Slice.length] at htl; omega
                  pending_le := hd.pending_le
                  one := hd.one
                }
                limit_eq := rfl, pending_eq := rfl, limits_eq := rfl, max_eq := rfl
                at_lt := by have := nok.p1_le; show cursor.at.val < e.val; omega
                at_le := hel, met_eq := rfl
              }
            }⟩
          · exact ⟨{
              res := .Err .TooLarge
              decoder' := d
              cursor' := { cursor with «at» := e }
              out' := rs2.out'
              eq := by
                unfold decoder.Decoder.literal
                simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                  nm_out.eq, hnr1, rs2.eq, hrr2, ixOf, cl.eq, hr3, hf3]
              budget_eq := hbt
              holds := ha2.holds
              rep_res := Or.inr (hbig (by rw [hbt] at hov; exact hov))
              on_ok := fun h => by cases h
            }⟩
        | withoutIndexing =>
          obtain ⟨cl⟩ := close_spec rs2.out' out.used n false ha2 hst0 hnl
          rcases cl.outcome with ⟨hfit, hr3, ha3⟩ | ⟨hov, hr3, hf3⟩
          · rw [hpend] at ha3
            exact ⟨{
              res := .Ok ()
              decoder' := d
              cursor' := { cursor with «at» := e }
              out' := cl.fields'
              eq := by
                unfold decoder.Decoder.literal
                simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                  nm_out.eq, hnr1, rs2.eq, hrr2, ixOf, cl.eq, hr3]
              budget_eq := cl.budget_eq.trans hbt
              holds := ha3.holds
              rep_res := ⟨{
                rep := rep
                out_opt := some ⟨⟨nok.nm, v⟩, false⟩
                read_eq := hrd
                step_eq := by rw [hstep]; simp [litStep]
                arena := by simpa using ha3
                started_eq := by simp [hst, hsz]
                met_eq := hmet_rep.symm
              }⟩
              on_ok := fun _ => {
                holds := hd, limit_eq := rfl, pending_eq := rfl, limits_eq := rfl, max_eq := rfl
                at_lt := by have := nok.p1_le; show cursor.at.val < e.val; omega
                at_le := hel, met_eq := rfl
              }
            }⟩
          · exact ⟨{
              res := .Err .TooLarge
              decoder' := d
              cursor' := { cursor with «at» := e }
              out' := rs2.out'
              eq := by
                unfold decoder.Decoder.literal
                simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                  nm_out.eq, hnr1, rs2.eq, hrr2, ixOf, cl.eq, hr3, hf3]
              budget_eq := hbt
              holds := ha2.holds
              rep_res := Or.inr (hbig (by rw [hbt] at hov; exact hov))
              on_ok := fun h => by cases h
            }⟩
        | neverIndexed =>
          obtain ⟨cl⟩ := close_spec rs2.out' out.used n true ha2 hst0 hnl
          rcases cl.outcome with ⟨hfit, hr3, ha3⟩ | ⟨hov, hr3, hf3⟩
          · rw [hpend] at ha3
            exact ⟨{
              res := .Ok ()
              decoder' := d
              cursor' := { cursor with «at» := e }
              out' := cl.fields'
              eq := by
                unfold decoder.Decoder.literal
                simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                  nm_out.eq, hnr1, rs2.eq, hrr2, ixOf, cl.eq, hr3]
              budget_eq := cl.budget_eq.trans hbt
              holds := ha3.holds
              rep_res := ⟨{
                rep := rep
                out_opt := some ⟨⟨nok.nm, v⟩, true⟩
                read_eq := hrd
                step_eq := by rw [hstep]; simp [litStep]
                arena := by simpa using ha3
                started_eq := by simp [hst, hsz]
                met_eq := hmet_rep.symm
              }⟩
              on_ok := fun _ => {
                holds := hd, limit_eq := rfl, pending_eq := rfl, limits_eq := rfl, max_eq := rfl
                at_lt := by have := nok.p1_le; show cursor.at.val < e.val; omega
                at_le := hel, met_eq := rfl
              }
            }⟩
          · exact ⟨{
              res := .Err .TooLarge
              decoder' := d
              cursor' := { cursor with «at» := e }
              out' := rs2.out'
              eq := by
                unfold decoder.Decoder.literal
                simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                  nm_out.eq, hnr1, rs2.eq, hrr2, ixOf, cl.eq, hr3, hf3]
              budget_eq := hbt
              holds := ha2.holds
              rep_res := Or.inr (hbig (by rw [hbt] at hov; exact hov))
              on_ok := fun h => by cases h
            }⟩
      | Err e2 =>
        rw [hrr2] at hres2
        cases e2 with
        | Compression =>
          exact ⟨{
            res := .Err .Compression
            decoder' := d
            cursor' := cursor
            out' := rs2.out'
            eq := by
              unfold decoder.Decoder.literal
              simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                nm_out.eq, hnr1, rs2.eq, hrr2, Library.result_branch_err, Library.result_residual_same]
            budget_eq := hbt
            holds := ha2c.holds
            rep_res := Or.inl (by rw [hrep]; exact lit_value_none L k (ctxOf d) here i.val _ hint nok.nm _ nok.read_eq hres2)
            on_ok := fun h => by cases h
          }⟩
        | TooLarge =>
          exact ⟨{
            res := .Err .TooLarge
            decoder' := d
            cursor' := cursor
            out' := rs2.out'
            eq := by
              unfold decoder.Decoder.literal
              simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
                nm_out.eq, hnr1, rs2.eq, hrr2, Library.result_branch_err, Library.result_residual_same]
            budget_eq := hbt
            holds := ha2c.holds
            rep_res := by
              rcases hres2 with hn | ⟨v, last, hv, hov⟩
              · have hnone := lit_value_none L k (ctxOf d) here i.val _ hint nok.nm _ nok.read_eq hn
                left; left; rw [hrep]; exact hnone
              · refine Or.inr (lit_too_large L k (ctxOf d) here s0 i.val _ out.budget.val done hrep hint
                  nok.nm _ v last nok.read_eq hv ?_)
                rw [nm_out.budget_eq] at hov
                have := flat_le_charge done; omega
            on_ok := fun h => by cases h
          }⟩
    | Err e1 =>
      rw [hnr1] at hres1
      cases e1 with
      | Compression =>
        exact ⟨{
          res := .Err .Compression
          decoder' := d
          cursor' := cursor
          out' := nm_out.out'
          eq := by
            unfold decoder.Decoder.literal
            simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
              nm_out.eq, hnr1, Library.result_branch_err, Library.result_residual_same]
          budget_eq := nm_out.budget_eq
          holds := nm_out.holds
          rep_res := by
            show Hpack.Reference.readRep L s0 here = none ∨ _
            rw [hrep]; exact lit_name_none L k (ctxOf d) here i.val _ hint hres1
          on_ok := fun h => by cases h
        }⟩
      | TooLarge =>
        exact ⟨{
          res := .Err .TooLarge
          decoder' := d
          cursor' := cursor
          out' := nm_out.out'
          eq := by
            unfold decoder.Decoder.literal
            simp only [hri, bind_ok, Library.result_branch_ok, uncurry_apply_pair,
              nm_out.eq, hnr1, Library.result_branch_err, Library.result_residual_same]
          budget_eq := nm_out.budget_eq
          holds := nm_out.holds
          rep_res := by
            rcases hres1 with hn | ⟨nm, A, hn, hov⟩
            · exact Or.inl (by rw [hrep]; exact lit_name_none L k (ctxOf d) here i.val _ hint hn)
            · cases hv : Hpack.Reference.readStr L A with
              | none =>
                have hnone := lit_value_none L k (ctxOf d) here i.val _ hint nm _ hn hv
                left; left; rw [hrep]; exact hnone
              | some q =>
                obtain ⟨v, last⟩ := q
                refine Or.inr (lit_too_large L k (ctxOf d) here s0 i.val _ out.budget.val done hrep hint
                  nm _ v last hn hv ?_)
                have := flat_le_charge done; omega
          on_ok := fun h => by cases h
        }⟩

/-- Named result of `decoder.Decoder.representation`. -/
structure RepOut (d : decoder.Decoder O R) (block : Slice U8) (cursor : decoder.Cursor)
    (out : decoder.Fields) (done : List Hpack.Decoded) where
  res : core.result.Result Unit decoder.DecodeError
  decoder' : decoder.Decoder O R
  cursor' : decoder.Cursor
  out' : decoder.Fields
  eq : decoder.Decoder.representation so.r so.m sr.r sr.m d block cursor out =
    ok (res, decoder', cursor', out')
  budget_eq : out'.budget = out.budget
  holds : FieldsHolds out'
  rep_res : RepResult (limitsOf d.limits) (decide (cursor.at.val = 0)) cursor.started cursor.met (ctxOf d)
    (octs (block.val.drop cursor.at.val)) out.budget.val done (ctxOf decoder')
    (octs (block.val.drop cursor'.at.val)) cursor'.started cursor'.met out' res
  on_ok : res = .Ok () → RepOkStep d decoder' block cursor cursor'

theorem representation_spec (d : decoder.Decoder O R) (hd : BlockHolds d) (block : Slice U8)
    (cursor : decoder.Cursor) (out : decoder.Fields) {done : List Hpack.Decoded}
    (ha : Arena out done []) (hat : cursor.at.val < block.length)
    (hmet : cursor.met = true → d.max_size.val ≤ d.limit.val) :
    Nonempty (RepOut d block cursor out done) := by
  have hlb : cursor.at.val < block.val.length := by simpa using hat
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec block cursor.at hlb)
  have hbl := u8_lt b
  have hbits := bits_high b.val hbl
  have hb' : block.val[cursor.at.val] = b := hbv.symm
  have hlit : ∀ (k : Hpack.LitKind) (p : U8), p.val = k.prefixBits → b.val < 128 →
      (64 ≤ b.val ∨ b.val < 32) → kindOf b.val = k →
      (decoder.Decoder.representation so.r so.m sr.r sr.m d block cursor out =
        decoder.Decoder.literal so.r so.m sr.r sr.m d block { cursor with started := true } p (ixOf k) out) →
      Nonempty (RepOut d block cursor out done) := by
    intro k p hp h1 h2 hk heq
    have hrep : Hpack.Reference.readRep (limitsOf d.limits) cursor.started
        (octs (block.val.drop cursor.at.val)) =
        Hpack.Reference.readLiteral (limitsOf d.limits) k (octs (block.val.drop cursor.at.val)) := by
      rw [here_cons block cursor.at hat, hb', readRep_literal _ _ b _ h1 h2, hk]
    obtain ⟨lo⟩ := literal_spec d hd block { cursor with started := true } p k hp out ha hat
      cursor.started rfl hrep
    exact ⟨{
      res := lo.res
      decoder' := lo.decoder'
      cursor' := lo.cursor'
      out' := lo.out'
      eq := by rw [heq, lo.eq]
      budget_eq := lo.budget_eq
      holds := lo.holds
      rep_res := lo.rep_res
      on_ok := fun h =>
        let ok1 := lo.on_ok h
        { holds := ok1.holds, limit_eq := ok1.limit_eq, pending_eq := ok1.pending_eq
          limits_eq := ok1.limits_eq, at_lt := ok1.at_lt, at_le := ok1.at_le
          met_ok := fun hm => by rw [ok1.max_eq, ok1.limit_eq]; rw [ok1.met_eq] at hm; exact hmet hm }
    }⟩
  by_cases c7 : 128 ≤ b.val
  · obtain ⟨io⟩ := indexed_spec d hd block { cursor with started := true } out ha hat
      (by rw [hb']; exact c7) cursor.started rfl
    exact ⟨{
      res := io.res
      decoder' := d
      cursor' := io.cursor'
      out' := io.out'
      eq := by
        unfold decoder.Decoder.representation
        simp only [hb, bind_ok, lift, and_flag,
          show (b.val &&& (128#u8).val ≠ 0) = True from eq_true (hbits.1.mpr c7),
          decide_true, ↓reduceIte, io.eq]
        rfl
      budget_eq := io.budget_eq
      holds := io.holds
      rep_res := io.rep_res
      on_ok := fun h => by
        obtain ⟨h1, h2, h3⟩ := io.on_ok h
        exact {
          holds := hd, limit_eq := rfl, pending_eq := rfl, limits_eq := rfl
          at_lt := h1, at_le := h2, met_ok := fun hm => by rw [h3] at hm; exact hmet hm }
    }⟩
  have n7 : ¬ (b.val &&& (128#u8).val ≠ 0) := fun h => c7 (hbits.1.mp h)
  by_cases c6 : 64 ≤ b.val
  · exact hlit .incremental 6#u8 rfl (by omega) (Or.inl c6) (by simp [kindOf, c6]) (by
      unfold decoder.Decoder.representation
      simp only [hb, bind_ok, lift, and_flag, n7, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (b.val &&& (64#u8).val ≠ 0) = True from eq_true ((hbits.2.1 (by omega)).mpr c6),
        decide_true, ixOf])
  have n6 : ¬ (b.val &&& (64#u8).val ≠ 0) := fun h => c6 ((hbits.2.1 (by omega)).mp h)
  by_cases c5 : 32 ≤ b.val
  · obtain ⟨su⟩ := size_update_spec d hd block cursor out ha hat (by rw [hb']; exact c5) (by rw [hb']; omega)
    exact ⟨{
      res := su.res
      decoder' := su.decoder'
      cursor' := su.cursor'
      out' := out
      eq := by
        unfold decoder.Decoder.representation
        simp only [hb, bind_ok, lift, and_flag, n7, n6, decide_false, Bool.false_eq_true, ↓reduceIte,
          show (b.val &&& (32#u8).val ≠ 0) = True from eq_true ((hbits.2.2.1 (by omega)).mpr c5),
          decide_true, su.eq]
        rfl
      budget_eq := rfl
      holds := ha.holds
      rep_res := su.rep_res
      on_ok := su.on_ok
    }⟩
  have n5 : ¬ (b.val &&& (32#u8).val ≠ 0) := fun h => c5 ((hbits.2.2.1 (by omega)).mp h)
  by_cases c4 : 16 ≤ b.val
  · exact hlit .neverIndexed 4#u8 rfl (by omega) (Or.inr (by omega))
      (by simp [kindOf, c4, show ¬ 64 ≤ b.val by omega]) (by
        unfold decoder.Decoder.representation
        simp only [hb, bind_ok, lift, and_flag, n7, n6, n5, decide_false, Bool.false_eq_true, ↓reduceIte,
          show (b.val &&& (16#u8).val ≠ 0) = True from eq_true ((hbits.2.2.2 (by omega)).mpr c4),
          decide_true, ixOf])
  have n4 : ¬ (b.val &&& (16#u8).val ≠ 0) := fun h => c4 ((hbits.2.2.2 (by omega)).mp h)
  exact hlit .withoutIndexing 4#u8 rfl (by omega) (Or.inr (by omega))
    (by simp [kindOf, c4, show ¬ 64 ≤ b.val by omega]) (by
      unfold decoder.Decoder.representation
      simp only [hb, bind_ok, lift, and_flag, n7, n6, n5, n4, decide_false, Bool.false_eq_true,
        ↓reduceIte, ixOf])

end

end HpackRefines
