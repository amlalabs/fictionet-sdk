import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeUriFacts

/-! # Bridge: `uri.rs`, runs, paths, queries and schemes

One theorem per translated function. A run `*( class / pct-encoded )` is read
by `uri::run` to where the next octet is neither in the class nor the "%" of a
triplet: its end is `from + pctLen p` of the octets from `from`
(`Http1BridgeUriFacts`, where `spanPct_len` ties `pctLen` to the reference's
`spanPct`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-- The spec octets of a slice from a position on (none past the end). -/
abbrev sbFrom (bytes : Slice U8) (frm : Usize) : Http1Spec.Bytes :=
  specBytes (bytes.val.drop frm.val)

theorem cnt_specBytes (p : Http1Spec.Byte → Bool) (l : List U8) :
    cnt (fun b => p (specByte b)) l = ((specBytes l).takeWhile p).length := by
  induction l with
  | nil => simp [cnt_nil, specBytes]
  | cons x t ih =>
    rw [cnt_cons, ih]
    simp only [specBytes, List.map_cons, List.takeWhile_cons]
    cases p (specByte x) <;> simp

theorem specBytes_drop' (l : List U8) (k : Nat) : (specBytes l).drop k = specBytes (l.drop k) := by
  simp [specBytes, List.map_drop]

theorem pctAt_length {s : Http1Spec.Bytes} (h : pctAt s = true) : 3 ≤ s.length := by
  match s, h with
  | _ :: _ :: _ :: _, _ => simp

theorem specByte_37 : specByte 37#u8 = bPercent := by decide

/-- `uri::pct_encoded`: whether "%" HEXDIG HEXDIG is at `from`. -/
theorem pct_encoded_spec (bytes : Slice U8) (frm : Usize) :
    http1.uri.pct_encoded bytes frm = ok (pctAt (sbFrom bytes frm)) := by
  unfold http1.uri.pct_encoded
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  simp only [at_eq, bind_ok, lift]
  by_cases h0 : frm.val < bytes.val.length
  · rw [at16_lt _ _ h0, show sbFrom bytes frm = specBytes (bytes.val.drop frm.val) from rfl,
      List.drop_eq_getElem_cons h0]
    by_cases hx : bytes.val[frm.val] = 37#u8
    · have hne : ¬ ((UScalar.cast .U16 bytes.val[frm.val] : U16) != UScalar.cast .U16 37#u8) =
          true := by simp [hx]
      rw [if_f hne]
      have h1v : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
        wadd_val _ _ (by simp; omega)
      rw [h1v]
      by_cases h1 : frm.val + 1 < bytes.val.length
      · have h2v : (core.num.Usize.wrapping_add frm 2#usize).val = frm.val + 2 :=
          wadd_val _ _ (by simp; omega)
        rw [h2v, at16_lt _ _ h1, List.drop_eq_getElem_cons h1]
        by_cases h2 : frm.val + 2 < bytes.val.length
        · rw [at16_lt _ _ h2, List.drop_eq_getElem_cons h2]
          have hle : ¬ ((decide ((UScalar.cast .U16 bytes.val[frm.val + 1] : U16) > 255#u16) ||
              decide ((UScalar.cast .U16 bytes.val[frm.val + 2] : U16) > 255#u16)) = true) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact fun h => h.elim (cast16_le _) (cast16_le _)
          rw [if_f hle]
          simp only [cast8_cast16, is_hex_spec, bind_ok, specBytes, List.map_cons, pctAt, hx,
            specByte_37, beq_self_eq_true, Bool.true_and]
        · rw [at16_ge _ _ (by omega)]
          have hgt : (decide ((UScalar.cast .U16 bytes.val[frm.val + 1] : U16) > 255#u16) ||
              decide ((256#u16 : U16) > 255#u16)) = true := by simp
          rw [if_t hgt, List.drop_eq_nil_of_le (by omega)]
          rfl
      · rw [at16_ge _ _ (by omega)]
        have hgt : ∀ (y : U16), (decide ((256#u16 : U16) > 255#u16) || decide (y > 255#u16)) =
            true := by
          intro y
          simp
        rw [if_t (hgt _), List.drop_eq_nil_of_le (by omega)]
        rfl
    · have hne : ((UScalar.cast .U16 bytes.val[frm.val] : U16) != UScalar.cast .U16 37#u8) =
          true := by
        simp only [bne_iff_ne, ne_eq, cast16_eq_iff]
        exact hx
      rw [if_t hne]
      have hb : specByte bytes.val[frm.val] ≠ bPercent := by
        rw [← specByte_37]
        exact fun h => hx (Http1ChunkLine.specByte_inj h)
      congr 1
      symm
      simp only [specBytes, List.map_cons]
      match List.map specByte (List.drop (frm.val + 1) bytes.val) with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => simp [pctAt, hb]
  · rw [at16_ge _ _ (by omega)]
    have hne : ((256#u16 : U16) != UScalar.cast .U16 37#u8) = true := by decide
    rw [if_t hne]
    simp only [sbFrom]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

theorem run_loop_stop {C : Type} (CI : ascii.Class C) (bytes : Slice U8) (e : Usize) :
    http1.uri.run_loop CI bytes e false = ok e := by
  rw [http1.uri.run_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem run_loop_spec {C : Type} (CI : ascii.Class C) (p : Http1Spec.Byte → Bool)
    (hC : ∀ b, CI.has b = ok (p (specByte b))) (bytes : Slice U8) :
    ∀ (k : Nat) (e : Usize), bytes.val.length - e.val ≤ k →
      ∃ r, http1.uri.run_loop CI bytes e true = ok r ∧
        r.val = e.val + pctLen p (sbFrom bytes e) := by
  intro k
  induction k with
  | zero =>
    intro e hk
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hemax : e.val ≤ Usize.max := by scalar_tac
    obtain ⟨c, hc, hcv⟩ := scan_listed_spec CI (fun b => p (specByte b)) hC bytes e
    have hd : bytes.val.drop e.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, cnt_nil] at hcv
    have he1 : core.num.Usize.wrapping_add e c = e := by
      apply UScalar.eq_of_val_eq
      rw [wadd_val _ _ (by omega), hcv]
      rfl
    rw [http1.uri.run_loop]
    simp only [↓reduceIte, hc, bind_ok, lift, he1, pct_encoded_spec, sbFrom, hd]
    have hp : pctAt (specBytes ([] : List U8)) = false := rfl
    rw [hp]
    simp only [Bool.false_eq_true, ↓reduceIte, run_loop_stop]
    exact ⟨e, rfl, by rw [show specBytes ([] : List U8) = [] from rfl, pctLen_nil]; rfl⟩
  | succ k ih =>
    intro e hk
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hemax : e.val ≤ Usize.max := by scalar_tac
    obtain ⟨c, hc, hcv⟩ := scan_listed_spec CI (fun b => p (specByte b)) hC bytes e
    have hcle : c.val ≤ (bytes.val.drop e.val).length := by
      rw [hcv]
      exact cnt_le _ _
    rw [List.length_drop] at hcle
    have he1v : (core.num.Usize.wrapping_add e c).val = e.val + c.val := wadd_val _ _ (by omega)
    rw [cnt_specBytes] at hcv
    have hsplit := pctLen_takeWhile p (sbFrom bytes e)
    have hdropc : (sbFrom bytes e).drop c.val =
        sbFrom bytes (core.num.Usize.wrapping_add e c) := by
      simp only [sbFrom]
      rw [specBytes_drop', List.drop_drop, he1v]
    rw [← hcv, hdropc] at hsplit
    rw [http1.uri.run_loop]
    simp only [↓reduceIte, hc, bind_ok, lift, pct_encoded_spec]
    generalize hg : pctAt (sbFrom bytes (core.num.Usize.wrapping_add e c)) = g at hsplit ⊢
    cases g with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, run_loop_stop]
      refine ⟨_, rfl, ?_⟩
      rw [hsplit, he1v]
      simp
    | true =>
      simp only [↓reduceIte]
      have h3 := pctAt_length hg
      simp only [sbFrom, Http1ChunkLine.specBytes_length, List.length_drop, he1v] at h3
      have he2v : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add e c) 3#usize).val =
          e.val + c.val + 3 := by
        rw [wadd_val _ _ (by rw [he1v]; simp; omega), he1v]
        rfl
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add e c)
        3#usize) (by rw [he2v]; omega)
      refine ⟨r, hr, ?_⟩
      have hdrop3 : (sbFrom bytes e).drop (c.val + 3) =
          sbFrom bytes (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add e c) 3#usize) := by
        simp only [sbFrom]
        rw [specBytes_drop', List.drop_drop, he2v]
        congr 2
      rw [hrv, hsplit, hdrop3, he2v]
      simp only [↓reduceIte]
      omega

/-- `uri::run::<C>`: the end of the longest `*( C / pct-encoded )` at `from`. -/
theorem run_spec {C : Type} (CI : ascii.Class C) (p : Http1Spec.Byte → Bool)
    (hC : ∀ b, CI.has b = ok (p (specByte b))) (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.run CI bytes frm = ok r ∧ r.val = frm.val + pctLen p (sbFrom bytes frm) :=
  run_loop_spec CI p hC bytes _ frm (Nat.le_refl _)

theorem pathByte_eq (x : Http1Spec.Byte) : pathByte x = isPathChar x := by
  revert x
  decide +kernel

theorem queryByte_eq (x : Http1Spec.Byte) : queryByte x = isQueryChar x := by
  revert x
  decide +kernel

theorem nameByte_eq (x : Http1Spec.Byte) : nameByte x = isRegChar x := rfl

/-- `uri::path`: the end of the longest `*( "/" / pchar )` at `from`. -/
theorem path_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.path bytes frm = ok r ∧
      r.val = frm.val + pctLen isPathChar (sbFrom bytes frm) := by
  unfold http1.uri.path
  exact run_spec _ isPathChar (fun b => by have h := PathByte_has b; rw [pathByte_eq] at h; exact h) bytes frm

/-- `uri::query`: the end of the longest `*( pchar / "/" / "?" )` at `from`. -/
theorem query_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.query bytes frm = ok r ∧
      r.val = frm.val + pctLen isQueryChar (sbFrom bytes frm) := by
  unfold http1.uri.query
  exact run_spec _ isQueryChar (fun b => by have h := QueryByte_has b; rw [queryByte_eq] at h; exact h) bytes frm

theorem NameByte_has (b : U8) :
    http1.uri.NameByte.Insts.Fictionet_codecAsciiClass.has b = ok (isRegChar (specByte b)) := by
  unfold http1.uri.NameByte.Insts.Fictionet_codecAsciiClass.has
  rw [is_name_byte_spec, nameByte_eq]

/-- `uri::reg_name`: the end of the longest `*( unreserved / pct-encoded /
sub-delims )` at `from`. -/
theorem reg_name_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.reg_name bytes frm = ok r ∧
      r.val = frm.val + pctLen isRegChar (sbFrom bytes frm) := by
  unfold http1.uri.reg_name
  exact run_spec _ isRegChar NameByte_has bytes frm

/-- The length of `[ "?" query ]` at the front, read to the longest run. -/
def queryPartLen : Http1Spec.Bytes → Nat
  | [] => 0
  | x :: r => if x == bQuestion then 1 + pctLen isQueryChar r else 0

/-- `uri::query_part`: the end of `[ "?" query ]` at `from`. -/
theorem query_part_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.query_part bytes frm = ok r ∧
      r.val = frm.val + queryPartLen (sbFrom bytes frm) := by
  unfold http1.uri.query_part
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  simp only [at_eq, bind_ok, lift]
  by_cases h0 : frm.val < bytes.val.length
  · rw [at16_lt _ _ h0]
    simp only [sbFrom]
    rw [List.drop_eq_getElem_cons h0]
    simp only [specBytes, List.map_cons, queryPartLen]
    have h63 : specByte 63#u8 = bQuestion := by decide
    by_cases hx : bytes.val[frm.val] = 63#u8
    · have hq : (UScalar.cast .U16 bytes.val[frm.val] : U16) = UScalar.cast .U16 63#u8 := by
        rw [hx]
      rw [if_t hq]
      have h1v : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨r, hr, hrv⟩ := query_spec bytes (core.num.Usize.wrapping_add frm 1#usize)
      refine ⟨r, hr, ?_⟩
      rw [hrv, h1v, hx, h63]
      simp only [beq_self_eq_true, ↓reduceIte, sbFrom, h1v, specBytes]
      omega
    · have hq : ¬ (UScalar.cast .U16 bytes.val[frm.val] : U16) = UScalar.cast .U16 63#u8 :=
        fun h => hx (cast16_inj h)
      rw [if_f hq]
      refine ⟨frm, rfl, ?_⟩
      have hb : (specByte bytes.val[frm.val] == bQuestion) = false := by
        rw [beq_eq_false_iff_ne, ← h63]
        exact fun h => hx (Http1ChunkLine.specByte_inj h)
      rw [hb]
      rfl
  · rw [at16_ge _ _ (by omega)]
    have hq : ¬ (256#u16 : U16) = UScalar.cast .U16 63#u8 := by decide
    rw [if_f hq]
    refine ⟨frm, rfl, ?_⟩
    simp only [sbFrom]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-- The length of `absolute-path [ "?" query ]` at the front, read to the
longest runs; nothing when the first octet is not "/". -/
def originLen : Http1Spec.Bytes → Option Nat
  | [] => none
  | x :: r =>
    if x == bSlash then
      some (pctLen isPathChar (x :: r) +
        queryPartLen ((x :: r).drop (pctLen isPathChar (x :: r))))
    else none

/-- `uri::origin_form`: the end of `absolute-path [ "?" query ]` at `from`. -/
theorem origin_form_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.origin_form bytes frm = ok r ∧
      r.map (·.val) = (originLen (sbFrom bytes frm)).map (frm.val + ·) := by
  unfold http1.uri.origin_form
  simp only [at_eq, bind_ok, lift]
  have h47 : specByte 47#u8 = bSlash := by decide
  by_cases h0 : frm.val < bytes.val.length
  · rw [at16_lt _ _ h0]
    have hd : sbFrom bytes frm =
        specByte bytes.val[frm.val] :: specBytes (bytes.val.drop (frm.val + 1)) := by
      simp only [sbFrom]
      rw [List.drop_eq_getElem_cons h0]
      rfl
    by_cases hx : bytes.val[frm.val] = 47#u8
    · have hne : ¬ ((UScalar.cast .U16 bytes.val[frm.val] : U16) != UScalar.cast .U16 47#u8) =
          true := by simp [hx]
      rw [if_f hne]
      obtain ⟨e, he, hev⟩ := path_spec bytes frm
      obtain ⟨q, hq, hqv⟩ := query_part_spec bytes e
      simp only [he, hq, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hdrop : sbFrom bytes e =
          (sbFrom bytes frm).drop (pctLen isPathChar (sbFrom bytes frm)) := by
        simp only [sbFrom]
        rw [specBytes_drop', List.drop_drop, hev]
      rw [hdrop] at hqv
      rw [hd] at hqv hev ⊢
      simp only [originLen, hx, h47, beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [hx, h47] at hqv hev
      omega
    · have hne : ((UScalar.cast .U16 bytes.val[frm.val] : U16) != UScalar.cast .U16 47#u8) =
          true := by
        simp only [bne_iff_ne, ne_eq, cast16_eq_iff]
        exact hx
      rw [if_t hne]
      refine ⟨none, rfl, ?_⟩
      have hb : (specByte bytes.val[frm.val] == bSlash) = false := by
        rw [beq_eq_false_iff_ne, ← h47]
        exact fun h => hx (Http1ChunkLine.specByte_inj h)
      rw [hd]
      simp [originLen, hb]
  · rw [at16_ge _ _ (by omega)]
    have hne : ((256#u16 : U16) != UScalar.cast .U16 47#u8) = true := by decide
    rw [if_t hne]
    refine ⟨none, rfl, ?_⟩
    simp only [sbFrom]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

#print axioms pct_encoded_spec
#print axioms run_spec
#print axioms path_spec
#print axioms query_spec
#print axioms reg_name_spec
#print axioms query_part_spec
#print axioms origin_form_spec

end Http1Bridge
