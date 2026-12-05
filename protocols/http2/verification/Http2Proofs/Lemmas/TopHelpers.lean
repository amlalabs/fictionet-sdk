import Http2Proofs.Lemmas.Read
import Http2Proofs.Lemmas.Send

/-! # Invariants and frame-splitting helpers for the top-level HTTP/2 theorems

Provides `Inv`, `fold_eq`, octet counting (`feed_count`), frame splitting
(`split_of`, `split_inv`, `complete_of_none`), early header refusal analysis
(`early_core`, `fields_hdr`, `hdr_early`), and `EmitSpecOut` length helpers. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-! ## The states the reader reaches -/

/-- What every state the reader reaches from a fresh parser keeps: its
numbers fit their fields, and the header parser has read at most eight
octets while the header is read. -/
def Inv (c : Cfg) : Prop := c.Fits ∧ (c.state = .Header → c.hp.read.val ≤ 8)

theorem inv_c0 (mx : U32) : Inv (c0 mx) := ⟨fits_c0 mx, fun _ => by simp [c0, hp0]⟩

theorem inv_refusal (mx : U32) (e : http2.Error) : Inv (refusal mx e) :=
  ⟨fits_refusal mx e, fun h => by simp [refusal, c0] at h⟩

theorem inv_advance {c c' : Cfg} (h : advanceC c = .ok c') (hc : c.Fits) (hs : c.state ≠ .Header) :
    Inv c' := by
  refine ⟨advanceC_fits hc h, fun hh => ?_⟩
  exact absurd (advanceC_header h hh).1 hs

theorem inv_byte (c : Cfg) (hi : Inv c) (b : U8) : Inv (byteC c b) := by
  obtain ⟨hc, hh⟩ := hi
  have hmb := max_big
  unfold byteC
  split
  · exact ⟨hc, hh⟩
  cases ha : advByteC c b with
  | error e => exact inv_refusal _ e
  | ok c' =>
    simp only [settleC]
    unfold advByteC at ha
    by_cases hr : Usize.max < c.read + 1
    · rw [ite_t _ _ hr] at ha; cases ha
    rw [ite_f _ _ hr] at ha
    split at ha
    · rename_i hs
      have hk := hh hs
      split at ha
      · rename_i hout
        have hk8 : c.hp.read.val ≠ 8 := by
          intro h8
          simp [hpStep, h8] at hout
        refine ⟨advanceC_fits (c := { c with hp := { hpStep c.hp b with out := none }, read := c.read + 1 })
          { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
            settingRead := hc.settingRead, read := by simp; omega,
            want := hc.want, left := hc.left, pad := hc.pad } ha, fun h' => ?_⟩
        obtain ⟨-, rfl⟩ := advanceC_header ha h'
        simp only [hpStep, hk8, ↓reduceIte]
        simp [u8_val]
        all_goals omega
      · cases ha
      · split at ha
        · cases ha
        · rename_i w hw
          have hw8 := fieldsN_le hw
          exact inv_advance ha
            { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
              settingRead := hc.settingRead, read := by simp; omega,
              want := by simp; omega, left := hc.left, pad := hc.pad } (by simp)
    · rename_i hs
      split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rename_i hfr
            exact inv_advance ha
              { fields := hc.fields, fieldsRead := by simp; omega, setting := hc.setting,
                settingRead := hc.settingRead, read := by simp; omega,
                want := hc.want, left := hc.left,
                pad := by simp; have := u8_lt b; omega } (by simp [hs])
      · split at ha
        · cases ha
        · rename_i hfr
          exact inv_advance ha
            { fields := by simp; omega, fieldsRead := by simp; omega, setting := hc.setting,
              settingRead := hc.settingRead, read := by simp; omega,
              want := hc.want, left := hc.left, pad := hc.pad } (by simp [hs])
    · rename_i hs
      split at ha
      · split at ha
        · split at ha
          · cases ha
          · split at ha
            · cases ha
            · exact inv_advance ha
                { fields := hc.fields, fieldsRead := hc.fieldsRead,
                  setting := by simp, settingRead := by simp,
                  read := by simp; omega, want := hc.want,
                  left := by simp; have := hc.left; omega, pad := hc.pad } (by simp [hs])
        · split at ha
          · cases ha
          · exact inv_advance ha
              { fields := hc.fields, fieldsRead := hc.fieldsRead,
                setting := by simp; omega, settingRead := by simp,
                read := by simp; omega, want := hc.want,
                left := by simp; have := hc.left; omega, pad := hc.pad } (by simp [hs])
      · split at ha
        · cases ha
        · exact inv_advance ha
            { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
              settingRead := hc.settingRead, read := by simp; omega, want := hc.want,
              left := by simp; have := hc.left; omega, pad := hc.pad } (by simp [hs])
    · rename_i hs
      split at ha
      · cases ha
      · split at ha
        · cases ha
        · exact inv_advance ha
            { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
              settingRead := hc.settingRead, read := by simp; omega, want := hc.want,
              left := hc.left, pad := by simp; have := hc.pad; omega } (by simp [hs])
    · rename_i hs
      exact inv_advance ha
        { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
          settingRead := hc.settingRead, read := by simp; omega, want := hc.want,
          left := hc.left, pad := hc.pad } (by simp [hs])

theorem inv_feed (c : Cfg) (hi : Inv c) (l : List U8) : Inv (feedC c l).1 := by
  induction l generalizing c with
  | nil => exact hi
  | cons b l ih =>
    by_cases hf : fullC c = true
    · rw [feedC_full _ _ hf]; exact hi
    · rw [feedC_open _ _ _ (by simpa using hf)]
      exact ih _ (inv_byte c hi b)

/-! ## The translated reader is the reader on numbers -/

/-- The translated `Bytewise::byte` of the frame reader. -/
local notation "byteT" => http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte

theorem byteC_full (c : Cfg) (b : U8) (hf : fullC c = true) : byteC c b = c := by
  simp [byteC, hf]

theorem fold_eq (c : Cfg) (hi : Inv c) (l : List U8) :
    l.foldlM byteT c.toP = ok (feedC c l).1.toP := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldlM_cons, byte_eq c hi.1 hi.2 b, bind_tc_ok]
    rw [ih _ (inv_byte c hi b)]
    by_cases hf : fullC c = true
    · rw [byteC_full c b hf, feedC_full _ _ hf, feedC_full _ _ hf]
    · rw [feedC_open _ _ _ (by simpa using hf)]

/-! ## The octets the reader has taken -/

theorem tailC_read (c : Cfg) : (tailC c).read = c.read := by
  unfold tailC
  split
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl
  · rfl

theorem tailC_mx (c : Cfg) : (tailC c).mx = c.mx := by
  unfold tailC
  split
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl
  · rfl

theorem advanceC_mx {c c' : Cfg} (h : advanceC c = .ok c') : c'.mx = c.mx := by
  unfold advanceC at h
  split at h
  · split at h
    · cases hb : beginBodyC c with
      | error e => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        cases h
        obtain ⟨pl, rfl, -, -⟩ := beginBodyC_spec hb
        rw [tailC_mx]
    · cases h; rfl
  · cases h; exact tailC_mx c

theorem byteC_mx (c : Cfg) (b : U8) : (byteC c b).mx = c.mx := by
  unfold byteC
  split
  · rfl
  cases ha : advByteC c b with
  | error e => rfl
  | ok c' =>
    simp only [settleC]
    unfold advByteC at ha
    split at ha
    · cases ha
    split at ha
    · split at ha
      · rw [advanceC_mx ha]
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rw [advanceC_mx ha]
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · split at ha
      · split at ha
        · split at ha
          · cases ha
          · split at ha
            · cases ha
            · rw [advanceC_mx ha]
        · split at ha
          · cases ha
          · rw [advanceC_mx ha]
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · split at ha
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_mx ha]
    · rw [advanceC_mx ha]

theorem advanceC_read {c c' : Cfg} (h : advanceC c = .ok c') : c'.read = c.read := by
  unfold advanceC at h
  split at h
  · split at h
    · cases hb : beginBodyC c with
      | error e => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        cases h
        obtain ⟨pl, rfl, -, -⟩ := beginBodyC_spec hb
        rw [tailC_read]
    · cases h; rfl
  · cases h; exact tailC_read c

theorem byte_count (c : Cfg) (b : U8) (hf : fullC c = false) :
    (∃ e, byteC c b = refusal c.mx e) ∨ (byteC c b).read = c.read + 1 := by
  unfold byteC
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ha : advByteC c b with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok c' =>
    refine Or.inr ?_
    simp only [settleC]
    unfold advByteC at ha
    split at ha
    · cases ha
    split at ha
    · split at ha
      · rw [advanceC_read ha]
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · rw [advanceC_read ha]
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · split at ha
      · split at ha
        · split at ha
          · cases ha
          · split at ha
            · cases ha
            · rw [advanceC_read ha]
        · split at ha
          · cases ha
          · rw [advanceC_read ha]
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · split at ha
      · cases ha
      · split at ha
        · cases ha
        · rw [advanceC_read ha]
    · rw [advanceC_read ha]

theorem refusal_full (mx : U32) (e : http2.Error) (l : List U8) :
    feedC (refusal mx e) l = (refusal mx e, l) :=
  feedC_full _ _ (fullC_refusal mx e)

theorem feed_count (c : Cfg) (l : List U8) :
    (∃ e, (feedC c l).1 = refusal c.mx e) ∨
      (feedC c l).1.read + (feedC c l).2.length = c.read + l.length := by
  induction l generalizing c with
  | nil => exact Or.inr rfl
  | cons b l ih =>
    by_cases hf : fullC c = true
    · rw [feedC_full _ _ hf]
      exact Or.inr rfl
    · rw [feedC_open _ _ _ (by simpa using hf)]
      rcases byte_count c b (by simpa using hf) with ⟨e, he⟩ | hr
      · rw [he, refusal_full]
        exact Or.inl ⟨e, rfl⟩
      · rcases ih (byteC c b) with h | h
        · rw [byteC_mx] at h
          exact Or.inl h
        · refine Or.inr ?_
          rw [h, hr, List.length_cons]
          omega

theorem fullC_out (c : Cfg) (h : fullC c = false) : c.out = none := by
  unfold fullC at h
  cases ho : c.out
  · rfl
  · rw [ho] at h; simp at h

theorem fullC_state (c : Cfg) (h : fullC c = false) : stEq c.state .Given = false := by
  unfold fullC at h
  cases hs : c.state <;> rw [hs] at h <;> simp_all [stEq]

theorem next_none (c : Cfg) (h : c.out = none) : ({ c with out := none } : Cfg) = c := by
  cases c
  simp_all

/-! ## Frames at the front of the octets -/

theorem split_of (h9 p rest : List U8) (h9l : h9.length = 9) (hpl : p.length = (hdrOf h9).length.val) :
    Http2.splitFrame (octs (h9 ++ p ++ rest)) = some (specHdr h9, octs p, octs rest) := by
  match h9, h9l with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    unfold Http2.splitFrame
    rw [List.append_assoc, parse_hdr]
    simp only [specHdr_length, List.length_map, List.length_append, hpl]
    simp only [Nat.le_add_right, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [← hpl, ← List.map_take, ← List.map_drop, List.take_left, List.drop_left]
    exact ⟨rfl, rfl⟩

/-- Decomposition of an octet list whose prefix splits as a complete HTTP/2 frame. -/
structure SplitFrameInv (w : List U8) (H : Http2.FrameHeader) (P R : Http2.Bytes) where
  h9 : List U8
  p : List U8
  rest : List U8
  eq : w = h9 ++ p ++ rest
  h9Len : h9.length = 9
  pLen : p.length = (hdrOf h9).length.val
  hdrEq : H = specHdr h9
  pEq : P = octs p
  rEq : R = octs rest

theorem split_inv (w : List U8) (H : Http2.FrameHeader) (P R : Http2.Bytes)
    (h : Http2.splitFrame (octs w) = some (H, P, R)) :
    Nonempty (SplitFrameInv w H P R) := by
  match w with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r =>
    have hp := parse_hdr a0 a1 a2 a3 a4 a5 a6 a7 a8 r
    have hw : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r =
        [a0, a1, a2, a3, a4, a5, a6, a7, a8] ++ r := rfl
    rw [hw] at h
    unfold Http2.splitFrame at h
    rw [hp] at h
    simp only at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.length_map, specHdr_length] at hle
      refine ⟨{ h9 := [a0, a1, a2, a3, a4, a5, a6, a7, a8],
                p := r.take (hdrOf [a0, a1, a2, a3, a4, a5, a6, a7, a8]).length.val,
                rest := r.drop (hdrOf [a0, a1, a2, a3, a4, a5, a6, a7, a8]).length.val,
                eq := by simp,
                h9Len := rfl,
                pLen := by simp; omega,
                hdrEq := rfl,
                pEq := by rw [specHdr_length, List.map_take],
                rEq := by rw [specHdr_length, List.map_drop] }⟩
    · cases h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] => simp [Http2.splitFrame, Http2.parseHeader] at h

/-- Completion of an incomplete prefix into a full frame. -/
structure CompleteNoneOut (bs : List U8) where
  zs : List U8
  h9 : List U8
  p : List U8
  zsNe : zs ≠ []
  eq : bs ++ zs = h9 ++ p
  h9Len : h9.length = 9
  pLen : p.length = (hdrOf h9).length.val

theorem complete_of_none (bs : List U8) (h : Http2.splitFrame (octs bs) = none) :
    Nonempty (CompleteNoneOut bs) := by
  by_cases hl : bs.length < 9
  · let h9 := bs ++ List.replicate (9 - bs.length) 0#u8
    let L := (hdrOf h9).length.val
    exact ⟨{ zs := List.replicate (9 - bs.length) 0#u8 ++ List.replicate L 0#u8,
             h9 := h9, p := List.replicate L 0#u8,
             zsNe := by simp; omega, eq := by simp [h9],
             h9Len := by simp [h9]; omega, pLen := by simp [L] }⟩
  · obtain ⟨h9, r, rfl, h9l⟩ : ∃ h9 r, bs = h9 ++ r ∧ h9.length = 9 :=
      ⟨bs.take 9, bs.drop 9, (List.take_append_drop 9 bs).symm, by simp; omega⟩
    have hlt : r.length < (hdrOf h9).length.val := by
      by_contra hc
      have := split_of h9 (r.take (hdrOf h9).length.val) (r.drop (hdrOf h9).length.val) h9l
        (by simp; omega)
      rw [List.append_assoc, List.take_append_drop] at this
      rw [this] at h
      cases h
    exact ⟨{ zs := List.replicate ((hdrOf h9).length.val - r.length) 0#u8,
             h9 := h9, p := r ++ List.replicate ((hdrOf h9).length.val - r.length) 0#u8,
             zsNe := by simp; omega, eq := by simp,
             h9Len := h9l, pLen := by simp; omega }⟩

/-! ## Feeding stops only when the reader is full -/

theorem feed_suffix (c : Cfg) (l : List U8) : ∃ n, (feedC c l).2 = l.drop n := by
  induction l generalizing c with
  | nil => exact ⟨0, rfl⟩
  | cons b l ih =>
    by_cases hf : fullC c = true
    · exact ⟨0, by rw [feedC_full _ _ hf]; rfl⟩
    · rw [feedC_open _ _ _ (by simpa using hf)]
      obtain ⟨n, hn⟩ := ih (byteC c b)
      exact ⟨n + 1, by rw [hn]; rfl⟩

theorem feed_left_full (c : Cfg) (l : List U8) (h : (feedC c l).2 ≠ []) : fullC (feedC c l).1 = true := by
  induction l generalizing c with
  | nil => exact absurd rfl h
  | cons b l ih =>
    by_cases hf : fullC c = true
    · rw [feedC_full _ _ hf]; exact hf
    · rw [feedC_open _ _ _ (by simpa using hf)] at h ⊢
      exact ih _ h

theorem feed_len (c : Cfg) (l : List U8) : (feedC c l).2.length ≤ l.length := by
  obtain ⟨n, hn⟩ := feed_suffix c l
  rw [hn]; simp

theorem feed_prefix (c t : Cfg) (a b : List U8) (h : feedC c (a ++ b) = (t, b)) (_ht : fullC t = true) :
    feedC c a = (t, []) := by
  unfold feedC at h
  rw [CodecInputProofs.feed_cut] at h
  split at h
  · rename_i h0
    have e : feedC c a = ((feedC c a).1, []) := Prod.ext rfl h0
    rw [e]
    congr 1
    by_cases hf : fullC (feedC c a).1 = true
    · have := feedC_full _ b hf
      unfold feedC at this
      rw [this] at h
      exact (Prod.mk.inj h).1
    · cases b with
      | nil =>
        have := feedC_nil (feedC c a).1
        unfold feedC at this
        rw [this] at h
        exact (Prod.mk.inj h).1
      | cons x b' =>
        have := feedC_open (feedC c a).1 x b' (by simpa using hf)
        unfold feedC at this
        rw [this] at h
        have hl := feed_len (byteC (feedC c a).1 x) b'
        unfold feedC at hl
        rw [h] at hl
        simp at hl
  · rename_i h0
    have := congrArg (fun r => r.2.length) h
    simp only [List.length_append] at this
    exact absurd (List.length_eq_zero_iff.mp (by omega)) h0

theorem refusal_out (mx : U32) (e : http2.Error) : (refusal mx e).out = some (.Err e) := rfl

theorem refusal_inj {mx mx' : U32} {e e' : http2.Error} (h : refusal mx e = refusal mx' e') :
    e = e' := by
  have := congrArg Cfg.out h
  simpa [refusal_out] using this

theorem refuse_permitted (mx : U32) (hm : 256 ≤ mx.val) (pre : List U8) (e : http2.Error)
    (h : feedC (c0 mx) pre = (refusal mx e, []))
    (w : List U8) (hw : pre <+: w) (H : Http2.FrameHeader) (P R : Http2.Bytes)
    (hs : Http2.splitFrame (octs w) = some (H, P, R)) : Permitted mx.val e H P := by
  obtain ⟨t, rfl⟩ := hw
  obtain ⟨sp⟩ := split_inv _ H P R hs
  have hwe := sp.eq
  have hop := op_frame mx sp.h9 sp.p sp.rest sp.h9Len sp.pLen
  rw [← hwe, feedC_append _ _ _ _ h, feedC_full _ _ (fullC_refusal mx e)] at hop
  have hrr := read_rfc (mx := mx) sp.h9 sp.p sp.h9Len sp.pLen hm
  cases hr : rustRead mx sp.h9 sp.p with
  | frame f =>
    rw [hr] at hop
    obtain ⟨-, ho, -⟩ := hop
    simp [refusal_out] at ho
  | refused e' k =>
    rw [hr] at hop hrr
    obtain ⟨h1, -⟩ := hop
    have := refusal_inj (Prod.mk.inj h1).1
    subst this
    rw [sp.hdrEq]
    exact (congrArg (Permitted mx.val e (specHdr sp.h9)) sp.pEq).mpr hrr

theorem feedC_append_full (c : Cfg) (a b : List U8) (hf : fullC (feedC c a).1 = true) :
    feedC c (a ++ b) = ((feedC c a).1, (feedC c a).2 ++ b) := by
  unfold feedC
  rw [CodecInputProofs.feed_cut]
  split
  · rename_i h0
    have := feedC_full _ b hf
    unfold feedC at this
    rw [this, h0, List.nil_append]
  · rfl

theorem encodeHeader_length (h : Http2.FrameHeader) : (Http2.encodeHeader h).length = 9 := by
  simp [Http2.encodeHeader]

theorem fields_len (e : http2.PutFrame) (fb : List U8) (hl : e.len.val = fb.length)
    (hf : e.fields.val.take e.len.val = fb) : e.len.val ≤ 8 := by
  have := congrArg List.length hf
  rw [List.length_take] at this
  have h8 : e.fields.val.length = 8 := by simp
  omega

/-! ## A refusal from the nine header octets alone -/

theorem tailC_out (c : Cfg) (hc : c.out = none) (e : http2.Error) : (tailC c).out ≠ some (.Err e) := by
  unfold tailC
  split
  · split
    · split <;> simp [hc]
    · simp [hc]
  · split <;> simp [hc]
  · simp [hc]

theorem beginBodyC_out {c c1 : Cfg} (h : beginBodyC c = .ok c1) : c1.out = c.out := by
  obtain ⟨pl, rfl, -, -⟩ := beginBodyC_spec h
  rfl

theorem advanceC_out {c c' : Cfg} (hc : c.out = none) (h : advanceC c = .ok c') (e : http2.Error) :
    c'.out ≠ some (.Err e) := by
  unfold advanceC at h
  split at h
  · split at h
    · cases hb : beginBodyC c with
      | error e' => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        cases h
        exact tailC_out c1 (by rw [beginBodyC_out hb]; exact hc) e
    · cases h; simp [hc]
  · cases h; exact tailC_out c hc e

theorem beginBody_zero (c : Cfg) (hw : c.want = 0) (hp : c.pad = 0) (hl : c.seen.length.val < 2 ^ 24)
    (h5 : c.seen.kind.val ≠ 5) (h8 : c.seen.kind.val ≠ 8) : ∃ B, beginBodyC c = .ok B := by
  have hmb := max_big
  unfold beginBodyC payloadOf
  simp only [hw, hp]
  rw [ite_f _ _ (by omega), ite_f _ _ (by omega), ite_f _ _ (by omega), ite_f _ _ (by omega)]
  simp only [h5, h8, ↓reduceIte]
  split_ifs <;> exact ⟨_, rfl⟩

theorem fixedN_five (fl : Nat) : 4 ≤ fixedN 5 fl := by simp [fixedN]
theorem fixedN_eight (fl : Nat) : fixedN 8 fl = 4 := by simp [fixedN]

theorem early_core (mx : U32) (h9 : List U8) (h9l : h9.length = 9) (e : http2.Error)
    (ho : (feedC (c0 mx) h9).1.out = some (.Err e)) :
    fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Err e := by
  have hlen := hdrOf_len24 h9 h9l
  match h9, h9l with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    have hsplit : [a0, a1, a2, a3, a4, a5, a6, a7, a8] =
        [a0, a1, a2, a3, a4, a5, a6, a7] ++ a8 :: [] := rfl
    rw [hsplit, feed_hdr9 mx _ rfl, feedC_nil, hdr_last mx _ rfl a8] at ho
    have h8 : [a0, a1, a2, a3, a4, a5, a6, a7] ++ [a8] = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := rfl
    simp only [h8] at ho
    generalize [a0, a1, a2, a3, a4, a5, a6, a7, a8] = h9 at *
    cases hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
        (hdrOf h9).stream.val with
    | Err e' =>
      rw [hf] at ho
      simp only [refusal_out, Option.some.injEq, core.result.Result.Err.injEq] at ho
      rw [ho]
    | Ok w =>
      rw [hf] at ho
      simp only at ho
      exfalso
      have hw := (fieldsN_ok hf).fixedEq
      cases ha : advanceC { c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w } with
      | ok c' =>
        rw [ha] at ho
        exact advanceC_out rfl ha e ho
      | error e'' =>
        by_cases hw0 : w = 0
        · subst hw0
          rw [advanceC_body _ rfl rfl] at ha
          have hk5 : (hdrOf h9).kind.val ≠ 5 := by
            intro h; have := fixedN_five (hdrOf h9).flags.val; rw [← h] at this; omega
          have hk8 : (hdrOf h9).kind.val ≠ 8 := by
            intro h; have := fixedN_eight (hdrOf h9).flags.val; rw [← h] at this; omega
          obtain ⟨B, hB⟩ := beginBody_zero { c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := 0 }
            rfl rfl (by simp; omega) hk5 hk8
          rw [hB] at ha
          cases ha
        · rw [advanceC_wait _ rfl (by simp [c0]; omega)] at ha
          cases ha

theorem stream_hdr (h : Http2.FrameHeader) (hs : streamOkN h.type h.streamId = false) :
    ∃ v ∈ Http2.streamIdViolations h, codeOf .Stream = some v.code := by
  have hk : h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 4 ∨ h.type = 5 ∨
      h.type = 6 ∨ h.type = 7 ∨ h.type = 8 ∨ h.type = 9 ∨ 10 ≤ h.type := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  all_goals first
    | (have h0 : h.streamId = 0 := by
         simp [streamOkN, hk] at hs; omega
       refine ⟨.conn .streamIdZero .protocolError, ?_, rfl⟩
       simp [Http2.streamIdViolations, hk, h0, Http2.FrameType.ofNat])
    | (have h0 : h.streamId ≠ 0 := by
         simp [streamOkN, hk] at hs; omega
       refine ⟨.conn .streamIdNonZero .protocolError, ?_, rfl⟩
       simp [Http2.streamIdViolations, hk, h0, Http2.FrameType.ofNat])
    | (exfalso
       simp [streamOkN, hk] at hs
       done)
    | (exfalso
       have h1 : ¬ (h.type = 0 ∨ h.type = 1 ∨ h.type = 2 ∨ h.type = 3 ∨ h.type = 5 ∨ h.type = 9) := by
         omega
       have h2 : ¬ (h.type = 4 ∨ h.type = 6 ∨ h.type = 7) := by omega
       simp only [streamOkN, h1, h2, ↓reduceIte] at hs
       simp at hs)

theorem length_hdr (m : Nat) (h : Http2.FrameHeader)
    (hlen : lengthOkN h.type h.flags h.length = false ∨
      h.length < (if paddedN h.type h.flags then 1 else fixedN h.type h.flags)) :
    ∃ v ∈ Http2.headerViolations m h, codeOf .Length = some v.code := by
  cases h with | mk l t f r s =>
  simp only at hlen ⊢
  by_cases hm : m < l
  · exact ⟨Http2.sizeViolation .exceedsMaxFrameSize (Http2.FrameType.ofNat t) s,
      by simp [Http2.headerViolations, hm], rfl⟩
  have hk : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine ⟨Http2.sizeViolation .padLengthMissing .data s, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations, hdr_padded, hp,
        h0]
    · exfalso; simp [lengthOkN, paddedN, fixedN, hp] at hlen
  · subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine ⟨Http2.sizeViolation .padLengthMissing .headers s, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations, hdr_padded, hp,
        h0]
    · have h5 : l < (if bitN f 5 = true then 5 else 0) := by
        simpa [lengthOkN, paddedN, fixedN, hp] using hlen
      refine ⟨Http2.sizeViolation .tooSmall .headers s, ?_, rfl⟩
      simp only [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations,
        hdr_padded, hdr_prio, hp, Bool.false_eq_true, ↓reduceIte]
      simp [h5]
  · subst hk
    have h5 : l ≠ 5 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨Http2.sizeViolation .priorityLength .priority s, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h5]
  · subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨.conn .rstStreamLength .frameSizeError, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h4]
  · subst hk
    by_cases ha : bitN f 0 = true
    · have h0 : l ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine ⟨.conn .settingsAckLength .frameSizeError, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, hdr_ack, ha, h0]
    · have h6 : l % 6 ≠ 0 := by simp [lengthOkN, fixedN, paddedN, ha] at hlen; omega
      refine ⟨.conn .settingsLength .frameSizeError, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, hdr_ack, ha, h6]
  · subst hk
    by_cases hp : bitN f 3 = true
    · have h0 : l = 0 := by simp [lengthOkN, paddedN, hp] at hlen; omega
      refine ⟨Http2.sizeViolation .padLengthMissing .pushPromise s, ?_, rfl⟩
      simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations, hdr_padded, hp,
        h0]
    · have h4 : l < 4 := by simpa [lengthOkN, paddedN, fixedN, hp] using hlen
      refine ⟨Http2.sizeViolation .tooSmall .pushPromise s, ?_, rfl⟩
      simp only [Http2.headerViolations, hm, Http2.FrameType.ofNat, Http2.padHeaderViolations,
        hdr_padded, hp, Bool.false_eq_true, ↓reduceIte]
      simp [h4]
  · subst hk
    have h8 : l ≠ 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨.conn .pingLength .frameSizeError, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h8]
  · subst hk
    have h8 : l < 8 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨Http2.sizeViolation .tooSmall .goaway s, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h8]
  · subst hk
    have h4 : l ≠ 4 := by simp [lengthOkN, fixedN, paddedN] at hlen; omega
    refine ⟨.conn .windowUpdateLength .frameSizeError, ?_, rfl⟩
    simp [Http2.headerViolations, hm, Http2.FrameType.ofNat, h4]
  · subst hk
    exfalso; simp [lengthOkN, fixedN, paddedN] at hlen
  · exfalso
    have : ¬ t = 2 := by omega
    have : ¬ (t = 3 ∨ t = 8) := by omega
    have : ¬ t = 4 := by omega
    have : ¬ t = 6 := by omega
    have : ¬ t = 7 := by omega
    have : ¬ (t = 0 ∨ t = 1 ∨ t = 5) := by omega
    have : ¬ t = 0 := by omega
    have : ¬ t = 1 := by omega
    have : ¬ (t = 3 ∨ t = 8) := by omega
    have : ¬ t = 5 := by omega
    have : ¬ (t = 6 ∨ t = 7) := by omega
    simp [lengthOkN, fixedN, paddedN, *] at hlen

theorem fields_hdr (mx : U32) (h9 : List U8) (h9l : h9.length = 9) (e : http2.Error)
    (hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val = .Err e) :
    (∃ v ∈ Http2.headerViolations mx.val (specHdr h9), codeOf e = some v.code) ∨
      ∃ v ∈ Http2.streamIdViolations (specHdr h9), codeOf e = some v.code := by
  have hs := hdr_stream_lt h9 h9l
  have hl := hdr_length_lt h9 h9l
  unfold fieldsN at hf
  by_cases h1 : 2147483647 < (hdrOf h9).stream.val
  · omega
  rw [ite_f _ _ h1] at hf
  by_cases h2 : streamOkN (hdrOf h9).kind.val (hdrOf h9).stream.val = true
  · rw [ite_f _ _ (by simpa using h2)] at hf
    by_cases h3 : lengthOkN (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val = true
    · rw [ite_f _ _ (by simpa using h3)] at hf
      by_cases h4 : mx.val < (hdrOf h9).length.val
      · rw [ite_t _ _ h4] at hf
        cases hf
        exact Or.inl ⟨Http2.sizeViolation .exceedsMaxFrameSize
          (Http2.FrameType.ofNat (specHdr h9).type) (specHdr h9).streamId,
          by simp [Http2.headerViolations, specHdr, h4], rfl⟩
      rw [ite_f _ _ h4] at hf
      by_cases h5 : (hdrOf h9).length.val <
          (if paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val then 1 else fixedN (hdrOf h9).kind.val (hdrOf h9).flags.val)
      · rw [ite_t _ _ h5] at hf
        cases hf
        exact Or.inl (length_hdr mx.val (specHdr h9) (Or.inr h5))
      · rw [ite_f _ _ h5] at hf
        cases hf
    · rw [ite_t _ _ (by simpa using h3)] at hf
      cases hf
      exact Or.inl (length_hdr mx.val (specHdr h9)
        (Or.inl (by simpa using h3 : lengthOkN (hdrOf h9).kind.val (hdrOf h9).flags.val (hdrOf h9).length.val = false)))
  · rw [ite_t _ _ (by simpa using h2)] at hf
    cases hf
    exact Or.inr (stream_hdr (specHdr h9)
      (by simpa using h2 : streamOkN (hdrOf h9).kind.val (hdrOf h9).stream.val = false))

theorem hdr_codes (m : Nat) (h : Http2.FrameHeader) (v w : Http2.Violation)
    (hv : v ∈ Http2.headerViolations m h) (hw : w ∈ Http2.headerViolations m h)
    (hvs : v.scope ≠ .connection) (hwm : w.mandatory = true) (hws : w.scope = .connection) :
    w.code = v.code := by
  cases h with | mk l t f r s =>
  unfold Http2.headerViolations at hv hw
  simp only at hv hw
  generalize Http2.FrameType.ofNat t = k at hv hw
  cases k <;>
    simp only [Http2.padHeaderViolations, Http2.sizeViolation, Http2.sizeScope, Http2.Violation.conn,
      List.mem_append] at hv hw
  all_goals (split_ifs at hv hw <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false, false_or] at hv hw <;> aesop)

theorem hdr_early (m : Nat) (h : Http2.FrameHeader) (e : http2.Error)
    (hb : ∃ v ∈ Http2.headerViolations m h, codeOf e = some v.code) :
    ∃ v ∈ Http2.headerViolations m h, codeOf e = some v.code ∧
      ScopeOk (Http2.headerViolations m h) v := by
  obtain ⟨v, hv, hc⟩ := hb
  by_cases hs : v.scope = .connection
  · exact ⟨v, hv, hc, fun h' => absurd hs h'⟩
  by_cases hall : ∀ w ∈ Http2.headerViolations m h, w.mandatory = true → w.scope ≠ .connection
  · exact ⟨v, hv, hc, fun _ => hall⟩
  · simp only [not_forall, Classical.not_imp, not_not] at hall
    obtain ⟨w, hw, hwm, hws⟩ := hall
    refine ⟨w, hw, ?_, fun h' => absurd hws h'⟩
    rw [hc, hdr_codes m h v w hv hw hs hwm hws]

end ProtoHttp2
