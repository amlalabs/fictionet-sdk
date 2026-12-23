import Http1BridgeFieldMember
import Http1BridgeFieldListRef

/-! # Bridge: `field.rs`, `#element` lists

`field::list` reads a list (RFC 9110 5.6.1) over a combined field value with a
member that reads one element. `list_loop_spec` proves its loop equal to
`listGo`, the same rounds on spec octets, for any member that reads its
element as a scanner does (`MemberReads`). `Http1BridgeFieldListRef` proves
`listGo` equal to `recipientList` and `senderList`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-- One round of `field::list`'s loop, after `OWS`. -/
theorem list_loop_eq {M : Type} (inst : http1.field.Member M) (sec : Slice U8)
    (rows : Slice http1.lines.Row) (m : M) (sender : Bool) (c c1 : http1.field.Cursor)
    (space valid first open_ bound : Bool)
    (hc1 : http1.field.Cursor.ows c sec = ok (space, c1)) :
    http1.field.list_loop inst sec rows m sender c valid first open_ bound true = (do
      let byte ← http1.field.Cursor.peek c1 sec
      if byte = http1.field.END then
        http1.field.list_loop inst sec rows m sender c1
          ((¬ (space && bound)) && (((¬ sender) || (¬ open_)) || first)) first open_ bound false
      else if byte = UScalar.cast .U16 44#u8 then do
        let cursor2 ← http1.field.Cursor.bump c1 rows
        http1.field.list_loop inst sec rows m sender cursor2 (¬ (sender && open_)) first true false
          (¬ (sender && open_))
      else if (open_ && (¬ (space && bound))) = true then do
        let (valid1, members1, cursor2) ← inst.member m sec rows c1
        http1.field.list_loop inst sec rows members1 sender cursor2 valid1 false false true valid1
      else
        http1.field.list_loop inst sec rows m sender c1 false false false true false) := by
  rw [http1.field.list_loop]
  simp only [↓reduceIte, hc1, bind_ok, lift]
  rfl

theorem list_loop_stop {M : Type} (inst : http1.field.Member M) (sec : Slice U8)
    (rows : Slice http1.lines.Row) (m : M) (sender : Bool) (c : http1.field.Cursor)
    (valid first open_ bound : Bool) :
    http1.field.list_loop inst sec rows m sender c valid first open_ bound false = ok (valid, m) := by
  rw [http1.field.list_loop]
  simp

theorem dnot (b : Bool) : decide (¬ b = true) = !b := by cases b <;> rfl

theorem dropWhile_head' {p : Http1Spec.Byte → Bool} {s : Bytes} {x : Http1Spec.Byte} {r : Bytes}
    (h : s.dropWhile p = x :: r) : p x = false := by
  induction s with
  | nil => cases h
  | cons y t ih =>
    rw [List.dropWhile_cons] at h
    cases hy : p y
    · rw [hy] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rw [← h.1]
      exact hy
    · rw [hy] at h
      exact ih (by simpa using h)

theorem dropWhile_length_le (p : Http1Spec.Byte → Bool) (s : Bytes) :
    (s.dropWhile p).length ≤ s.length :=
  (List.dropWhile_suffix p).length_le

/-- `field::list`'s loop is `listGo`: when the list is read, its elements are
those `listGo` gives, folded into the member's state in order. -/
theorem list_loop_spec_on {M α : Type} (inv : M → Prop) (inst : http1.field.Member M)
    (sec : Slice U8)
    (rows : Slice http1.lines.Row) (scan : Bytes → Option (α × Bytes)) (absorb : M → α → M)
    (hm : MemberReadsOn inv inst sec rows scan absorb) (sender : Bool) :
    ∀ (fuel : Nat) (c : http1.field.Cursor) (s : Bytes) (m : M) (first open_ bound valid : Bool),
      inv m → s.length < fuel → Reads sec rows c s →
      ∃ v m', http1.field.list_loop inst sec rows m sender c valid first open_ bound true =
          ok (v, m') ∧
        v = (listGo scan sender fuel first open_ bound s).isSome ∧
        ∀ es, listGo scan sender fuel first open_ bound s = some es → m' = es.foldl absorb m := by
  intro fuel
  induction fuel with
  | zero => intro c s m first open_ bound valid _ hl; omega
  | succ f ih =>
    intro c s m first open_ bound valid hi hl h
    obtain ⟨c1, hc1, _, _, h1⟩ := ows_spec h
    rw [list_loop_eq inst sec rows m sender c c1 (startsWs s) valid first open_ bound hc1,
      peek_spec h1, bind_ok]
    simp only [dnot]
    have hd := dropWhile_length_le isWsp s
    unfold listGo
    cases hs : s.dropWhile isWsp with
    | nil =>
      simp only [List.head?_nil, code, end_eq, ↓reduceIte]
      rw [list_loop_stop]
      refine ⟨_, m, rfl, ?_, ?_⟩
      · cases (!(startsWs s && bound) && (!sender || !open_ || first)) <;> rfl
      · intro es hes
        split at hes
        · simp only [Option.some.injEq] at hes
          rw [← hes]
          rfl
        · cases hes
    | cons x r =>
      rw [hs] at h1
      have hxw : isWsp x = false := dropWhile_head' hs
      have hxl : (x :: r).length ≤ s.length := hs ▸ hd
      simp only [List.head?_cons]
      have hne : ¬ code (some x) = http1.field.END := by
        rw [end_eq, code_eq_end]
        simp
      simp only [hne, ↓reduceIte]
      by_cases hc : x = bComma
      · subst hc
        have hcode : code (some bComma) = UScalar.cast .U16 44#u8 :=
          (code_eq_lit _ _).mpr (by rw [sb_comma])
        simp only [hcode, ↓reduceIte, beq_self_eq_true]
        obtain ⟨c2, hc2, h2⟩ := bump_spec h1
        rw [hc2, bind_ok]
        simp only [List.tail_cons] at h2
        cases hso : (sender && open_)
        · exact ih c2 r m first true false true hi (by simp at hxl; omega) h2
        · simp only [Bool.not_true, ↓reduceIte]
          rw [list_loop_stop]
          exact ⟨false, m, rfl, rfl, fun es hes => by cases hes⟩
      · have hcode : ¬ code (some x) = UScalar.cast .U16 44#u8 := fun e => hc (by
          have := (code_eq_lit _ _).mp e
          rw [sb_comma] at this
          simpa using this)
        have hc' : (x == bComma) = false := by simpa using hc
        simp only [hcode, ↓reduceIte, hc', Bool.false_eq_true]
        cases hob : (open_ && !(startsWs s && bound))
        · rw [list_loop_stop]
          exact ⟨false, m, rfl, rfl, fun es hes => by cases hes⟩
        · obtain ⟨b, m1, c2, hmem, hb, hab⟩ := hm.read m c1 x r hi h1 hc hxw
          rw [hmem, bind_ok]
          cases hsc : scan (x :: r) with
          | none =>
            have hb' : b = false := by rw [hb, hsc]; rfl
            subst hb'
            refine ⟨false, m1, ?_, rfl, fun es hes => by cases hes⟩
            exact list_loop_stop inst sec rows m1 sender c2 false false false true
          | some p =>
            obtain ⟨a, rest⟩ := p
            dsimp only
            have hb' : b = true := by rw [hb, hsc]; rfl
            subst hb'
            obtain ⟨hm1, h2⟩ := hab a rest hsc
            have hrl : rest.length < (x :: r).length := hm.shrink _ _ _ hsc
            obtain ⟨v, m', hl', hv, hes⟩ := ih c2 rest m1 false false true true
              (hm1 ▸ hm.absorb_inv m a hi) (by omega) h2
            refine ⟨v, m', hl', ?_, ?_⟩
            · rw [hv]
              cases listGo scan sender f false false true rest <;> rfl
            · intro es hes'
              cases hg : listGo scan sender f false false true rest with
              | none => rw [hg] at hes'; cases hes'
              | some es' =>
                rw [hg] at hes'
                simp only [Option.map_some, ite_true, Option.some.injEq] at hes'
                rw [← hes', List.foldl_cons, ← hm1]
                exact hes es' hg

theorem list_loop_spec {M α : Type} (inst : http1.field.Member M) (sec : Slice U8)
    (rows : Slice http1.lines.Row) (scan : Bytes → Option (α × Bytes)) (absorb : M → α → M)
    (hm : MemberReads inst sec rows scan absorb) (sender : Bool) :
    ∀ (fuel : Nat) (c : http1.field.Cursor) (s : Bytes) (m : M) (first open_ bound valid : Bool),
      s.length < fuel → Reads sec rows c s →
      ∃ v m', http1.field.list_loop inst sec rows m sender c valid first open_ bound true =
          ok (v, m') ∧
        v = (listGo scan sender fuel first open_ bound s).isSome ∧
        ∀ es, listGo scan sender fuel first open_ bound s = some es → m' = es.foldl absorb m :=
  fun fuel c s m first open_ bound valid hl h =>
    list_loop_spec_on _ inst sec rows scan absorb hm.on sender fuel c s m first open_ bound valid
      trivial hl h

/-- The list a recipient reads (`recipientList`, RFC 9110 5.6.1.2), or the
list a sender writes (`senderList`, RFC 9110 5.6.1.1). -/
def listOf {α : Type} (sender : Bool) (scan : Bytes → Option (α × Bytes)) (v : Bytes) :
    Option (List α) :=
  if sender then senderList scan v else recipientList scan v

/-- `field::list` over the combined value `v`: whether `v` is a list
(`recipientList`, or `senderList` for a sender), and the member's state with
the elements folded in, in order. -/
theorem list_spec_on {M α : Type} (inv : M → Prop) (inst : http1.field.Member M)
    (sec : Slice U8) (rows : Slice http1.lines.Row) (scan : Bytes → Option (α × Bytes))
    (absorb : M → α → M) (hm : MemberReadsOn inv inst sec rows scan absorb)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (hnil : scan [] = none) (first : Usize) (v : Bytes) (hj : Joined sec rows first.val v)
    (m : M) (hi : inv m) (sender : Bool) :
    ∃ m', http1.field.list inst sec rows first m sender = ok ((listOf sender scan v).isSome, m') ∧
      ∀ es, listOf sender scan v = some es → m' = es.foldl absorb m := by
  unfold http1.field.list
  obtain ⟨c, hc, hr⟩ := new_spec sec rows first v hj
  rw [hc, bind_ok]
  obtain ⟨b, m', hl, hb, hes⟩ := list_loop_spec_on inv inst sec rows scan absorb hm sender
    (v.length + 1) c v m true true true true hi (by omega) hr
  have hg : listGo scan sender (v.length + 1) true true true v = listOf sender scan v := by
    cases sender
    · exact listGo_recipient scan hm.shrink hhead v
    · exact listGo_sender scan hm.shrink hhead hnil v
  rw [hg] at hb hes
  exact ⟨m', hb ▸ hl, hes⟩

theorem list_spec {M α : Type} (inst : http1.field.Member M)
    (sec : Slice U8) (rows : Slice http1.lines.Row) (scan : Bytes → Option (α × Bytes))
    (absorb : M → α → M) (hm : MemberReads inst sec rows scan absorb)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (hnil : scan [] = none) (first : Usize) (v : Bytes) (hj : Joined sec rows first.val v)
    (m : M) (sender : Bool) :
    ∃ m', http1.field.list inst sec rows first m sender = ok ((listOf sender scan v).isSome, m') ∧
      ∀ es, listOf sender scan v = some es → m' = es.foldl absorb m :=
  list_spec_on _ inst sec rows scan absorb hm.on hhead hnil first v hj m trivial sender

#print axioms list_loop_spec_on
#print axioms list_loop_spec
#print axioms list_spec_on
#print axioms list_spec

theorem list_zero {M : Type} (inst : http1.field.Member M) (sec : Slice U8)
    (rows : Slice http1.lines.Row) (m : M) (sender : Bool) :
    http1.field.list inst sec rows 0#usize m sender = ok (true, m) := by
  have hr : Reads sec rows ⟨0#usize, 0#usize, 0#usize⟩ [] :=
    ⟨le_refl _, by simp, [], Tail.last, by
      simp [seg, Http1Bridge.range, Http1ChunkLine.specBytes]⟩
  unfold http1.field.list
  rw [new_zero, bind_ok]
  obtain ⟨c', hows, -, -, hr'⟩ := ows_spec hr
  rw [list_loop_eq _ _ _ _ _ _ _ _ _ _ _ _ hows]
  have hp := peek_spec hr'
  simp only [List.dropWhile_nil, List.head?_nil] at hp
  simp [hp, code, end_eq, list_loop_stop, startsWs]

end Http1Bridge.Field
