import Http1BridgeFieldLine
import Http1BridgeField
import Http1BridgeLines

/-! # Bridge: `field.rs`, the cursor over a combined field value

`field::Cursor` reads the combined value of the lines of one field name
(RFC 9110 5.3, `combinedValue`): the value of each line, with a comma between
two lines. The lines are rows of the head; each row records where its value
starts and ends in the section, and the row of the next line of the same name.

* `Tail sec rows n t`: the octets `t` follow when the next line is row `n - 1`
  (none when `n` is zero): a comma, that line's value, and what follows it.
* `Joined sec rows first v`: `v` is the combined value whose first line is row
  `first - 1`.
* `Reads sec rows c s`: the cursor `c` stands before the octets `s`, the rest of
  the combined value.

Each theorem says what a cursor method gives in terms of `s`, with the
reference's own operations (`startsWs`, `dropWhile isWsp`, `takeWhile isTchar`,
`scanQuoted`, `scanTokenOrQuoted`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-! ## The model -/

/-- The octets that follow when the next line is row `n - 1`: none when `n` is
zero, else a comma, that line's value, and what follows it. -/
inductive Tail (sec : List U8) (rows : List http1.lines.Row) : Nat → Bytes → Prop
  | last : Tail sec rows 0 []
  | line {j : Nat} {r : http1.lines.Row} {t : Bytes} (hr : rows[j]? = some r)
      (h1 : r.value_start.val ≤ r.value_end.val) (h2 : r.value_end.val ≤ sec.length)
      (ht : Tail sec rows r.next.val t) :
      Tail sec rows (j + 1) (bComma :: seg sec r.value_start.val r.value_end.val ++ t)

/-- `v` is the combined value whose first line is row `first - 1`
(`combinedValue`, RFC 9110 5.3). -/
def Joined (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Nat) (v : Bytes) : Prop :=
  Tail sec.val rows.val first (bComma :: v)

/-- The cursor stands before `s`: the rest of its line's value, then the lines
after it. -/
structure Reads (sec : Slice U8) (rows : Slice http1.lines.Row) (c : http1.field.Cursor)
    (s : Bytes) : Prop where
  le : c.at.val ≤ c.end.val
  fits : c.end.val ≤ sec.val.length
  tail : ∃ t, Tail sec.val rows.val c.next.val t ∧ s = seg sec.val c.at.val c.end.val ++ t

/-- What `Cursor::peek` gives: the next octet, or 256 at the end. -/
def code : Option Http1Spec.Byte → U16
  | some x => UScalar.cast .U16 (Http1Spec.Shared.octet x)
  | none => 256#u16

theorem Tail.zero {sec : List U8} {rows : List http1.lines.Row} {t : Bytes}
    (h : Tail sec rows 0 t) : t = [] := by
  cases h
  rfl

theorem Tail.comma {sec : List U8} {rows : List http1.lines.Row} {n : Nat} {t : Bytes}
    (h : Tail sec rows n t) : ∀ x r, t = x :: r → x = bComma := by
  cases h with
  | last => intro x r e; cases e
  | line => intro x r e; exact (List.cons.inj e).1.symm

theorem Tail.succ {sec : List U8} {rows : List http1.lines.Row} {j : Nat} {t : Bytes}
    (h : Tail sec rows (j + 1) t) : ∃ v, t = bComma :: v := by
  cases h with
  | line => exact ⟨_, rfl⟩

theorem takeWhile_append_stop (p : Http1Spec.Byte → Bool) (hp : p bComma = false) (a t : Bytes)
    (ht : ∀ x r, t = x :: r → x = bComma) : (a ++ t).takeWhile p = a.takeWhile p := by
  induction a with
  | nil =>
    cases t with
    | nil => rfl
    | cons x r =>
      rw [ht x r rfl]
      simp [hp]
  | cons x a ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    cases p x
    · rfl
    · simp [ih]

theorem dropWhile_append_stop (p : Http1Spec.Byte → Bool) (hp : p bComma = false) (a t : Bytes)
    (ht : ∀ x r, t = x :: r → x = bComma) : (a ++ t).dropWhile p = a.dropWhile p ++ t := by
  induction a with
  | nil =>
    cases t with
    | nil => rfl
    | cons x r =>
      rw [ht x r rfl]
      simp [hp]
  | cons x a ih =>
    simp only [List.cons_append, List.dropWhile_cons]
    cases p x
    · rfl
    · simp [ih]

theorem wsp_comma : isWsp bComma = false := by decide
theorem tchar_comma : isTchar bComma = false := by decide

theorem bne_zero (x : Usize) : (x != 0#usize) = decide (x.val ≠ 0) := by
  by_cases h : x.val = 0
  · have : x = 0#usize := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst this
    rfl
  · have : x ≠ 0#usize := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem code_eq_lit (o : Option Http1Spec.Byte) (k : U8) :
    code o = UScalar.cast .U16 k ↔ o = some (specByte k) := by
  cases o with
  | none =>
    simp only [code, reduceCtorEq, iff_false]
    exact fun e => cast16_ne_256 k e.symm
  | some x =>
    simp only [code, Option.some.injEq]
    rw [cast16_eq_iff]
    constructor
    · intro e
      rw [← e, specByte_octet]
    · intro e
      rw [e, octet_specByte]

theorem code_eq_end (o : Option Http1Spec.Byte) : code o = 256#u16 ↔ o = none := by
  cases o with
  | none => simp [code]
  | some x =>
    simp only [code, reduceCtorEq, iff_false]
    exact cast16_ne_256 _

theorem cast8_code (x : Http1Spec.Byte) :
    (UScalar.cast .U8 (code (some x)) : U8) = Http1Spec.Shared.octet x := cast8_cast16 _

theorem end_eq : http1.field.END = 256#u16 := by unfold http1.field.END; rfl

/-- Reading the slot of a row. -/
theorem row_spec (rows : Slice http1.lines.Row) (i : Usize) (r : http1.lines.Row)
    (h : rows.val[i.val]? = some r) : http1.lines.row rows i = ok r := by
  rw [Http1BridgeLines.row_spec, h]
  rfl

/-! ## Moving between lines -/

theorem line_zero (rows : Slice http1.lines.Row) (c : http1.field.Cursor)
    (h : c.next = 0#usize) : http1.field.Cursor.line c rows = ok c := by
  unfold http1.field.Cursor.line
  simp [h]

theorem new_zero (rows : Slice http1.lines.Row) :
    http1.field.Cursor.new rows 0#usize = ok ⟨0#usize, 0#usize, 0#usize⟩ := by
  unfold http1.field.Cursor.new
  exact line_zero rows _ rfl

/-- `Cursor::line`: the cursor moves to the start of the next line's value. -/
theorem line_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (c : http1.field.Cursor)
    (v : Bytes) (ht : Tail sec.val rows.val c.next.val (bComma :: v)) :
    ∃ c', http1.field.Cursor.line c rows = ok c' ∧ Reads sec rows c' v := by
  generalize hn : c.next.val = n at ht
  cases ht with
  | line hr h1 h2 ht' =>
    rename_i j r t
    unfold http1.field.Cursor.line
    have hne : ¬ c.next = 0#usize := fun e => by rw [e] at hn; simp at hn
    rw [if_f hne]
    simp only [lift, bind_ok]
    have hj : (core.num.Usize.wrapping_sub c.next 1#usize).val = j := by
      rw [wsub_val _ _ (by simp; omega), hn]
      simp
    rw [row_spec rows _ r (by rw [hj]; exact hr), bind_ok]
    refine ⟨_, rfl, ?_, ?_, ⟨t, ?_, ?_⟩⟩
    · simp only [cast_usize_u32]
      exact h1
    · simp only [cast_usize_u32]
      exact h2
    · simp only [cast_usize_u32]
      exact ht'
    · simp only [cast_usize_u32]
      rfl

/-- `Cursor::new`: the cursor stands before the combined value. -/
theorem new_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize) (v : Bytes)
    (h : Joined sec rows first.val v) :
    ∃ c, http1.field.Cursor.new rows first = ok c ∧ Reads sec rows c v := by
  unfold http1.field.Cursor.new
  exact line_spec sec rows ⟨0#usize, 0#usize, first⟩ v h

/-! ## One octet -/

/-- `Cursor::peek`: the next octet, or 256 at the end. -/
theorem peek_spec {sec : Slice U8} {rows : Slice http1.lines.Row} {c : http1.field.Cursor}
    {s : Bytes} (h : Reads sec rows c s) :
    http1.field.Cursor.peek c sec = ok (code s.head?) := by
  obtain ⟨hle, hfit, t, ht, hs⟩ := h
  unfold http1.field.Cursor.peek
  by_cases hlt : c.at.val < c.end.val
  · rw [if_t (show c.at < c.end from hlt), at_lt sec c.at (by omega), hs,
      seg_cons sec.val hlt hfit]
    simp only [List.cons_append, List.head?_cons, code, octet_specByte]
  · rw [if_f (show ¬ c.at < c.end from hlt)]
    have he : c.at.val = c.end.val := by omega
    rw [hs, he, seg_self, List.nil_append]
    by_cases hn : c.next.val = 0
    · rw [hn] at ht
      rw [ht.zero, bne_zero, hn]
      simp [code, end_eq]
    · obtain ⟨j, hj⟩ : ∃ j, c.next.val = j + 1 := ⟨c.next.val - 1, by omega⟩
      rw [hj] at ht
      obtain ⟨v, rfl⟩ := ht.succ
      rw [bne_zero]
      simp only [ne_eq, hn, not_false_eq_true, decide_true, ↓reduceIte, List.head?_cons, code]
      rfl

/-- A cursor inside its line moves one octet on. -/
theorem Reads.step {sec : Slice U8} {rows : Slice http1.lines.Row} {c : http1.field.Cursor}
    {s : Bytes} (h : Reads sec rows c s) (hlt : c.at.val < c.end.val) :
    Reads sec rows { c with «at» := core.num.Usize.wrapping_add c.at 1#usize } s.tail := by
  obtain ⟨hle, hfit, t, ht, hs⟩ := h
  have hmax : sec.val.length ≤ Usize.max := by scalar_tac
  have h1 : (core.num.Usize.wrapping_add c.at 1#usize).val = c.at.val + 1 :=
    wadd_val _ _ (by simp; omega)
  refine ⟨by simp only [h1]; omega, hfit, t, ht, ?_⟩
  rw [hs, seg_cons sec.val hlt hfit]
  simp only [h1, List.cons_append, List.tail_cons]

/-- `Cursor::bump`: the cursor moves past the next octet (it stays at the end). -/
theorem bump_spec {sec : Slice U8} {rows : Slice http1.lines.Row} {c : http1.field.Cursor}
    {s : Bytes} (h : Reads sec rows c s) :
    ∃ c', http1.field.Cursor.bump c rows = ok c' ∧ Reads sec rows c' s.tail := by
  unfold http1.field.Cursor.bump
  by_cases hlt : c.at.val < c.end.val
  · rw [if_t (show c.at < c.end from hlt)]
    simp only [lift, bind_ok]
    exact ⟨_, rfl, h.step hlt⟩
  · rw [if_f (show ¬ c.at < c.end from hlt)]
    obtain ⟨hle, hfit, t, ht, hs⟩ := h
    have he : c.at.val = c.end.val := by omega
    rw [hs, he, seg_self, List.nil_append]
    by_cases hn : c.next.val = 0
    · rw [bne_zero]
      simp only [ne_eq, hn, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hn] at ht
      rw [ht.zero]
      refine ⟨c, rfl, hle, hfit, [], ?_, ?_⟩
      · rw [hn]
        exact Tail.last
      · rw [he, seg_self]
        rfl
    · rw [bne_zero]
      simp only [ne_eq, hn, not_false_eq_true, decide_true, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, c.next.val = j + 1 := ⟨c.next.val - 1, by omega⟩
      have ht' := ht
      rw [hj] at ht'
      obtain ⟨v, rfl⟩ := ht'.succ
      exact line_spec sec rows c v ht

/-! ## Runs -/

/-- `Cursor::ows`: the cursor moves past `OWS`; it gives whether there was any
(`startsWs`). -/
theorem ows_spec {sec : Slice U8} {rows : Slice http1.lines.Row} {c : http1.field.Cursor}
    {s : Bytes} (h : Reads sec rows c s) :
    ∃ c', http1.field.Cursor.ows c sec = ok (startsWs s, c') ∧ c'.end = c.end ∧
      c'.next = c.next ∧ Reads sec rows c' (s.dropWhile isWsp) := by
  obtain ⟨hle, hfit, t, ht, hs⟩ := h
  have hmax : sec.val.length ≤ Usize.max := by scalar_tac
  unfold http1.field.Cursor.ows
  obtain ⟨line, hline, hlv⟩ := part_spec sec 0#usize c.end
  rw [hline, bind_ok]
  have hlv' : line.val = sec.val.take c.end.val := by
    rw [hlv]
    simp [range, hfit]
  obtain ⟨n, hn, hnv⟩ := spaces_spec line c.at
  rw [hn, bind_ok]
  simp only [lift, bind_ok]
  have hseg : seg sec.val c.at.val c.end.val = specBytes (line.val.drop c.at.val) := by
    rw [seg_eq sec.val hle hfit, hlv', specBytes_drop']
  have hnv' : n.val = ((seg sec.val c.at.val c.end.val).takeWhile isWsp).length := by
    rw [hnv, ws_count, hseg]
  have hnle : n.val ≤ c.end.val - c.at.val := by
    have := takeWhile_length_le isWsp (seg sec.val c.at.val c.end.val)
    rw [seg_length sec.val hle hfit] at this
    omega
  have hat : (core.num.Usize.wrapping_add c.at n).val = c.at.val + n.val :=
    wadd_val _ _ (by omega)
  have hstart : (n != 0#usize) = startsWs s := by
    rw [bne_zero, hs, hnv']
    cases hsg : seg sec.val c.at.val c.end.val with
    | nil =>
      simp only [List.takeWhile_nil, List.length_nil, ne_eq, not_true_eq_false, decide_false,
        List.nil_append]
      cases t with
      | nil => rfl
      | cons x r => rw [ht.comma x r rfl]; rfl
    | cons x r =>
      simp only [List.takeWhile_cons, List.cons_append, startsWs]
      cases isWsp x <;> simp
  rw [hstart]
  refine ⟨_, rfl, rfl, rfl, ?_, hfit, t, ht, ?_⟩
  · simp only [hat]
    omega
  · simp only [hat]
    rw [hs, dropWhile_append_stop isWsp wsp_comma _ t ht.comma, dropWhile_eq_drop, ← hnv',
      seg_drop sec.val hle hfit n.val (by omega)]

/-- `Cursor::token`: the cursor moves past the longest run of tchar; it gives
where the run starts and ends. -/
theorem token_spec {sec : Slice U8} {rows : Slice http1.lines.Row} {c : http1.field.Cursor}
    {s : Bytes} (h : Reads sec rows c s) :
    ∃ i, http1.field.Cursor.token c sec = ok ((c.at, i), { c with «at» := i }) ∧
      i.val = c.at.val + (s.takeWhile isTchar).length ∧
      seg sec.val c.at.val i.val = s.takeWhile isTchar ∧
      Reads sec rows { c with «at» := i } (s.dropWhile isTchar) := by
  obtain ⟨hle, hfit, t, ht, hs⟩ := h
  have hmax : sec.val.length ≤ Usize.max := by scalar_tac
  unfold http1.field.Cursor.token
  obtain ⟨part1, hp, hpv⟩ := part_spec sec c.at c.end
  rw [hp, bind_ok]
  obtain ⟨n, hn, hnv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass
    (fun b => isTchar (specByte b)) Http1ChunkLine.token_spec part1
  rw [hn, bind_ok]
  simp only [lift, bind_ok]
  have htw : s.takeWhile isTchar = (seg sec.val c.at.val c.end.val).takeWhile isTchar := by
    rw [hs, takeWhile_append_stop isTchar tchar_comma _ t ht.comma]
  have hnv' : n.val = (s.takeWhile isTchar).length := by
    rw [hnv, tchar_count, hpv, htw]
  have hnle : n.val ≤ c.end.val - c.at.val := by
    have := takeWhile_length_le isTchar (seg sec.val c.at.val c.end.val)
    rw [seg_length sec.val hle hfit, ← htw] at this
    omega
  have hat : (core.num.Usize.wrapping_add c.at n).val = c.at.val + n.val :=
    wadd_val _ _ (by omega)
  refine ⟨_, rfl, by rw [hat, hnv'], ?_, ?_⟩
  · rw [hat, ← seg_take sec.val hle hfit n.val (by omega), hnv', htw]
    exact take_takeWhile isTchar _
  · refine ⟨by simp only [hat]; omega, hfit, t, ht, ?_⟩
    simp only [hat]
    rw [hs, dropWhile_append_stop isTchar tchar_comma _ t ht.comma, dropWhile_eq_drop,
      ← htw, ← hnv', seg_drop sec.val hle hfit n.val (by omega)]

/-! ## Quoted strings, tokens and semicolons -/

theorem bne_usize (a b : Usize) : (a != b) = decide (a.val ≠ b.val) := by
  by_cases h : a.val = b.val
  · have : a = b := UScalar.eq_of_val_eq h
    subst this
    simp
  · have : a ≠ b := fun e => h (by rw [e])
    simp [this, h]

theorem code_ne_end (o : Option Http1Spec.Byte) : (code o != http1.field.END) = o.isSome := by
  rw [end_eq]
  cases o with
  | none => rfl
  | some x =>
    have : code (some x) ≠ 256#u16 := cast16_ne_256 _
    simp [this]

theorem code_ne_lit (o : Option Http1Spec.Byte) (k : U8) (h : o ≠ some (specByte k)) :
    ¬ code o = UScalar.cast .U16 k := fun e => h ((code_eq_lit o k).mp e)

theorem qs_loop_stop (sec : Slice U8) (rows : Slice http1.lines.Row) (c : http1.field.Cursor)
    (closed : Bool) :
    http1.field.Cursor.quoted_string_loop c sec rows closed false = ok (closed, c) := by
  rw [http1.field.Cursor.quoted_string_loop]
  simp

theorem sb_dq : specByte 34#u8 = bDQUOTE := by decide
theorem sb_bs : specByte 92#u8 = bBackslash := by decide
theorem sb_semi : specByte 59#u8 = bSemi := by decide
theorem sb_eq : specByte 61#u8 = bEq := by decide
theorem sb_slash : specByte 47#u8 = bSlash := by decide
theorem sb_comma : specByte 44#u8 = bComma := by decide

theorem sq_nil : scanQuoted [] = none := by rw [scanQuoted]

theorem sq_cons (x : Http1Spec.Byte) (r : Bytes) : scanQuoted (x :: r) =
    if x == bDQUOTE then some ([], r)
    else if x == bBackslash then
      match r with
      | [] => none
      | y :: r' =>
        if isQuotedPairChar y then (scanQuoted r').map (fun p => (y :: p.1, p.2)) else none
    else if isQdtext x then (scanQuoted r).map (fun p => (x :: p.1, p.2))
    else none := by
  cases r with
  | nil => conv_lhs => rw [scanQuoted]
  | cons y r' => rw [scanQuoted]

/-- The loop of `Cursor::quoted_string`, after the opening DQUOTE: it reads the
rest of the quoted-string as `scanQuoted` does (RFC 9110 5.6.4). -/
theorem qs_loop_spec (sec : Slice U8) (rows : Slice http1.lines.Row) :
    ∀ (n : Nat) (c : http1.field.Cursor) (s : Bytes), s.length ≤ n → Reads sec rows c s →
      ∃ b c', http1.field.Cursor.quoted_string_loop c sec rows false true = ok (b, c') ∧
        b = (scanQuoted s).isSome ∧
        ∀ v r, scanQuoted s = some (v, r) → Reads sec rows c' r := by
  intro n
  induction n with
  | zero =>
    intro c s hl h
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs
    rw [http1.field.Cursor.quoted_string_loop]
    simp only [↓reduceIte]
    rw [peek_spec h, bind_ok]
    obtain ⟨c1, hc1, _⟩ := bump_spec h
    rw [hc1, bind_ok]
    simp only [lift, bind_ok, List.head?_nil]
    rw [if_f (code_ne_lit none 34#u8 (by simp)), if_f (code_ne_lit none 92#u8 (by simp)), is_qdtext_spec,
      bind_ok, code_ne_end]
    simp only [Option.isSome_none, Bool.false_and]
    rw [qs_loop_stop]
    exact ⟨false, c1, rfl, by simp [scanQuoted], fun v r e => by simp [scanQuoted] at e⟩
  | succ n ih =>
    intro c s hl h
    rw [http1.field.Cursor.quoted_string_loop]
    simp only [↓reduceIte]
    rw [peek_spec h, bind_ok]
    obtain ⟨c1, hc1, h1⟩ := bump_spec h
    rw [hc1, bind_ok]
    simp only [lift, bind_ok]
    cases s with
    | nil =>
      simp only [List.head?_nil]
      simp only [code_ne_lit none 34#u8 (by simp), code_ne_lit none 92#u8 (by simp), ↓reduceIte]
      rw [is_qdtext_spec,
        bind_ok, code_ne_end]
      simp only [Option.isSome_none, Bool.false_and]
      rw [qs_loop_stop]
      exact ⟨false, c1, rfl, by simp [sq_nil], fun v r e => by simp [sq_nil] at e⟩
    | cons x r =>
      simp only [List.head?_cons, List.tail_cons] at h1 ⊢
      by_cases hq : x = bDQUOTE
      · simp only [(code_eq_lit (some x) 34#u8).mpr (by rw [hq, sb_dq]), ↓reduceIte]
        rw [qs_loop_stop]
        refine ⟨true, c1, rfl, by simp [sq_cons, hq], fun v r' e => ?_⟩
        simp only [sq_cons, hq, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at e
        rw [← e.2]
        exact h1
      have hq' : (x == bDQUOTE) = false := by simpa using hq
      simp only [code_ne_lit (some x) 34#u8 (by rw [sb_dq]; simpa using hq), ↓reduceIte]
      by_cases hb : x = bBackslash
      · have hb' : (x == bBackslash) = true := by simpa using hb
        simp only [(code_eq_lit (some x) 92#u8).mpr (by rw [hb, sb_bs]), ↓reduceIte]
        rw [peek_spec h1, bind_ok]
        obtain ⟨c2, hc2, h2⟩ := bump_spec h1
        rw [hc2, bind_ok]
        cases r with
        | nil =>
          simp only [List.head?_nil]
          rw [is_pair_spec, bind_ok, code_ne_end]
          simp only [Option.isSome_none, Bool.false_and]
          rw [qs_loop_stop]
          refine ⟨false, c2, rfl, by simp [sq_cons, hq', hb'], fun v r e => ?_⟩
          simp [sq_cons, hq', hb'] at e
        | cons y r' =>
          simp only [List.head?_cons, List.tail_cons] at h2 ⊢
          rw [is_pair_spec, bind_ok, code_ne_end, cast8_code, specByte_octet]
          simp only [Option.isSome_some, Bool.true_and]
          cases hy : isQuotedPairChar y
          · rw [qs_loop_stop]
            refine ⟨false, c2, rfl, by simp [sq_cons, hq', hb', hy], fun v r e => ?_⟩
            simp [sq_cons, hq', hb', hy] at e
          · obtain ⟨b, c', hl', hb2, hr'⟩ := ih c2 r' (by simp at hl; omega) h2
            refine ⟨b, c', hl', ?_, fun v r e => ?_⟩
            · rw [hb2]
              simp [sq_cons, hq', hb', hy]
            · simp only [sq_cons, hq', hb', hy, Bool.false_eq_true, ↓reduceIte] at e
              obtain ⟨⟨v', r''⟩, he, hve⟩ := Option.map_eq_some_iff.mp e
              simp only [Prod.mk.injEq] at hve
              rw [← hve.2]
              exact hr' _ _ he
      · have hb' : (x == bBackslash) = false := by simpa using hb
        simp only [code_ne_lit (some x) 92#u8 (by rw [sb_bs]; simpa using hb), ↓reduceIte]
        rw [is_qdtext_spec, bind_ok,
          code_ne_end, cast8_code, specByte_octet]
        simp only [Option.isSome_some, Bool.true_and]
        cases hd : isQdtext x
        · rw [qs_loop_stop]
          refine ⟨false, c1, rfl, by simp [sq_cons, hq', hb', hd], fun v r e => ?_⟩
          simp [sq_cons, hq', hb', hd] at e
        · obtain ⟨b, c', hl', hb2, hr'⟩ := ih c1 r (by simp at hl; omega) h1
          refine ⟨b, c', hl', ?_, fun v r' e => ?_⟩
          · rw [hb2]
            simp [sq_cons, hq', hb', hd]
          · simp only [sq_cons, hq', hb', hd, Bool.false_eq_true, ↓reduceIte] at e
            obtain ⟨⟨v', r''⟩, he, hve⟩ := Option.map_eq_some_iff.mp e
            simp only [Prod.mk.injEq] at hve
            rw [← hve.2]
            exact hr' _ _ he

/-- `Cursor::token_or_quoted`: the cursor moves past `token / quoted-string`;
it gives whether one was here (`scanTokenOrQuoted`, RFC 9110 5.6.2, 5.6.4). -/
theorem token_or_quoted_spec {sec : Slice U8} {rows : Slice http1.lines.Row}
    {c : http1.field.Cursor} {s : Bytes} (h : Reads sec rows c s) :
    ∃ b c', http1.field.Cursor.token_or_quoted c sec rows = ok (b, c') ∧
      b = (scanTokenOrQuoted s).isSome ∧
      ∀ v r, scanTokenOrQuoted s = some (v, r) → Reads sec rows c' r := by
  unfold http1.field.Cursor.token_or_quoted
  rw [peek_spec h, bind_ok]
  simp only [lift, bind_ok]
  have htok : s.head? ≠ some bDQUOTE → ∃ b c', (do
      let ((start, «end»), self1) ← http1.field.Cursor.token c sec
      ok («end» != start, self1)) = ok (b, c') ∧
      b = !(s.takeWhile isTchar).isEmpty ∧ Reads sec rows c' (s.dropWhile isTchar) := by
    intro _
    obtain ⟨i, hi, hiv, _, hr⟩ := token_spec h
    rw [hi, bind_ok]
    refine ⟨_, _, rfl, ?_, hr⟩
    rw [bne_usize, hiv]
    cases s.takeWhile isTchar <;> simp
  cases s with
  | nil =>
    simp only [List.head?_nil, code_ne_lit none 34#u8 (by simp), ↓reduceIte]
    obtain ⟨b, c', he, hb, _⟩ := htok (by simp)
    rw [he]
    refine ⟨b, c', rfl, by rw [hb]; rfl, fun v r e => by simp [scanTokenOrQuoted] at e⟩
  | cons x r =>
    by_cases hq : x = bDQUOTE
    · simp only [List.head?_cons, (code_eq_lit (some x) 34#u8).mpr (by simp [hq, sb_dq]), ↓reduceIte]
      unfold http1.field.Cursor.quoted_string
      rw [peek_spec h, bind_ok]
      simp only [lift, bind_ok]
      have hnq : (code (x :: r).head? != UScalar.cast .U16 34#u8) = false := by
        rw [(code_eq_lit (x :: r).head? 34#u8).mpr (by simp [hq, sb_dq])]
        simp
      rw [hnq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c1, hc1, h1⟩ := bump_spec h
      rw [hc1, bind_ok]
      obtain ⟨b, c', hl, hb, hr⟩ := qs_loop_spec sec rows r.length c1 r (le_refl _) h1
      rw [hl]
      have hs : scanTokenOrQuoted (x :: r) = scanQuoted r := by simp [scanTokenOrQuoted, hq]
      exact ⟨b, c', rfl, by rw [hs, hb], fun v r' e => hr v r' (by rw [← hs]; exact e)⟩
    · simp only [List.head?_cons, code_ne_lit (some x) 34#u8 (by simp [sb_dq, hq]), ↓reduceIte]
      obtain ⟨b, c', he, hb, hr⟩ := htok (by simp [hq])
      rw [he]
      have hq' : (x == bDQUOTE) = false := by simpa using hq
      refine ⟨b, c', rfl, ?_, fun v r' e => ?_⟩
      · rw [hb]
        simp only [scanTokenOrQuoted, hq', Bool.false_eq_true, ↓reduceIte, scanToken]
        by_cases hE : (List.takeWhile isTchar (x :: r)).isEmpty = true <;> simp [hE]
      · simp only [scanTokenOrQuoted, hq', Bool.false_eq_true, ↓reduceIte, scanToken] at e
        by_cases hE : (List.takeWhile isTchar (x :: r)).isEmpty = true
        · simp only [hE, ↓reduceIte] at e
          cases e
        · simp only [hE, Bool.false_eq_true, ↓reduceIte] at e
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          rw [← e.2]
          exact hr

/-- A cursor before an octet that is not the comma between two lines is inside
its line. -/
theorem Reads.inside {sec : Slice U8} {rows : Slice http1.lines.Row} {c : http1.field.Cursor}
    {s : Bytes} (h : Reads sec rows c s) {x : Http1Spec.Byte} (hx : s.head? = some x)
    (hc : x ≠ bComma) : c.at.val < c.end.val := by
  obtain ⟨hle, hfit, t, ht, hs⟩ := h
  by_contra hn
  have he : c.at.val = c.end.val := by omega
  rw [he, seg_self, List.nil_append] at hs
  rw [hs] at hx
  cases t with
  | nil => cases hx
  | cons y r =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    exact hc (hx ▸ ht.comma y r rfl)

/-- `Cursor::semicolon`: past `OWS ";" OWS` when it is here; the cursor stays
put otherwise. -/
theorem semicolon_spec {sec : Slice U8} {rows : Slice http1.lines.Row}
    {c : http1.field.Cursor} {s : Bytes} (h : Reads sec rows c s) :
    ∃ b c', http1.field.Cursor.semicolon c sec = ok (b, c') ∧
      ((s.dropWhile isWsp).head? = some bSemi →
        b = true ∧ Reads sec rows c' (((s.dropWhile isWsp).drop 1).dropWhile isWsp)) ∧
      ((s.dropWhile isWsp).head? ≠ some bSemi → b = false ∧ c' = c) := by
  obtain ⟨c1, hc1, _, _, h1⟩ := ows_spec h
  have key : http1.field.Cursor.semicolon c sec = (do
      let i ← http1.field.Cursor.peek c1 sec
      if (i != UScalar.cast .U16 59#u8) = true then ok (false, c)
      else
        let (_, ahead) ← http1.field.Cursor.ows
          { c1 with «at» := core.num.Usize.wrapping_add c1.at 1#usize } sec
        ok (true, ahead)) := by
    unfold http1.field.Cursor.semicolon
    rw [hc1, bind_ok]
    simp only [lift, bind_ok]
    rfl
  rw [key, peek_spec h1, bind_ok]
  by_cases hs : (s.dropWhile isWsp).head? = some bSemi
  · have hb : (code (s.dropWhile isWsp).head? != UScalar.cast .U16 59#u8) = false := by
      rw [(code_eq_lit (s.dropWhile isWsp).head? 59#u8).mpr (by rw [hs, sb_semi])]
      simp
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt := h1.inside hs (by decide)
    have h2 := h1.step hlt
    obtain ⟨c3, hc3, _, _, h3⟩ := ows_spec h2
    rw [hc3, bind_ok]
    refine ⟨true, c3, rfl, fun _ => ⟨rfl, ?_⟩, fun hn => absurd hs hn⟩
    rw [List.drop_one]
    exact h3
  · have hb : (code (s.dropWhile isWsp).head? != UScalar.cast .U16 59#u8) = true := by
      rw [bne_iff_ne]
      exact code_ne_lit (s.dropWhile isWsp).head? 59#u8 (by rw [sb_semi]; exact hs)
    rw [hb]
    simp only [↓reduceIte]
    exact ⟨false, c, rfl, fun h' => absurd h' hs, fun _ => ⟨rfl, rfl⟩⟩

#print axioms qs_loop_spec
#print axioms token_or_quoted_spec
#print axioms semicolon_spec
#print axioms line_spec
#print axioms new_spec
#print axioms peek_spec
#print axioms bump_spec
#print axioms ows_spec
#print axioms token_spec

end Http1Bridge.Field
