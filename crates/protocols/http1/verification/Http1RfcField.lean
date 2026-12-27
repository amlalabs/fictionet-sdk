import Http1BridgeFieldLine
import Http1BridgeHeadSection
import Http1Reference.FieldSection

/-! # Field lines and field sections, against RFC 9112 5 and RFC 9110 5.5

The translated readers of `field.rs` and `head.rs` against the spec's own
grammar for a recipient that rejects NUL and the other control characters
(RFC 9110 5.5) and a bare CR (RFC 9112 2.2):

* `field_line_recv`: `field::field_line`, on a row the lines scanner marked
  clean exactly when its octets are HTAB, SP, VCHAR or obs-text, says the line
  is a field line exactly when the recipient's `RecvFieldLine` reads a field
  from it, and then the row records that field's name and value.
* `field_section_recv`: `head::field_section`, on rows that hold the lines of
  a field section, accepts the section (no bad line, no whitespace before a
  colon, no line that starts with whitespace) exactly when
  `RecvFieldSection` reads it with obs-fold refused, and then row `k` records
  the name and value of field `k`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc

/-! ## The shape of a line -/

theorem tchar_not_wsp : ∀ x : Http1Spec.Byte, isTchar x = true → isWsp x = false := by decide

theorem tchar_valueOctet : ∀ x : Http1Spec.Byte, isTchar x = true → valueOctet x = true := by decide

theorem colon_valueOctet : valueOctet bColon = true := by decide

theorem startsWs_of_name {L : Bytes} (h : (L.takeWhile isTchar).isEmpty = false) :
    startsWs L = false := by
  cases L with
  | nil => simp at h
  | cons y r =>
    cases hy : isTchar y with
    | true => exact tchar_not_wsp y hy
    | false => simp [hy] at h

/-- A line is a field line, in the shape `field_line` gives, exactly when it
starts with a name and a colon and the scanner found it clean. -/
theorem shape_field_iff (c b : Bool) (L : Bytes) :
    Http1Bridge.Field.lineShape c b L = .Field ↔ hasName L = true ∧ c = true := by
  unfold Http1Bridge.Field.lineShape hasName
  cases hn : (L.takeWhile isTchar).isEmpty with
  | true =>
    cases hd : L.dropWhile isTchar with
    | nil => cases startsWs L <;> simp
    | cons x r =>
      cases startsWs L <;> simp
  | false =>
    rw [startsWs_of_name hn]
    cases hd : L.dropWhile isTchar with
    | nil => simp
    | cons x r =>
      cases hx : (x == bColon) <;> cases c <;> simp [hx] <;> split <;> simp

/-- A line parses as a field line exactly when it starts with a name and a
colon and every octet is a field-value octet. -/
theorem parse_isSome_iff (L : Bytes) :
    (parseFieldLine L).isSome = true ↔ hasName L = true ∧ L.all valueOctet = true := by
  have hL : L = L.takeWhile isTchar ++ L.dropWhile isTchar :=
    (List.takeWhile_append_dropWhile).symm
  have hn : (L.takeWhile isTchar).all valueOctet = true :=
    List.all_eq_true.mpr fun x hx =>
      tchar_valueOctet x (List.all_eq_true.mp (takeWhile_all isTchar L) x hx)
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hname, hafter, -⟩ := parseFieldLine_shape hf
    refine ⟨hname, ?_⟩
    unfold hasName at hname
    unfold afterColon at hafter
    cases hd : L.dropWhile isTchar with
    | nil => rw [hd] at hname; cases hname
    | cons x r =>
      rw [hd] at hname hafter
      have hx : x = bColon := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hname
        exact hname.1
      rw [hL, hd, List.all_append, hn, Bool.true_and, List.all_cons, hx, colon_valueOctet,
        Bool.true_and]
      simpa using hafter
  · rintro ⟨hname, hall⟩
    have hafter : (afterColon L).all valueOctet = true := by
      unfold afterColon
      exact List.all_eq_true.mpr fun x hx =>
        List.all_eq_true.mp hall x
          (((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).subset hx)
    rw [parseFieldLine_of_shape hname hafter]
    rfl

/-! ## Octets of a row -/

theorem seg_map (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) :
    Http1Bridge.Field.seg l a b = ((l.take b).drop a).map (fun x : U8 => UInt8.ofNat x.val) := by
  rw [Http1Bridge.Field.seg_eq l hab hb, specBytes, List.map_drop]
  rfl

theorem dropWsRight_take (s : Bytes) : s.take (dropWsRight s).length = dropWsRight s := by
  obtain ⟨W, hs, -⟩ := dropWsRight_split s
  calc s.take (dropWsRight s).length = (dropWsRight s ++ W).take (dropWsRight s).length := by
        rw [← hs]
    _ = dropWsRight s := by simp

/-! ## A field line -/

/-- RFC 9112 5, RFC 9110 5.5: for a recipient that rejects NUL and other
control characters, `field::field_line` on the row `row` of `sec`, which the
lines scanner marked clean exactly when every octet of the line is HTAB, SP,
VCHAR or obs-text, says the line is a field line exactly when `RecvFieldLine`
reads a field from its octets; the row it leaves then records where that
field's name and value are. -/
theorem field_line_recv (sec : Slice U8) (row : http1.lines.Row) (ch : Choices)
    (hnul : ch.nul = .reject) (hctl : ch.otherCtl = .reject)
    (hse : row.start.val ≤ row.end.val) (he : row.end.val ≤ sec.val.length)
    (hc : row.clean = (((sec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x)) :
    ∃ sh row', http1.field.field_line sec row = ok (sh, row') ∧
      ((∃ f, RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val)) f) ↔ sh = .Field) ∧
      ∀ f, RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val)) f →
        row'.start = row.start ∧ row'.end = row.end ∧
        row.start.val ≤ row'.name_end.val ∧ row'.name_end.val ≤ row'.value_start.val ∧
        row'.value_start.val ≤ row'.value_end.val ∧ row'.value_end.val ≤ row.end.val ∧
        f.name = ((sec.val.take row'.name_end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val) ∧
        f.value = ((sec.val.take row'.value_end.val).drop row'.value_start.val).map
          (fun b : U8 => UInt8.ofNat b.val) := by
  obtain ⟨row', hfl, -, hfield⟩ := Http1Bridge.Field.field_line_spec sec row hse he
  have hL := seg_map sec.val hse he
  generalize hLdef : ((sec.val.take row.end.val).drop row.start.val).map
    (fun b : U8 => UInt8.ofNat b.val) = L at hc hL ⊢
  rw [hL] at hfl hfield
  refine ⟨_, row', hfl, ?_, ?_⟩
  · rw [shape_field_iff, hc]
    show (∃ f, RecvFieldLine ch L f) ↔ hasName L = true ∧ L.all valueOctet = true
    rw [← parse_isSome_iff, Option.isSome_iff_exists]
    exact exists_congr fun f => parseFieldLine_iff ch hnul hctl L f
  · intro f hf
    have hp := (parseFieldLine_iff ch hnul hctl L f).mp hf
    have hs : (parseFieldLine L).isSome = true := by rw [hp]; rfl
    obtain ⟨hname, hall⟩ := (parse_isSome_iff L).mp hs
    have hsh : Http1Bridge.Field.lineShape row.clean row.bare_cr L = .Field := by
      rw [shape_field_iff, hc]
      exact ⟨hname, hall⟩
    obtain ⟨ne, vs, ve, hrow, hne, hvs, hve⟩ := hfield hsh
    have hafter : (afterColon L).all valueOctet = true := by
      unfold afterColon
      exact List.all_eq_true.mpr fun x hx =>
        List.all_eq_true.mp hall x
          (((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).subset hx)
    rw [parseFieldLine_of_shape hname hafter] at hp
    cases hp
    have hLlen : L.length = row.end.val - row.start.val := by
      rw [← hLdef]; simp; omega
    -- the name, the colon, the whitespace and the value lie inside the line
    have hk : (L.takeWhile isTchar).length < L.length := by
      unfold hasName at hname
      have := congrArg List.length (List.takeWhile_append_dropWhile (p := isTchar) (l := L))
      cases hd : L.dropWhile isTchar with
      | nil => rw [hd] at hname; cases hname
      | cons x r => rw [hd] at this; simp at this; omega
    have hlv : Http1Bridge.Field.lineValue L =
        dropWsRight (L.drop ((L.takeWhile isTchar).length + 1 +
          (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length)) := by
      unfold Http1Bridge.Field.lineValue dropWsLeft
      rw [Http1Bridge.Field.dropWhile_eq_drop, List.drop_drop,
        Http1Bridge.Field.dropWhile_eq_drop, List.drop_drop]
      congr 2
      omega
    have hw : (L.takeWhile isTchar).length + 1 +
        (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length ≤ L.length := by
      have h1 := Http1Bridge.Field.takeWhile_length_le isWsp ((L.dropWhile isTchar).drop 1)
      rw [Http1Bridge.Field.dropWhile_eq_drop, List.drop_drop, List.length_drop] at h1
      rw [Http1Bridge.Field.dropWhile_eq_drop, List.drop_drop]
      omega
    have hvl : (Http1Bridge.Field.lineValue L).length ≤
        L.length - ((L.takeWhile isTchar).length + 1 +
          (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length) := by
      rw [hlv]
      have := Http1Bridge.Field.dropWsRight_length
        (L.drop ((L.takeWhile isTchar).length + 1 +
          (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length))
      simpa using this
    subst hrow
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Http1Bridge.Field.recorded]
    any_goals omega
    · have e1 := Http1Bridge.Field.seg_take (a := row.start.val) (b := row.end.val) sec.val hse he
        (L.takeWhile isTchar).length (by omega)
      rw [← seg_map sec.val (by omega) (by omega), hne, ← e1, hL,
        Http1Bridge.Field.take_takeWhile]
    · show Http1Bridge.Field.lineValue L = _
      have e1 := Http1Bridge.Field.seg_drop (a := row.start.val) (b := row.end.val) sec.val hse he
        ((L.takeWhile isTchar).length + 1 +
          (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length) (by omega)
      have e2 := Http1Bridge.Field.seg_take (a := vs.val) (b := row.end.val) sec.val (by omega) he
        (Http1Bridge.Field.lineValue L).length (by omega)
      have hvs' : vs.val = row.start.val + ((L.takeWhile isTchar).length + 1 +
          (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length) := by omega
      rw [← seg_map sec.val (by omega) (by omega), hve, ← e2, hvs', ← e1, hL, hlv, dropWsRight_take]

/-! ## A field section -/

theorem cr_not_valueOctet : valueOctet bCR = false := by decide

/-- A line that parses as a field line holds no CR and does not start with
whitespace, so the strict section reader takes it as it is. -/
theorem parsePlainLine_eq (l : Bytes) : parsePlainLine l = parseFieldLine l := by
  unfold parsePlainLine
  cases hp : parseFieldLine l with
  | none => split <;> rfl
  | some f =>
    have hs : (parseFieldLine l).isSome = true := by rw [hp]; rfl
    obtain ⟨hname, hall⟩ := (parse_isSome_iff l).mp hs
    have hcr : l.contains bCR = false := by
      cases hc : l.contains bCR with
      | false => rfl
      | true =>
        have hm : bCR ∈ l := by simpa using hc
        have := List.all_eq_true.mp hall bCR hm
        rw [cr_not_valueOctet] at this
        cases this
    have hws : startsWs l = false := by
      apply startsWs_of_name
      unfold hasName at hname
      cases hd : l.dropWhile isTchar with
      | nil => rw [hd] at hname; cases hname
      | cons x r =>
        rw [hd] at hname
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hname
        exact hname.2
    rw [hcr, hws]
    rfl

theorem parseFieldsStrict_eq : ∀ ls : List Bytes, parseFieldsStrict ls = parseFieldLines ls
  | [] => rfl
  | l :: ls => by
    rw [parseFieldsStrict, parseFieldLines, parsePlainLine_eq, parseFieldsStrict_eq ls]

theorem each2_exists_iff {α β : Type} (P : α → β → Prop) :
    ∀ ls : List α, (∃ fs, Each2 P ls fs) ↔ ∀ l ∈ ls, ∃ f, P l f
  | [] => by
    constructor
    · intro _ _ h
      cases h
    · intro _
      exact ⟨[], Each2.nil⟩
  | l :: ls => by
    constructor
    · rintro ⟨fs, h⟩
      cases h with
      | cons h1 h2 =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, h1⟩
        · exact (each2_exists_iff P ls).mp ⟨_, h2⟩ x hx
    · intro h
      obtain ⟨f, hf⟩ := h l (List.mem_cons_self ..)
      obtain ⟨fs, hfs⟩ := (each2_exists_iff P ls).mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
      exact ⟨f :: fs, Each2.cons hf hfs⟩

theorem each2_getElem {α β : Type} {P : α → β → Prop} :
    ∀ {ls : List α} {fs : List β}, Each2 P ls fs → ∀ (k : Nat) (f : β), fs[k]? = some f →
      ∃ l, ls[k]? = some l ∧ P l f
  | _, _, Each2.nil, _, _, h => by cases h
  | _, _, Each2.cons h1 h2, 0, f, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, h1⟩
  | _, _, Each2.cons _ h2, k + 1, f, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact each2_getElem h2 k f h

theorem shape_not_field (sh : http1.field.Shape) :
    (Http1Bridge.Head.isBad sh || Http1Bridge.Head.isWsColon sh || Http1Bridge.Head.isCont sh) =
      false ↔ sh = .Field := by
  cases sh <;> simp [Http1Bridge.Head.isBad, Http1Bridge.Head.isWsColon, Http1Bridge.Head.isCont]

theorem range_any_or (n : Nat) (p q t : Nat → Bool) :
    ((List.range n).any p || (List.range n).any q || (List.range n).any t) = false ↔
      ∀ k, k < n → (p k || q k || t k) = false := by
  simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
    exact ⟨⟨by simpa using h1 k hk, by simpa using h2 k hk⟩, by simpa using h3 k hk⟩
  · intro h
    exact ⟨⟨fun k hk => by simpa using (h k hk).1.1, fun k hk => by simpa using (h k hk).1.2⟩,
      fun k hk => by simpa using (h k hk).2⟩

/-- RFC 9112 5, 5.2, 2.2; RFC 9110 5.5: for a recipient that refuses obs-fold,
a bare CR, a line that starts with whitespace right after the start-line, NUL
and other control characters (`StrictLines`), `head::field_section` over the
first `count` rows of `rows`, whose row `k` holds line `k` of `fls` and is
marked clean exactly when every octet of that line is HTAB, SP, VCHAR or
obs-text, finds no bad line, no whitespace before a colon and no line that
starts with whitespace exactly when `RecvFieldSection` reads the lines as a
field section; then row `k` records the name and the value of field `k`. -/
theorem field_section_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x)) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      ((out.bad || out.ws_colon || out.continuation) = false ↔
        ∃ fs, RecvFieldSection ch afterStart false fls fs) ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∀ (k : Nat) (f : Field), fs[k]? = some f →
        ∃ row : http1.lines.Row, rows'.val[k]? = some row ∧
          row.name_end.val ≤ row.value_start.val ∧ row.value_start.val ≤ row.value_end.val ∧
          f.name = ((sec.val.take row.name_end.val).drop row.start.val).map
            (fun b : U8 => UInt8.ofNat b.val) ∧
          f.value = ((sec.val.take row.value_end.val).drop row.value_start.val).map
            (fun b : U8 => UInt8.ofNat b.val) := by
  -- each row, read by `field_line`
  have hex : ∀ k, ∃ p : http1.field.Shape × http1.lines.Row, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok p := by
    intro k
    by_cases hk : k < count.val
    · obtain ⟨row, hr, h1, h2, -, hc⟩ := hrows k hk
      obtain ⟨sh, row', hfl, -⟩ := field_line_recv sec row ch hch.nul hch.ctl h1 h2 hc
      refine ⟨(sh, row'), fun _ => ?_⟩
      rw [hr]
      exact hfl
    · exact ⟨(.Bad, http1.lines.Row.EMPTY), fun h => absurd h hk⟩
  have hline : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) =
        ok ((Classical.choose (hex k)).1, (Classical.choose (hex k)).2) ∧
      ((∃ f, RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val)) f) ↔ (Classical.choose (hex k)).1 = .Field) ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      ∀ f, RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val)) f →
        ((Classical.choose (hex k)).2).start = row.start ∧
        ((Classical.choose (hex k)).2).name_end.val ≤ ((Classical.choose (hex k)).2).value_start.val ∧
        ((Classical.choose (hex k)).2).value_start.val ≤ ((Classical.choose (hex k)).2).value_end.val ∧
        f.name = ((sec.val.take ((Classical.choose (hex k)).2).name_end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val) ∧
        f.value = ((sec.val.take ((Classical.choose (hex k)).2).value_end.val).drop
          ((Classical.choose (hex k)).2).value_start.val).map (fun b : U8 => UInt8.ofNat b.val) := by
    intro k hk
    obtain ⟨row, hr, h1, h2, hl, hc⟩ := hrows k hk
    obtain ⟨sh, row', hfl, hiff, hpos⟩ := field_line_recv sec row ch hch.nul hch.ctl h1 h2 hc
    have hget : rows.val[k]?.getD http1.lines.Row.EMPTY = row := by rw [hr]; rfl
    have hP := Classical.choose_spec (hex k) hk
    generalize hq : Classical.choose (hex k) = q at hP
    rw [hget, hfl] at hP
    simp only [ok.injEq] at hP
    subst hP
    refine ⟨row, hr, by rw [hget, hfl], by rw [hiff], hl, ?_⟩
    intro f hf
    obtain ⟨e1, -, -, e2, e3, -, e4, e5⟩ := hpos f hf
    exact ⟨e1, e2, e3, e4, e5⟩
  obtain ⟨out, rows', hsec, hsi, hra⟩ := Http1Bridge.Head.field_section_spec sec rows count
    (fun k => (Classical.choose (hex k)).1) (fun k => (Classical.choose (hex k)).2) hlen hsmall (fun k hk => (hline k hk).choose_spec.2.1)
  refine ⟨out, rows', hsec, ?_, ?_⟩
  · rw [hsi.bad, hsi.ws_colon, hsi.continuation, range_any_or]
    simp only [shape_not_field]
    rw [show (∃ fs, RecvFieldSection ch afterStart false fls fs) ↔
        ∃ fs, Each2 (fun l f => parseFieldLine l = some f) fls fs from
      exists_congr fun fs => by
        rw [recvFieldSection_strict_iff ch hch afterStart fls fs, parseFieldsStrict_eq,
          parseFieldLines_iff],
      each2_exists_iff]
    constructor
    · intro h l hl
      obtain ⟨k, hk, hkl⟩ := List.getElem_of_mem hl
      obtain ⟨row, -, -, hiff, hfl, -⟩ := hline k (by omega)
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hfl
      obtain ⟨f, hf⟩ := hiff.mpr (h k (by omega))
      rw [← hkl, hfl]
      exact ⟨f, (parseFieldLine_iff ch hch.nul hch.ctl _ f).mp hf⟩
    · intro h k hk
      obtain ⟨row, -, -, hiff, hfl, -⟩ := hline k hk
      obtain ⟨f, hf⟩ := h _ (List.mem_of_getElem? hfl)
      exact hiff.mp ⟨f, (parseFieldLine_iff ch hch.nul hch.ctl _ f).mpr hf⟩
  · intro fs hfs k f hf
    rw [recvFieldSection_strict_iff ch hch afterStart fls fs, parseFieldsStrict_eq,
      parseFieldLines_iff] at hfs
    obtain ⟨l, hl, hp⟩ := each2_getElem hfs k f hf
    have hk : k < count.val := by
      have := (List.getElem?_eq_some_iff.mp hl).1
      omega
    obtain ⟨row, -, -, -, hfl, hpos⟩ := hline k hk
    rw [hfl, Option.some.injEq] at hl
    subst hl
    obtain ⟨e1, e2, e3, e4, e5⟩ := hpos f ((parseFieldLine_iff ch hch.nul hch.ctl _ f).mpr hp)
    obtain ⟨row2, hr2, hreq, -⟩ := hra.read k hk
    refine ⟨row2, hr2, ?_⟩
    rw [hreq]
    exact ⟨e2, e3, by rw [e4, e1], e5⟩

end Http1Rfc
