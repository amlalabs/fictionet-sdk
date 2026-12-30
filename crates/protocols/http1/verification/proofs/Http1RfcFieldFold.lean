import Http1BridgeUnfold
import Http1RfcField

/-! # A response's field section with obs-fold replaced, against RFC 9112 5.2

A user agent "MUST replace each received obs-fold with one or more SP octets
prior to interpreting the field value" (RFC 9112 5.2), so the spec reads a
response's header and trailer sections with `RecvFieldSection ch afterStart
true`. The client does it in two steps: `head::unfold` joins each line that
starts with whitespace onto the line before it with one SP, in place, then
`head::field_section` reads the rows it leaves. `field_section_fold_recv`
says the two together accept exactly the sections the spec accepts, and that
what the rows record is a reading the spec allows, with the same field names
as any other (the spec lets each obs-fold become any number of SP; the code
writes one). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Field (seg seg_eq)

set_option autoImplicit false

namespace Http1Rfc

namespace Fold

/-! ## The spec's lines with obs-fold replaced -/

theorem mem_dropWhile {p : Http1Spec.Byte → Bool} {x : Http1Spec.Byte} (hx : p x = false) {l : Bytes}
    (h : x ∈ l) : x ∈ l.dropWhile p := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := l)] at h
  rcases List.mem_append.mp h with h | h
  · have := List.all_eq_true.mp (Http1Spec.Ref.takeWhile_all p l) x h
    rw [hx] at this
    cases this
  · exact h

theorem mem_dropWsLeft {x : Http1Spec.Byte} (hx : isWsp x = false) {l : Bytes} (h : x ∈ l) :
    x ∈ dropWsLeft l :=
  mem_dropWhile hx h

theorem mem_dropWsRight {x : Http1Spec.Byte} (hx : isWsp x = false) {l : Bytes} (h : x ∈ l) :
    x ∈ dropWsRight l :=
  List.mem_reverse.mpr (mem_dropWhile hx (List.mem_reverse.mpr h))

/-- An octet that is not whitespace stays on some logical line. -/
theorem unfoldGo_keeps {x : Http1Spec.Byte} (hx : isWsp x = false) :
    ∀ (ls : List Bytes) (acc cur : Bytes), (x ∈ acc ∨ x ∈ cur ∨ ∃ l ∈ ls, x ∈ l) →
      ∃ l' ∈ unfoldGo acc cur ls, x ∈ l'
  | [], acc, cur, h => by
    refine ⟨acc ++ cur, by simp [unfoldGo], ?_⟩
    rcases h with h | h | ⟨l, hl, _⟩
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
    · cases hl
  | l :: ls, acc, cur, h => by
    cases hs : startsWs l
    · simp only [unfoldGo, hs, Bool.false_eq_true, ↓reduceIte]
      rcases h with h | h | ⟨l', hl', h'⟩
      · exact ⟨acc ++ cur, List.mem_cons_self .., List.mem_append_left _ h⟩
      · exact ⟨acc ++ cur, List.mem_cons_self .., List.mem_append_right _ h⟩
      · rcases List.mem_cons.mp hl' with rfl | hl'
        · obtain ⟨l2, h2, h3⟩ := unfoldGo_keeps hx ls [] l' (Or.inr (Or.inl h'))
          exact ⟨l2, List.mem_cons_of_mem _ h2, h3⟩
        · obtain ⟨l2, h2, h3⟩ := unfoldGo_keeps hx ls [] l (Or.inr (Or.inr ⟨l', hl', h'⟩))
          exact ⟨l2, List.mem_cons_of_mem _ h2, h3⟩
    · simp only [unfoldGo, hs, ↓reduceIte]
      apply unfoldGo_keeps hx ls
      rcases h with h | h | ⟨l', hl', h'⟩
      · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ h))
      · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ (mem_dropWsRight hx h)))
      · rcases List.mem_cons.mp hl' with rfl | hl'
        · exact Or.inr (Or.inl (mem_dropWsLeft hx h'))
        · exact Or.inr (Or.inr ⟨l', hl', h'⟩)

theorem unfoldLines_keeps {x : Http1Spec.Byte} (hx : isWsp x = false) {fls : List Bytes} {l : Bytes}
    (hl : l ∈ fls) (h : x ∈ l) : ∃ l' ∈ unfoldLines fls, x ∈ l' := by
  cases fls with
  | nil => cases hl
  | cons f t =>
    show ∃ l' ∈ unfoldGo [] f t, x ∈ l'
    rcases List.mem_cons.mp hl with rfl | hl
    · exact unfoldGo_keeps hx t [] l (Or.inr (Or.inl h))
    · exact unfoldGo_keeps hx t [] f (Or.inr (Or.inr ⟨l, hl, h⟩))

theorem startsWs_cons (x : Http1Spec.Byte) (t : Bytes) : startsWs (x :: t) = isWsp x := rfl

/-- A fold onto a logical line that starts with whitespace leaves it starting
with whitespace. -/
theorem startsWs_join (acc cur t : Bytes) (h : startsWs (acc ++ cur) = true) :
    startsWs (acc ++ dropWsRight cur ++ [bSP] ++ t) = true := by
  cases acc with
  | cons a xs =>
    rw [List.cons_append] at h
    rw [List.cons_append, List.cons_append, List.cons_append, startsWs_cons]
    rw [startsWs_cons] at h
    exact h
  | nil =>
    obtain ⟨W, hW, -⟩ := Http1Spec.Ref.dropWsRight_split cur
    cases hd : dropWsRight cur with
    | nil =>
      rw [List.nil_append, List.nil_append, List.singleton_append, startsWs_cons]
      rfl
    | cons d ds =>
      rw [hd] at hW
      rw [List.nil_append, hW, List.cons_append, startsWs_cons] at h
      rw [List.nil_append, List.cons_append, List.cons_append, startsWs_cons]
      exact h

/-- The first logical line starts with whitespace when the first physical
line does. -/
theorem unfoldGo_head_ws : ∀ (ls : List Bytes) (acc cur : Bytes), startsWs (acc ++ cur) = true →
    ∀ h, (unfoldGo acc cur ls).head? = some h → startsWs h = true
  | [], acc, cur, hs, h, hh => by
    simp only [unfoldGo, List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact hs
  | l :: ls, acc, cur, hs, h, hh => by
    cases hl : startsWs l
    · simp only [unfoldGo, hl, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
        Option.some.injEq] at hh
      subst hh
      exact hs
    · simp only [unfoldGo, hl, ↓reduceIte] at hh
      exact unfoldGo_head_ws ls _ _ (startsWs_join acc cur _ hs) h hh

theorem unfoldGo_ne_nil : ∀ (ls : List Bytes) (acc cur : Bytes), unfoldGo acc cur ls ≠ []
  | [], _, _ => by simp [unfoldGo]
  | l :: ls, acc, cur => by
    cases hl : startsWs l
    · simp [unfoldGo, hl]
    · simp only [unfoldGo, hl, ↓reduceIte]
      exact unfoldGo_ne_nil ls _ _

theorem unfoldGo_length : ∀ (ls : List Bytes) (acc cur : Bytes),
    (unfoldGo acc cur ls).length ≤ ls.length + 1
  | [], _, _ => by simp [unfoldGo]
  | l :: ls, acc, cur => by
    cases hl : startsWs l
    · simp only [unfoldGo, hl, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := unfoldGo_length ls [] l
      omega
    · simp only [unfoldGo, hl, ↓reduceIte, List.length_cons]
      have := unfoldGo_length ls (acc ++ dropWsRight cur ++ [bSP]) (dropWsLeft l)
      omega

theorem unfoldLines_length (fls : List Bytes) : (unfoldLines fls).length ≤ fls.length := by
  cases fls with
  | nil => simp [unfoldLines]
  | cons f t =>
    have := unfoldGo_length t [] f
    simp only [List.length_cons]
    exact this

theorem cr_not_wsp : isWsp bCR = false := by decide

theorem tchar_not_wsp : ∀ y : Http1Spec.Byte, isTchar y = true → isWsp y = false := by decide

theorem cr_not_tchar : isTchar bCR = false := by decide

theorem cr_not_value : valueOctet bCR = false := by decide

theorem cr_not_colon : (bCR == bColon) = false := by decide

/-- A field line holds no CR and does not start with whitespace. -/
theorem parseFieldLine_plain {a : Bytes} {f : Field} (h : parseFieldLine a = some f) :
    a.contains bCR = false ∧ startsWs a = false := by
  obtain ⟨hn, hv, -⟩ := parseFieldLine_shape h
  unfold hasName at hn
  unfold afterColon at hv
  have hsplit := List.takeWhile_append_dropWhile (p := isTchar) (l := a)
  have htw := Http1Spec.Ref.takeWhile_all isTchar a
  cases hd : a.dropWhile isTchar with
  | nil =>
    rw [hd] at hn
    cases hn
  | cons x rest =>
    rw [hd] at hn hv hsplit
    simp only [List.drop_succ_cons, List.drop_zero] at hv
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
    obtain ⟨hx, hne⟩ := hn
    constructor
    · cases hc : a.contains bCR with
      | false => rfl
      | true =>
        have hm : bCR ∈ a := by simpa using hc
        rw [← hsplit] at hm
        rcases List.mem_append.mp hm with hm | hm
        · have := List.all_eq_true.mp htw _ hm
          rw [cr_not_tchar] at this
          cases this
        · rcases List.mem_cons.mp hm with hm | hm
          · rw [← hm] at hx
            exact absurd hx (by decide)
          · have := List.all_eq_true.mp hv _ hm
            rw [cr_not_value] at this
            cases this
    · cases ht : a.takeWhile isTchar with
      | nil => exact absurd ht hne
      | cons y ys =>
        rw [ht] at hsplit htw
        rw [← hsplit, List.cons_append, startsWs_cons]
        simp only [List.all_cons, Bool.and_eq_true] at htw
        exact tchar_not_wsp y htw.1

theorem each2_mem_left {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (e : Each2 r xs ys) : ∀ a ∈ xs, ∃ b, r a b := by
  induction e with
  | nil =>
    intro a ha
    cases ha
  | cons h1 _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h1⟩
    · exact ih a ha

/-- The section with obs-fold replaced by one SP is a section with no obs-fold
exactly when the spec's reading with obs-fold replaced accepts it. -/
theorem strict_unfold_iff (fls : List Bytes) (fs : List Field) :
    parseFieldsStrict (unfoldLines fls) = some fs ↔ parseFieldsFold fls = some fs := by
  rw [parseFieldsStrict_lines, parseFieldsFold_lines]
  constructor
  · rintro ⟨hall, hp⟩
    refine ⟨?_, ?_, hp⟩
    · intro l hl
      cases hc : l.contains bCR with
      | false => rfl
      | true =>
        have hm : bCR ∈ l := by simpa using hc
        obtain ⟨l', hl', hm'⟩ := unfoldLines_keeps cr_not_wsp hl hm
        have hc' : l'.contains bCR = true := by simpa using hm'
        rw [(hall l' hl').1] at hc'
        cases hc'
    · intro r hr
      cases fls with
      | nil => cases hr
      | cons f t =>
        have hrf : f = r := by simpa using hr
        subst hrf
        cases hw : startsWs f with
        | false => rfl
        | true =>
          have hne := unfoldGo_ne_nil t [] f
          cases hu : unfoldGo [] f t with
          | nil => exact absurd hu hne
          | cons h hs =>
            have hh := unfoldGo_head_ws t [] f (by rw [List.nil_append]; exact hw) h
              (by rw [hu]; rfl)
            have := (hall h (by show h ∈ unfoldGo [] f t; rw [hu]; exact List.mem_cons_self ..)).2
            rw [hh] at this
            cases this
  · rintro ⟨-, -, hp⟩
    refine ⟨fun l hl => ?_, hp⟩
    obtain ⟨f, hf⟩ := each2_mem_left ((parseFieldLines_iff _ _).mp hp) l hl
    exact parseFieldLine_plain hf

/-- The client's two steps against the spec's reading: the logical lines with
one SP for each obs-fold, read with no obs-fold allowed, are a section exactly
when the physical lines are one with obs-fold replaced. -/
theorem fold_exists_iff (ch : Choices) (hch : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) :
    (∃ fs, RecvFieldSection ch afterStart false (unfoldLines fls) fs) ↔
      ∃ fs, RecvFieldSection ch afterStart true fls fs := by
  constructor
  · rintro ⟨fs, h⟩
    rw [recvFieldSection_strict_iff ch hch, strict_unfold_iff] at h
    exact ⟨fs, parseFieldsFold_sound ch hch afterStart fls fs h⟩
  · rintro ⟨fs, h⟩
    obtain ⟨fs0, h0, -⟩ := parseFieldsFold_complete ch hch afterStart fls fs h
    exact ⟨fs0, (recvFieldSection_strict_iff ch hch afterStart _ fs0).mpr
      ((strict_unfold_iff fls fs0).mpr h0)⟩

/-! ## Octets -/

theorem seg_map (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) :
    seg l a b = ((l.take b).drop a).map (fun x : U8 => UInt8.ofNat x.val) := by
  rw [seg_eq l hab hb]
  simp [specBytes, List.map_drop]
  rfl

end Fold

open Fold in
/-- RFC 9112 5.2, 5, 2.2; RFC 9110 5.5: a user agent replaces each obs-fold
of a response's field section with one or more SP. Over the lines of a
section as the scanner leaves them (row `k` holds line `k` of `fls`, is
closed by CR, the next row starts after its CRLF, and is marked clean exactly
when every octet of the line is HTAB, SP, VCHAR or obs-text), `head::unfold`
then `head::field_section` over the rows it leaves find no bad line, no
whitespace before a colon and no line that starts with whitespace exactly
when `RecvFieldSection ch afterStart true` reads the lines as a field section,
for a recipient that refuses a bare CR, a line that starts with whitespace
right after the start-line, NUL and other control characters
(`StrictLines`). Then for any reading `fs` the spec allows, the rows record
the fields `fs0` of a reading the spec also allows, with the same names (the
spec lets each obs-fold become any number of SP; the code writes one). -/
theorem field_section_fold_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (afterStart : Bool) (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val < sec.val.length ∧
      sec.val[row.end.val]? = some 13#u8 ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hapart : ∀ k, k + 1 < count.val → ∃ row row', rows.val[k]? = some row ∧
      rows.val[k + 1]? = some row' ∧ row.end.val + 2 ≤ row'.start.val)
    (hbig : sec.val.length + 2 ≤ Usize.max) :
    ∃ (kept : Usize) (sec' : Slice U8) (rows' : Slice http1.lines.Row)
      (out : http1.head.Section) (rows'' : Slice http1.lines.Row),
      http1.head.unfold sec rows count = ok (kept, sec', rows') ∧
      http1.head.field_section sec' rows' kept = ok (out, rows'') ∧
      ((out.bad || out.ws_colon || out.continuation) = false ↔
        ∃ fs, RecvFieldSection ch afterStart true fls fs) ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart true fls fs →
        ∃ fs0 : List Field, RecvFieldSection ch afterStart true fls fs0 ∧
          fs0.map Field.name = fs.map Field.name ∧
          ∀ (k : Nat) (f : Field), fs0[k]? = some f →
          ∃ row : http1.lines.Row, rows''.val[k]? = some row ∧
            row.name_end.val ≤ row.value_start.val ∧ row.value_start.val ≤ row.value_end.val ∧
            f.name = ((sec'.val.take row.name_end.val).drop row.start.val).map
              (fun b : U8 => UInt8.ofNat b.val) ∧
            f.value = ((sec'.val.take row.value_end.val).drop row.value_start.val).map
              (fun b : U8 => UInt8.ofNat b.val) := by
  have hL : Http1Bridge.Unfold.Lines sec.val rows.val count.val fls := by
    have room : ∀ k, k < count.val → ∀ row, rows.val[k]? = some row →
        row.end.val + 2 ≤ Usize.max := by
      intro k hk row atRow
      obtain ⟨r, hr, _, inside, _⟩ := hrows k hk
      rw [atRow] at hr
      cases hr
      omega
    refine ⟨hlen, hn, ?_, hapart, room⟩
    intro k hk
    obtain ⟨r, hr, h1, h2, h3, h4, h5, h6⟩ := hrows k hk
    refine ⟨r, hr, h1, h2, h3, h4, ?_, ?_⟩
    · rw [seg_map _ h1 h2.le]
      exact h5
    · rw [seg_map _ h1 h2.le]
      exact h6
  obtain ⟨kept, sec', rows', hres, hbl, hkept, hdone, -, -, -⟩ :=
    Http1Bridge.Unfold.unfold_spec sec rows count fls hL
  have hkle : kept.val ≤ count.val := by
    rw [hkept, ← hn]
    exact unfoldLines_length fls
  have hlen' : kept.val ≤ rows'.val.length := by
    rcases Nat.eq_zero_or_pos kept.val with h0 | hpos
    · omega
    · obtain ⟨r, hr, -⟩ := hdone (kept.val - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp hr).1
      omega
  have hrows' : ∀ k, k < kept.val → ∃ row, rows'.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec'.val.length ∧
      (unfoldLines fls)[k]? = some (((sec'.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec'.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
    intro k hk
    obtain ⟨r, hr, h1, h2, -, h4, h5⟩ := hdone k hk
    refine ⟨r, hr, h1, h2, ?_, ?_⟩
    · rw [← seg_map _ h1 h2]
      exact h4
    · rw [← seg_map _ h1 h2]
      exact h5
  obtain ⟨out, rows'', hsec, hiff, hrec⟩ := field_section_recv sec' rows' kept ch hch afterStart
    (unfoldLines fls) hlen' (by omega) hkept.symm hrows'
  refine ⟨kept, sec', rows', out, rows'', hres, hsec, ?_, ?_⟩
  · rw [hiff, fold_exists_iff ch hch afterStart fls]
  · intro fs hfs
    obtain ⟨fs0, h0, hnames⟩ := parseFieldsFold_complete ch hch afterStart fls fs hfs
    refine ⟨fs0, parseFieldsFold_sound ch hch afterStart fls fs0 h0, hnames, ?_⟩
    exact hrec fs0 ((recvFieldSection_strict_iff ch hch afterStart _ fs0).mpr
      ((strict_unfold_iff fls fs0).mpr h0))

#print axioms field_section_fold_recv

end Http1Rfc
