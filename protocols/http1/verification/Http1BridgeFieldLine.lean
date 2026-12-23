import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeUri
import Http1Reference.FieldValue

/-! # Bridge: `field.rs`, field names and field lines

`field::known_name` and `field::field_line`, each proved equal to a reference
function over the octets of the line.

* `knownRef` names the fields the reader knows, by `ciEq` against the lower
  case names (RFC 9110 5.1).
* `lineShape` is what a line of a field section is (RFC 9112 5, 5.1, 5.2):
  a continuation when it starts with SP or HTAB (`startsWs`), a field line
  when the token before it (`takeWhile isTchar`) is non-empty and followed by
  ":", whitespace before the colon when RWS and ":" follow the token, and bad
  otherwise. A line the lines scanner marked unclean (`row.clean`) is no field
  line; a bare CR keeps a line from counting as whitespace before a colon.
* For a field line the row records the name, the token before the colon, and
  the value, `dropWsRight (dropWsLeft rest)` of what follows the colon
  (`fieldLine_parse` ties these to `parseFieldLine`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-! ## Known names -/

/-- The index of a known field name, compared without regard to case
(RFC 9110 5.1); zero for any other name. -/
def knownRef (n : Bytes) : U8 :=
  if ciEq n (str "host") then 1#u8
  else if ciEq n (str "content-length") then 2#u8
  else if ciEq n (str "transfer-encoding") then 3#u8
  else if ciEq n (str "connection") then 4#u8
  else if ciEq n (str "expect") then 5#u8
  else if ciEq n (str "upgrade") then 6#u8
  else if ciEq n (str "te") then 7#u8
  else 0#u8

theorem ciEq_length {a c : Bytes} (h : ciEq a c = true) : a.length = c.length := by
  unfold ciEq lowerBytes at h
  have := congrArg List.length (beq_iff_eq.mp h)
  simpa using this

theorem ciEq_lower (a c : Bytes) (hc : lowerBytes c = c) :
    ciEq a c = decide (lowerBytes a = c) := by
  unfold ciEq
  rw [hc]
  cases h : decide (lowerBytes a = c)
  · exact beq_false_of_ne (of_decide_eq_false h)
  · exact beq_iff_eq.mpr (of_decide_eq_true h)

theorem ciEq_ne_len {a c : Bytes} (h : a.length ≠ c.length) : ciEq a c = false := by
  cases hc : ciEq a c
  · rfl
  · exact absurd (ciEq_length hc) h

theorem lower_host : lowerBytes (str "host") = str "host" := by decide +kernel
theorem lower_cl : lowerBytes (str "content-length") = str "content-length" := by decide +kernel
theorem lower_te_long :
    lowerBytes (str "transfer-encoding") = str "transfer-encoding" := by decide +kernel
theorem lower_connection : lowerBytes (str "connection") = str "connection" := by decide +kernel
theorem lower_expect : lowerBytes (str "expect") = str "expect" := by decide +kernel
theorem lower_upgrade : lowerBytes (str "upgrade") = str "upgrade" := by decide +kernel
theorem lower_te : lowerBytes (str "te") = str "te" := by decide +kernel

theorem len_host : (str "host").length = 4 := by decide
theorem len_cl : (str "content-length").length = 14 := by decide
theorem len_te_long : (str "transfer-encoding").length = 17 := by decide
theorem len_connection : (str "connection").length = 10 := by decide
theorem len_expect : (str "expect").length = 6 := by decide
theorem len_upgrade : (str "upgrade").length = 7 := by decide
theorem len_te : (str "te").length = 2 := by decide

theorem sb_length (s : Slice U8) : (sb s).length = s.val.length := by
  simp [sb, specBytes]

theorem HOST_val : http1.field.HOST.val = 1 := by unfold http1.field.HOST; rfl
theorem CONTENT_LENGTH_val : http1.field.CONTENT_LENGTH.val = 2 := by unfold http1.field.CONTENT_LENGTH; rfl
theorem TRANSFER_ENCODING_val : http1.field.TRANSFER_ENCODING.val = 3 := by unfold http1.field.TRANSFER_ENCODING; rfl
theorem CONNECTION_val : http1.field.CONNECTION.val = 4 := by unfold http1.field.CONNECTION; rfl
theorem EXPECT_val : http1.field.EXPECT.val = 5 := by unfold http1.field.EXPECT; rfl
theorem UPGRADE_val : http1.field.UPGRADE.val = 6 := by unfold http1.field.UPGRADE; rfl
theorem TE_val : http1.field.TE.val = 7 := by unfold http1.field.TE; rfl

/-- `field::known_name`: the index of a known field name (`knownRef`). -/
theorem known_name_spec (nm : Slice U8) :
    http1.field.known_name nm = ok (knownRef (sb nm)) := by
  have hl : (sb nm).length = (Slice.len nm).val := by
    rw [sb_length]
    simp [Slice.len]
  have ne : ∀ (c : Bytes) (k : Nat), c.length = k → (sb nm).length ≠ k →
      ciEq (sb nm) c = false := fun c k hc h => ciEq_ne_len (by rw [hc]; exact h)
  unfold http1.field.known_name knownRef
  simp only [http1.field.TE, http1.field.HOST, http1.field.EXPECT, http1.field.UPGRADE,
    http1.field.CONNECTION, http1.field.CONTENT_LENGTH, http1.field.TRANSFER_ENCODING,
    http1.field.OTHER]
  split
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "te") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_te]
    rw [ne _ _ len_host (by rw [hl, h]; decide), ne _ _ len_cl (by rw [hl, h]; decide),
      ne _ _ len_te_long (by rw [hl, h]; decide),
      ne _ _ len_connection (by rw [hl, h]; decide),
      ne _ _ len_expect (by rw [hl, h]; decide),
      ne _ _ len_upgrade (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "te") <;> simp
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "host") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_host]
    rw [ne _ _ len_cl (by rw [hl, h]; decide),
      ne _ _ len_te_long (by rw [hl, h]; decide),
      ne _ _ len_connection (by rw [hl, h]; decide),
      ne _ _ len_expect (by rw [hl, h]; decide),
      ne _ _ len_upgrade (by rw [hl, h]; decide),
      ne _ _ len_te (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "host") <;> simp
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "expect") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_expect]
    rw [ne _ _ len_host (by rw [hl, h]; decide), ne _ _ len_cl (by rw [hl, h]; decide),
      ne _ _ len_te_long (by rw [hl, h]; decide),
      ne _ _ len_connection (by rw [hl, h]; decide),
      ne _ _ len_upgrade (by rw [hl, h]; decide),
      ne _ _ len_te (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "expect") <;> simp
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "upgrade") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_upgrade]
    rw [ne _ _ len_host (by rw [hl, h]; decide), ne _ _ len_cl (by rw [hl, h]; decide),
      ne _ _ len_te_long (by rw [hl, h]; decide),
      ne _ _ len_connection (by rw [hl, h]; decide),
      ne _ _ len_expect (by rw [hl, h]; decide),
      ne _ _ len_te (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "upgrade") <;> simp
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "connection") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_connection]
    rw [ne _ _ len_host (by rw [hl, h]; decide), ne _ _ len_cl (by rw [hl, h]; decide),
      ne _ _ len_te_long (by rw [hl, h]; decide),
      ne _ _ len_expect (by rw [hl, h]; decide),
      ne _ _ len_upgrade (by rw [hl, h]; decide),
      ne _ _ len_te (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "connection") <;> simp
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "content-length") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_cl]
    rw [ne _ _ len_host (by rw [hl, h]; decide),
      ne _ _ len_te_long (by rw [hl, h]; decide),
      ne _ _ len_connection (by rw [hl, h]; decide),
      ne _ _ len_expect (by rw [hl, h]; decide),
      ne _ _ len_upgrade (by rw [hl, h]; decide),
      ne _ _ len_te (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "content-length") <;> simp
  · rename_i h
    simp only [lift, same_spec, bind_ok]
    change (if decide (lowerBytes (sb nm) = str "transfer-encoding") = true then _ else _) = _
    rw [← ciEq_lower _ _ lower_te_long]
    rw [ne _ _ len_host (by rw [hl, h]; decide), ne _ _ len_cl (by rw [hl, h]; decide),
      ne _ _ len_connection (by rw [hl, h]; decide),
      ne _ _ len_expect (by rw [hl, h]; decide),
      ne _ _ len_upgrade (by rw [hl, h]; decide),
      ne _ _ len_te (by rw [hl, h]; decide)]
    cases ciEq (sb nm) (str "transfer-encoding") <;> simp
  · rename_i h2 h4 h6 h7 h10 h14 h17
    rw [ne _ _ len_host (by rw [hl]; exact h4),
      ne _ _ len_cl (by rw [hl]; exact h14),
      ne _ _ len_te_long (by rw [hl]; exact h17),
      ne _ _ len_connection (by rw [hl]; exact h10),
      ne _ _ len_expect (by rw [hl]; exact h6),
      ne _ _ len_upgrade (by rw [hl]; exact h7),
      ne _ _ len_te (by rw [hl]; exact h2)]
    simp

#print axioms known_name_spec

/-! ## Octets of a range -/

/-- The spec octets of `l[frm..stop]` (none when it is not a range). -/
abbrev seg (l : List U8) (frm stop : Nat) : Bytes := specBytes (range l frm stop)

theorem range_eq (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) :
    range l a b = (l.take b).drop a := by
  simp [range, hab, hb]

theorem seg_eq (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) :
    seg l a b = (specBytes (l.take b)).drop a := by
  rw [seg, range_eq l hab hb, specBytes_drop']

theorem seg_length (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) :
    (seg l a b).length = b - a := by
  rw [seg_eq l hab hb]
  simp [specBytes]
  omega

theorem seg_self (l : List U8) (a : Nat) : seg l a a = [] := by
  unfold seg range
  split
  · simp [specBytes]
  · rfl

theorem seg_drop (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) (k : Nat)
    (hk : a + k ≤ b) : (seg l a b).drop k = seg l (a + k) b := by
  rw [seg_eq l hab hb, seg_eq l hk hb, List.drop_drop]

theorem seg_take (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) (k : Nat)
    (hk : a + k ≤ b) : (seg l a b).take k = seg l a (a + k) := by
  rw [seg_eq l hab hb, seg_eq l (by omega) (by omega)]
  simp only [specBytes, ← List.map_drop, ← List.map_take, List.take_drop]
  congr 2
  rw [List.take_take]
  congr 1
  omega

theorem seg_cons (l : List U8) {a b : Nat} (hab : a < b) (hb : b ≤ l.length) :
    seg l a b = specByte (l[a]'(by omega)) :: seg l (a + 1) b := by
  rw [seg_eq l hab.le hb, seg_eq l hab hb]
  have hlt : a < (specBytes (l.take b)).length := by simp [specBytes]; omega
  rw [List.drop_eq_getElem_cons hlt]
  simp [specBytes]

theorem seg_snoc (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b < l.length) :
    seg l a (b + 1) = seg l a b ++ [specByte (l[b]'hb)] := by
  rw [seg_eq l (by omega) (by omega), seg_eq l hab hb.le]
  rw [List.take_add_one, List.getElem?_eq_getElem hb]
  simp only [specBytes, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
  rw [List.drop_append_of_le_length (by simp; omega)]

theorem seg_getElem? (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) (j : Nat) :
    (seg l a b)[j]? = (specBytes (l.take b))[a + j]? := by
  rw [seg_eq l hab hb, List.getElem?_drop]

theorem seg_take_self (l : List U8) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ l.length) : seg (l.take c) a b = seg l a b := by
  unfold seg range
  have hc' : (l.take c).length = c := by simp; omega
  simp only [hc']
  rw [if_t ⟨hab, hbc⟩, if_t ⟨hab, by omega⟩, List.take_take]
  congr 3
  omega

/-! ## Reading positions -/

/-- `at16` compared with an octet is the spec octet at that position. -/
theorem at16_eq_iff (l : List U8) (i : Nat) (k : U8) :
    at16 l i = UScalar.cast .U16 k ↔ (specBytes l)[i]? = some (specByte k) := by
  unfold at16
  simp only [specBytes, List.getElem?_map]
  cases h : l[i]? with
  | none =>
    simp only [Option.map_none, reduceCtorEq, iff_false]
    exact fun e => cast16_ne_256 k e.symm
  | some b =>
    simp only [Option.map_some, Option.some.injEq]
    rw [cast16_eq_iff, Http1ChunkLine.specByte_eq_iff]

theorem tchar_count (l : List U8) :
    cnt (fun b => isTchar (specByte b)) l = ((specBytes l).takeWhile isTchar).length :=
  cnt_specBytes isTchar l

theorem ws_count (l : List U8) :
    cnt wsByte l = ((specBytes l).takeWhile isWsp).length :=
  cnt_specBytes isWsp l

theorem takeWhile_length_le (p : Http1Spec.Byte → Bool) (s : Bytes) : (s.takeWhile p).length ≤ s.length :=
  List.IsPrefix.length_le (List.takeWhile_prefix p)

theorem dropWhile_eq_drop (p : Http1Spec.Byte → Bool) (s : Bytes) :
    s.dropWhile p = s.drop (s.takeWhile p).length := by
  induction s with
  | nil => rfl
  | cons x t ih =>
    simp only [List.dropWhile_cons, List.takeWhile_cons]
    cases p x
    · simp
    · simp [ih]

theorem dropWsRight_length (s : Bytes) : (dropWsRight s).length ≤ s.length := by
  unfold dropWsRight
  rw [List.length_reverse]
  have := (List.dropWhile_suffix (p := isWsp) (l := s.reverse)).length_le
  simpa using this

theorem take_takeWhile (p : Http1Spec.Byte → Bool) (s : Bytes) :
    s.take (s.takeWhile p).length = s.takeWhile p := by
  induction s with
  | nil => rfl
  | cons x t ih =>
    simp only [List.takeWhile_cons]
    cases p x
    · simp
    · simp [ih]

theorem getElem?_takeWhile_length (p : Http1Spec.Byte → Bool) (s : Bytes) :
    s[(s.takeWhile p).length]? = (s.dropWhile p).head? := by
  rw [dropWhile_eq_drop, List.head?_drop]

/-- `trimEnd` is the end of the range without its trailing whitespace. -/
theorem trimEnd_eq' (l : List U8) (a : Nat) :
    ∀ (d : Nat), a + d ≤ l.length →
      trimEnd l a (a + d) = a + (dropWsRight (seg l a (a + d))).length := by
  intro d
  induction d with
  | zero =>
    intro hl
    rw [Nat.add_zero, seg_self]
    simp only [dropWsRight, List.reverse_nil, List.dropWhile_nil, List.length_nil, Nat.add_zero]
    cases a with
    | zero => rfl
    | succ a => simp [trimEnd]
  | succ d ih =>
    intro hl
    have hlt : a + d < l.length := by omega
    rw [show a + (d + 1) = (a + d) + 1 by omega, trimEnd, seg_snoc l (by omega) hlt]
    have hdr : ∀ (x : Bytes) (y : Http1Spec.Byte), dropWsRight (x ++ [y]) =
        if isWsp y then dropWsRight x else x ++ [y] := by
      intro x y
      unfold dropWsRight
      rw [List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.dropWhile_cons]
      cases isWsp y <;> simp
    rw [hdr]
    by_cases hw : wsByte (l[a + d]'hlt) = true
    · have hw' : isWsp (specByte (l[a + d]'hlt)) = true := hw
      rw [if_t (show a < a + d + 1 ∧ wsAt l (a + d) = true from ⟨by omega, by
        rw [wsAt_lt l _ hlt]; exact hw⟩)]
      rw [if_t hw', ih (by omega)]
    · have hw' : isWsp (specByte (l[a + d]'hlt)) = false := by simpa [wsByte] using hw
      rw [if_f (show ¬ (a < a + d + 1 ∧ wsAt l (a + d) = true) from fun h => hw (by
        rw [wsAt_lt l _ hlt] at h; exact h.2)), hw']
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
        List.length_nil]
      rw [seg_length l (by omega) (by omega)]
      omega

theorem trimEnd_eq (l : List U8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.length) :
    trimEnd l a b = a + (dropWsRight (seg l a b)).length := by
  have := trimEnd_eq' l a (b - a) (by omega)
  rwa [show a + (b - a) = b by omega] at this

theorem cast_usize_u32 (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  omega

theorem cast_u32_usize (x : Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x : U32).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

/-! ## Field lines -/

/-- What a line of a field section is (RFC 9112 5, 5.1, 5.2; RFC 9110 5.1). -/
def lineShape (clean bareCr : Bool) (L : Bytes) : http1.field.Shape :=
  if startsWs L then .Continuation
  else if (L.takeWhile isTchar).isEmpty then .Bad
  else
    match L.dropWhile isTchar with
    | [] => .Bad
    | x :: r =>
      if x == bColon then (if clean then .Field else .Bad)
      else if !bareCr && isWsp x && (((x :: r).dropWhile isWsp).head? == some bColon) then
        .WsBeforeColon
      else .Bad

/-- The value of a field line, after the colon: without its leading and trailing
whitespace (RFC 9112 5). -/
def lineValue (L : Bytes) : Bytes := dropWsRight (dropWsLeft ((L.dropWhile isTchar).drop 1))

/-- On a field line, the reference parse is the name and value `field_line`
records, when the value is a field-value (RFC 9110 5.5). -/
theorem lineShape_parse {clean bareCr : Bool} {L : Bytes}
    (h : lineShape clean bareCr L = .Field) :
    parseFieldLine L = if fieldValueB (lineValue L) then some ⟨L.takeWhile isTchar, lineValue L⟩
      else none := by
  unfold lineShape at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i _ hne
  unfold parseFieldLine lineValue
  split at h
  · cases h
  rename_i x r hd
  simp only [hd]
  split at h
  · rename_i hx
    simp only [hx, Bool.true_and, hne, Bool.not_false, ↓reduceIte, List.drop_succ_cons,
      List.drop_zero]
  · split at h <;> cases h

/-- A row with the positions of a field line's name and value recorded. -/
def recorded (row : http1.lines.Row) (ne vs ve : U32) (kn : U8) : http1.lines.Row :=
  { row with name_end := ne, value_start := vs, value_end := ve, known := kn }

/-- `field::field_line`: the shape of the line `section[row.start..row.end]`
(`lineShape`); on a field line, the row records where the name ends, where
the value starts and ends (`lineValue`), and which known field the name is
(`knownRef`). -/
theorem field_line_spec (sec : Slice U8) (row : http1.lines.Row)
    (hse : row.start.val ≤ row.end.val) (he : row.end.val ≤ sec.val.length) :
    let L := seg sec.val row.start.val row.end.val
    let k := (L.takeWhile isTchar).length
    let w := (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length
    ∃ row', http1.field.field_line sec row = ok (lineShape row.clean row.bare_cr L, row') ∧
      (lineShape row.clean row.bare_cr L ≠ .Field → row' = row) ∧
      (lineShape row.clean row.bare_cr L = .Field →
        ∃ ne vs ve : U32, row' = recorded row ne vs ve (knownRef (L.takeWhile isTchar)) ∧
          ne.val = row.start.val + k ∧ vs.val = row.start.val + k + 1 + w ∧
          ve.val = vs.val + (lineValue L).length) := by
  intro L k w
  have hS := cast_usize_u32 row.start
  have hE := cast_usize_u32 row.end
  have e32 : row.end.val < 2 ^ 32 := by scalar_tac
  have hmax : sec.val.length ≤ Usize.max := by scalar_tac
  have hL : L = (specBytes (sec.val.take row.end.val)).drop row.start.val := seg_eq sec.val hse he
  have hLlen : L.length = row.end.val - row.start.val := seg_length sec.val hse he
  have hM : ∀ j, (specBytes (sec.val.take row.end.val))[row.start.val + j]? = L[j]? :=
    fun j => by rw [hL, List.getElem?_drop]
  have hk : k ≤ L.length := takeWhile_length_le _ _
  unfold http1.field.field_line
  simp only [lift, bind_ok]
  obtain ⟨line, hline, hlv⟩ := part_spec sec 0#usize (UScalar.cast .Usize row.end)
  have hlv' : line.val = sec.val.take row.end.val := by
    rw [hlv, hE]
    simp [range, he]
  rw [hline, bind_ok, at_eq line, bind_ok]
  generalize (UScalar.cast .Usize row.start : Usize) = S at hS
  generalize (UScalar.cast .Usize row.end : Usize) = E at hE
  -- The first octet.
  have hfirst : ∀ c : U8, at16 line.val S.val = UScalar.cast .U16 c ↔ L.head? = some (specByte c) := by
    intro c
    rw [at16_eq_iff, hlv', hS, ← Nat.add_zero row.start.val, hM 0, List.head?_eq_getElem?]
  have hsp : specByte 32#u8 = bSP := by decide
  have htab : specByte 9#u8 = bHTAB := by decide
  have hcol : specByte 58#u8 = bColon := by decide
  by_cases hws : startsWs L = true
  · have hc : (decide (at16 line.val S.val = UScalar.cast .U16 32#u8) ||
        decide (at16 line.val S.val = UScalar.cast .U16 9#u8)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hfirst, hsp, htab]
      revert hws
      cases L with
      | nil => simp [startsWs]
      | cons x r => simp [startsWs, isWsp]
    rw [if_t hc]
    have hshape : lineShape row.clean row.bare_cr L = .Continuation := by
      simp [lineShape, hws]
    rw [hshape]
    exact ⟨row, rfl, fun _ => rfl, fun h => by cases h⟩
  have hc : (decide (at16 line.val S.val = UScalar.cast .U16 32#u8) ||
      decide (at16 line.val S.val = UScalar.cast .U16 9#u8)) = false := by
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq, hfirst, hsp, htab]
    revert hws
    cases L with
    | nil => simp [startsWs]
    | cons x r => simp [startsWs, isWsp]
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- The name.
  obtain ⟨tl, htl, htlv⟩ := tail_spec line S
  rw [htl, bind_ok]
  obtain ⟨n, hn, hnv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass
    (fun b => isTchar (specByte b)) Http1ChunkLine.token_spec tl
  rw [hn, bind_ok]
  have hnk : n.val = k := by
    rw [hnv, htlv, tchar_count, hlv', hS, ← specBytes_drop', ← hL]
  have hNE : (core.num.Usize.wrapping_add S n).val = row.start.val + k := by
    rw [wadd_val _ _ (by rw [hS, hnk]; omega), hS, hnk]
  generalize core.num.Usize.wrapping_add S n = NE at hNE
  have hDrop : L.dropWhile isTchar = L.drop k := dropWhile_eq_drop _ _
  by_cases hk0 : k = 0
  · have hNS : NE = S := UScalar.eq_of_val_eq (by rw [hNE, hS, hk0]; rfl)
    rw [if_t hNS]
    have hem : (L.takeWhile isTchar).isEmpty = true := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
      exact hk0
    have hshape : lineShape row.clean row.bare_cr L = .Bad := by
      simp only [lineShape, hws, hem, Bool.false_eq_true, ↓reduceIte]
    rw [hshape]
    exact ⟨row, rfl, fun _ => rfl, fun h => by cases h⟩
  have hNS : ¬ NE = S := fun h => hk0 (by
    have := congrArg UScalar.val h
    rw [hNE, hS] at this
    omega)
  rw [if_f hNS, at_eq line NE, bind_ok]
  have hem : (L.takeWhile isTchar).isEmpty = false := by
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]
    exact hk0
  have hD : ∀ (j : Nat) (c : U8), at16 line.val (row.start.val + k + j) = UScalar.cast .U16 c ↔
      (L.drop k)[j]? = some (specByte c) := by
    intro j c
    rw [at16_eq_iff, hlv', Nat.add_assoc, hM, List.getElem?_drop]
  by_cases hcolon : (L.drop k).head? = some bColon
  · -- A field line.
    have heq : at16 line.val NE.val = UScalar.cast .U16 58#u8 := by
      rw [hNE, ← Nat.add_zero (row.start.val + k), hD 0, hcol, ← List.head?_eq_getElem?]
      exact hcolon
    rw [heq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x, r, hxr⟩ : ∃ x r, L.drop k = x :: r := by
      cases h : L.drop k with
      | nil => rw [h] at hcolon; cases hcolon
      | cons x r => exact ⟨x, r, rfl⟩
    have hx : x = bColon := by rw [hxr] at hcolon; simpa using hcolon
    have hkL : k < L.length := by
      have := congrArg List.length hxr
      simp at this
      omega
    by_cases hclean : row.clean = true
    · have hshape : lineShape row.clean row.bare_cr L = .Field := by
        simp only [lineShape, hws, hem, Bool.false_eq_true, ↓reduceIte, hDrop, hxr, hx,
          beq_self_eq_true, hclean]
      rw [hshape, if_t hclean]
      have hV : (core.num.Usize.wrapping_add NE 1#usize).val = row.start.val + k + 1 := by
        rw [wadd_val _ _ (by rw [hNE]; simp; omega), hNE]
        rfl
      generalize core.num.Usize.wrapping_add NE 1#usize = V at hV
      obtain ⟨i4, hi4, hi4v⟩ := spaces_spec line V
      rw [hi4, bind_ok]
      have hrest : (L.dropWhile isTchar).drop 1 = L.drop (k + 1) := by
        rw [hDrop, List.drop_drop, Nat.add_comm]
      have hw4 : i4.val = w := by
        rw [hi4v, ws_count, hlv', hV, ← specBytes_drop', show w =
          (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length from rfl, hrest, hL,
          List.drop_drop]
        congr 3
      have hwL : k + 1 + w ≤ L.length := by
        have := takeWhile_length_le isWsp (L.drop (k + 1))
        rw [List.length_drop] at this
        have hw' : w = ((L.drop (k + 1)).takeWhile isWsp).length := by
          show (((L.dropWhile isTchar).drop 1).takeWhile isWsp).length = _
          rw [hrest]
        omega
      have hVS : (core.num.Usize.wrapping_add V i4).val = row.start.val + k + 1 + w := by
        rw [wadd_val _ _ (by rw [hV, hw4]; omega), hV, hw4]
      generalize core.num.Usize.wrapping_add V i4 = VS at hVS
      obtain ⟨i7, hi7, hi7v⟩ := trimmed_spec line VS E
      rw [hi7, bind_ok]
      have hseg : seg line.val VS.val E.val = L.drop (k + 1 + w) := by
        rw [hlv', hVS, hE, seg_take_self sec.val (by omega) (le_refl _) he,
          seg_eq sec.val (by omega) he, hL, List.drop_drop]
        congr 1
        omega
      have hvalue : lineValue L = dropWsRight (L.drop (k + 1 + w)) := by
        unfold lineValue dropWsLeft
        rw [hrest, dropWhile_eq_drop, List.drop_drop]
        congr 3
        rw [← hrest]
      have hve : i7.val = row.start.val + k + 1 + w + (lineValue L).length := by
        rw [hi7v, trimEnd_eq line.val (a := VS.val) (b := E.val)
          (by rw [hVS, hE]; omega) (by rw [hE, hlv']; simp; omega), hseg, hvalue, hVS]
      obtain ⟨s1, hs1, hs1v⟩ := part_spec line S NE
      rw [hs1, bind_ok, known_name_spec, bind_ok]
      have hname : sb s1 = L.takeWhile isTchar := by
        rw [sb, hs1v]
        show seg line.val S.val NE.val = _
        rw [hlv', hS, hNE, seg_take_self sec.val (by omega) (by omega) he]
        rw [← seg_take sec.val hse he k (by omega)]
        exact take_takeWhile isTchar L
      rw [hname]
      refine ⟨_, rfl, fun h => absurd rfl h, fun _ => ⟨_, _, _, rfl, ?_, ?_, ?_⟩⟩
      · rw [cast_u32_usize _ (by rw [hNE]; omega), hNE]
      · rw [cast_u32_usize _ (by rw [hVS]; omega), hVS]
      · have hvl : (lineValue L).length ≤ L.length - (k + 1 + w) := by
          rw [hvalue]
          have := dropWsRight_length (L.drop (k + 1 + w))
          rw [List.length_drop] at this
          exact this
        rw [cast_u32_usize _ (by rw [hve]; omega),
          cast_u32_usize _ (by rw [hVS]; omega), hve, hVS]
    · have hshape : lineShape row.clean row.bare_cr L = .Bad := by
        simp only [lineShape, hws, hem, Bool.false_eq_true, ↓reduceIte, hDrop, hxr, hx,
          beq_self_eq_true, hclean]
      rw [hshape, if_f hclean]
      exact ⟨row, rfl, fun _ => rfl, fun h => by cases h⟩
  · -- Not a colon after the name.
    have hne : at16 line.val NE.val ≠ UScalar.cast .U16 58#u8 := by
      intro h
      rw [hNE, ← Nat.add_zero (row.start.val + k), hD 0, hcol, ← List.head?_eq_getElem?] at h
      exact hcolon h
    rw [show (at16 line.val NE.val != UScalar.cast .U16 58#u8) = true from bne_iff_ne.mpr hne]
    simp only [↓reduceIte]
    obtain ⟨m, hm, hmv⟩ := spaces_spec line NE
    rw [hm, bind_ok]
    have hmw : m.val = ((L.drop k).takeWhile isWsp).length := by
      rw [hmv, ws_count, hlv', hNE, ← specBytes_drop', hL, List.drop_drop]
    have hmL : k + m.val ≤ L.length := by
      have := takeWhile_length_le isWsp (L.drop k)
      rw [List.length_drop] at this
      omega
    have hC : (core.num.Usize.wrapping_add NE m).val = row.start.val + k + m.val := by
      rw [wadd_val _ _ (by rw [hNE]; omega), hNE]
    generalize core.num.Usize.wrapping_add NE m = C at hC
    rw [at_eq line C, bind_ok]
    have hcond : (C != NE && decide (at16 line.val C.val = UScalar.cast .U16 58#u8) &&
        decide ¬row.bare_cr = true) =
        (m.val != 0 && (((L.drop k).dropWhile isWsp).head? == some bColon) && !row.bare_cr) := by
      have h1 : (C != NE) = (m.val != 0) := by
        cases h : (m.val != 0)
        · have : m.val = 0 := by simpa using h
          have hCN : C = NE := UScalar.eq_of_val_eq (by rw [hC, hNE, this]; rfl)
          simp [hCN]
        · have : m.val ≠ 0 := by simpa using h
          have hCN : C ≠ NE := fun e => this (by
            have := congrArg UScalar.val e
            rw [hC, hNE] at this
            omega)
          simpa using hCN
      have h2 : decide (at16 line.val C.val = UScalar.cast .U16 58#u8) =
          (((L.drop k).dropWhile isWsp).head? == some bColon) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, hC, hD m.val 58#u8, hcol, dropWhile_eq_drop,
          List.head?_drop, ← hmw]
        cases (L.drop k)[m.val]? <;> simp
      rw [h1, h2]
      cases row.bare_cr <;> simp
    rw [hcond]
    have hshape : lineShape row.clean row.bare_cr L =
        if (m.val != 0 && (((L.drop k).dropWhile isWsp).head? == some bColon) &&
          !row.bare_cr) = true then .WsBeforeColon else .Bad := by
      simp only [lineShape, hws, hem, Bool.false_eq_true, ↓reduceIte, hDrop]
      cases h : L.drop k with
      | nil =>
        rw [h] at hmw
        simp [hmw]
      | cons x r =>
        rw [h] at hmw hcolon
        have hx : (x == bColon) = false := by simpa using hcolon
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        have hmx : (m.val != 0) = isWsp x := by
          rw [hmw]
          simp only [List.takeWhile_cons]
          cases isWsp x <;> simp
        rw [hmx]
        cases row.bare_cr <;> cases isWsp x <;> simp [Bool.and_comm]
    rw [hshape]
    split
    · exact ⟨row, rfl, fun _ => rfl, fun h => by cases h⟩
    · exact ⟨row, rfl, fun _ => rfl, fun h => by cases h⟩

#print axioms field_line_spec
#print axioms lineShape_parse

end Http1Bridge.Field
