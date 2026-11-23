import Http1RfcHeadFields
import Http1RfcSendBody

/-! # The head the encoder sends: its framing fields

`Encoder::head` checks a head as the decoder reads one: `head::written_section`
chains the rows `field` wrote, one per field line, as `head::field_section`
chains the rows of a received head (`written_section_spec`), and
`encoder::framed_as` frames the body from them with `head::framing`, the
Transfer-Encoding list read as a sender writes it. Put together with the rows
`field` writes, the body kind a head is accepted with is the spec's framing of
the fields as written: under chunked, the combined Transfer-Encoding is a
`SenderTransferEncoding` whose final coding is chunked; under a known length,
no Transfer-Encoding; for a body that runs to the close, either no
Transfer-Encoding or one whose final coding is not chunked. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec
open Http1Bridge.Head (SectionIs RowsAre group InField plusOne wordAt isField isBad isWsColon
  isCont foldIn nextAfter)

set_option autoImplicit false

namespace Http1Rfc.SendHead

open Http1Bridge (overwrite)

/-! ## `written_section` -/

/-- The rows as they are: what `written_section` chains. -/
def rowsOf (rows : Slice http1.lines.Row) (k : Nat) : http1.lines.Row :=
  rows.val[k]?.getD http1.lines.Row.EMPTY

/-- Every row is a field line. -/
def fieldShape : Nat → http1.field.Shape := fun _ => .Field

theorem any_false (n : Nat) (f : Nat → Bool) (hf : ∀ k, f k = false) :
    (List.range n).any f = false := by
  simp [hf]

theorem row_eq (rows : Slice http1.lines.Row) (i : Usize) :
    http1.lines.row rows i = ok (rows.val[i.val]?.getD http1.lines.Row.EMPTY) := by
  unfold http1.lines.row
  simp only [core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases rows.val[i.val]? <;> rfl

theorem any_const_false (l : List Nat) : (l.any fun _ => false) = false := by
  induction l <;> simp [*]

theorem foldIn_field (n : Nat) : foldIn fieldShape n = false := by
  simp [foldIn, fieldShape, isCont]

/-- The loop of `written_section`, from line `i` with the first `i` chained. -/
theorem written_section_loop_spec (rows0 : Slice http1.lines.Row) (count : Usize)
    (hlen : count.val ≤ rows0.val.length) (hsmall : count.val < 2 ^ 32)
    (hbare : ∀ k, k < count.val → (rowsOf rows0 k).bare_cr = false) :
    ∀ (i : Usize) (out : http1.head.Section) (rows : Slice http1.lines.Row),
      i.val ≤ count.val → SectionIs fieldShape (rowsOf rows0) i.val out →
      RowsAre rows0 rows fieldShape (rowsOf rows0) i.val →
      ∃ out' rows', http1.head.written_section_loop rows count out i = ok (out', rows') ∧
        SectionIs fieldShape (rowsOf rows0) count.val out' ∧
        RowsAre rows0 rows' fieldShape (rowsOf rows0) count.val := by
  intro i out rows hi hs hr
  generalize hd : count.val - i.val = d
  induction d generalizing i out rows with
  | zero =>
    have he : i.val = count.val := by omega
    refine ⟨out, rows, ?_, ?_, ?_⟩
    · rw [http1.head.written_section_loop]
      simp only [UScalar.lt_equiv, show ¬ i.val < count.val from by omega, ↓reduceIte]
    · simpa only [he] using hs
    · simpa only [he] using hr
  | succ d ih =>
    have hlt : i.val < count.val := by omega
    have hrowlen : i.val < rows.val.length := by rw [hr.length]; omega
    let ni := core.num.Usize.wrapping_add i 1#usize
    have hni : ni.val = i.val + 1 := by
      dsimp only [ni]
      apply Http1Bridge.wadd_val
      have hc : count.val ≤ Usize.max := by scalar_tac
      change i.val + 1 ≤ Usize.max
      omega
    let number := UScalar.cast .U32 ni
    have hnumber : number.val = i.val + 1 := by
      dsimp only [number]
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
        simp only [UScalarTy.numBits]
        rw [hni]
        omega), hni]
    let next := UScalar.cast .Usize number
    have hnext : next.val = i.val + 1 := by
      dsimp only [next]
      rw [Http1Bridge.Head.cast32, hnumber]
    -- the row read is the row as written
    have hrow : http1.lines.row rows i = ok (rowsOf rows0 i.val) := by
      rw [row_eq]
      have hrest := hr.rest i.val (by omega)
      unfold rowsOf
      rw [hrest]
    let known := UScalar.cast .Usize (rowsOf rows0 i.val).known
    have hknown : known.val = (rowsOf rows0 i.val).known.val := by
      dsimp only [known]
      apply UScalar.cast_val_mod_pow_greater_numBits_eq
      simp only [UScalarTy.numBits]
      cases System.Platform.numBits_eq <;> omega
    obtain ⟨out3, rows3, hlink, hb, hwc, hc, hl, hf, hcr, hz, hnz⟩ :=
      Http1Bridge.Head.link_spec out rows known number
    have ht := Http1Bridge.Head.section_tables_link fieldShape (rowsOf rows0) i.val out out3 known
      number hs rfl hknown hnumber
      (fun h => by
        obtain ⟨h1, h2, h3, _⟩ := hz h
        exact ⟨congrArg Std.Array.val h1, congrArg Std.Array.val h2, congrArg Std.Array.val h3⟩)
      (fun h => by
        obtain ⟨h1, h2, h3, _⟩ := hnz h
        exact ⟨h1, h2, h3⟩)
    have hform := Http1Bridge.Head.link_rows_form fieldShape (rowsOf rows0) i.val out rows rows3
      known number hs rfl hknown (fun h => (hz h).2.2.2) (fun h => (hnz h).2.2.2)
    -- the row read is left as it is: the row linked is an earlier one
    have hself : rows3.val.set i.val (rowsOf rows0 i.val) = rows3.val := by
      have hget : rows3.val[i.val]? = some (rowsOf rows0 i.val) := by
        rw [hform]
        have hrest := hr.rest i.val (by omega)
        split
        · unfold rowsOf
          rw [hrest]
          simp [List.getElem?_eq_getElem (show i.val < rows0.val.length by omega)]
        · rename_i m hm
          have hmi : m < i.val := by
            simp only [fieldShape, isField, ↓reduceIte] at hm
            have := List.mem_of_mem_getLast? (by simp [hm] : m ∈ (group fieldShape (rowsOf rows0)
              (rowsOf rows0 i.val).known.val i.val).getLast?)
            exact ((Http1Bridge.Head.group_mem _ _ _ _ m).mp this).1
          rw [List.getElem?_set_ne (by omega)]
          unfold rowsOf
          rw [hrest]
          simp [List.getElem?_eq_getElem (show i.val < rows0.val.length by omega)]
      apply List.ext_getElem?
      intro k
      by_cases hk : k = i.val
      · subst hk
        rw [List.getElem?_set_self (by
          have := (List.getElem?_eq_some_iff.mp hget).1
          omega), hget]
      · rw [List.getElem?_set_ne (Ne.symm hk)]
    have hrs := Http1Bridge.Head.rows_advance rows0 rows rows3 rows3 fieldShape (rowsOf rows0) i.val
      number hr hrowlen hnumber hform hself.symm
    have hs1 : SectionIs fieldShape (rowsOf rows0) (i.val + 1) out3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ht.1, ht.2.1, ht.2.2⟩
      · rw [hb, hs.bad]
        simp only [fieldShape, isBad, any_const_false]
      · rw [hwc, hs.ws_colon]
        simp only [fieldShape, isWsColon, any_const_false]
      · rw [hc, hs.continuation]
        simp only [fieldShape, isCont, any_const_false]
      · rw [hl, hs.leading]
        simp [fieldShape, isCont]
      · rw [hf, hs.fold, foldIn_field, foldIn_field]
      · have hall : ∀ n, n ≤ count.val →
            ((List.range n).any fun k => (rowsOf rows0 k).bare_cr) = false := by
          intro n hn
          rw [List.any_eq_false]
          intro k hk
          simp only [List.mem_range] at hk
          simp [hbare k (by omega)]
        rw [hcr, hs.bare_cr, hall _ (by omega), hall _ (by omega)]
    obtain ⟨out', rows', hrec, hspec, hrows⟩ :=
      ih next out3 rows3 (by rw [hnext]; omega) (by simpa only [hnext] using hs1)
        (by simpa only [hnext] using hrs) (by rw [hnext]; omega)
    refine ⟨out', rows', ?_, hspec, hrows⟩
    rw [http1.head.written_section_loop]
    simp only [UScalar.lt_equiv, hlt, ↓reduceIte, lift, bind_ok, hrow]
    rw [show UScalar.cast .Usize (rowsOf rows0 i.val).known = known from rfl, hlink]
    simp only [bind_ok]
    exact hrec

/-- `written_section`: the first `count` rows chained by known field, each
row as it is. -/
theorem written_section_spec (rows : Slice http1.lines.Row) (count : Usize)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hbare : ∀ k, k < count.val → (rowsOf rows k).bare_cr = false) :
    ∃ out rows', http1.head.written_section rows count = ok (out, rows') ∧
      SectionIs fieldShape (rowsOf rows) count.val out ∧
      RowsAre rows rows' fieldShape (rowsOf rows) count.val := by
  unfold http1.head.written_section
  apply written_section_loop_spec rows count hlen hsmall hbare 0#usize _ rows
  · simp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [http1.head.Section.EMPTY]
    · simp [http1.head.Section.EMPTY]
    · simp [http1.head.Section.EMPTY]
    · simp [http1.head.Section.EMPTY]
    · simp [http1.head.Section.EMPTY, foldIn]
    · simp [http1.head.Section.EMPTY]
    all_goals
      intro j hj
      simp only [wordAt, http1.head.Section.EMPTY, Std.Array.repeat_val, List.getElem?_replicate]
      split <;> rfl
  · refine ⟨rfl, ?_, ?_⟩
    · intro k hk
      simp at hk
    · intro k hk
      rfl

#print axioms written_section_spec

/-! ## The head as `field` writes it -/

variable {K : Type} {LINES : Usize}

theorem cast32_small (a : Usize) (h : a.val < 4294967296) : (UScalar.cast .U32 a : U32).val = a.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using h)

theorem range_prefix (A B : List U8) (a b : Nat) (hab : a ≤ b) (hb : b ≤ A.length) :
    Http1Bridge.range (A ++ B) a b = Http1Bridge.range A a b := by
  unfold Http1Bridge.range
  rw [if_t ⟨hab, by simp; omega⟩, if_t ⟨hab, hb⟩, List.take_append_of_le_length hb]

theorem range_mid (A M B : List U8) :
    Http1Bridge.range (A ++ M ++ B) A.length (A.length + M.length) = M := by
  unfold Http1Bridge.range
  rw [if_t ⟨by omega, by simp⟩, List.take_left' (by simp), List.drop_left' rfl]

/-- The encoder in a head whose field lines `fs` were written by `field` into
`out` (the room the start-line and the lines are written in): each row holds
the line's known field, no link yet, and where its name and its value are,
and they are there in the room. -/
structure Written (e : http1.encoder.Encoder K LINES) (out : Slice U8) (fs : List Field) :
    Prop where
  st : e.state = .Head
  cnt : e.count.val = fs.length
  tbl : fs.length ≤ LINES.val
  fit : e.filled.val ≤ out.val.length
  lines : fs.length ≤ e.filled.val
  small : fs.length < 4294967296
  sum : (fs.map (fun f => f.value.length + 1)).sum ≤ e.filled.val
  rows : ∀ k (h : k < fs.length),
    (rowsOf (Std.Array.to_slice e.rows) k).known = Http1Bridge.Field.knownRef fs[k].name ∧
    (rowsOf (Std.Array.to_slice e.rows) k).next.val = 0 ∧
    (rowsOf (Std.Array.to_slice e.rows) k).bare_cr = false ∧
    (rowsOf (Std.Array.to_slice e.rows) k).value_start.val ≤
      (rowsOf (Std.Array.to_slice e.rows) k).value_end.val ∧
    (rowsOf (Std.Array.to_slice e.rows) k).value_end.val ≤ e.filled.val ∧
    Http1Bridge.Field.seg (out.val.take e.filled.val)
      (rowsOf (Std.Array.to_slice e.rows) k).value_start.val
      (rowsOf (Std.Array.to_slice e.rows) k).value_end.val = fs[k].value ∧
    (rowsOf (Std.Array.to_slice e.rows) k).start.val ≤
      (rowsOf (Std.Array.to_slice e.rows) k).name_end.val ∧
    (rowsOf (Std.Array.to_slice e.rows) k).name_end.val ≤ e.filled.val ∧
    Http1Bridge.Field.seg (out.val.take e.filled.val)
      (rowsOf (Std.Array.to_slice e.rows) k).start.val
      (rowsOf (Std.Array.to_slice e.rows) k).name_end.val = fs[k].name

theorem rowsOf_set (rows : List http1.lines.Row) (h : rows.length ≤ Usize.max) (i k : Nat)
    (x : http1.lines.Row) (hi : i < rows.length) :
    rowsOf (Slice.from (rows.set i x) (by simp; omega)) k = if k = i then x else rowsOf (Slice.from rows h) k := by
  unfold rowsOf
  simp only [Slice.from_val]
  by_cases hk : k = i
  · subst hk
    simp [List.getElem?_set_self hi]
  · simp [List.getElem?_set_ne (Ne.symm hk), hk]

/-- A field line `field` took in a head: the rows and the room hold it after
the lines before it. -/
theorem written_field (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out nm vl o : Slice U8} {fs : List Field} (hw : Written e out fs)
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    Written e' o (fs ++ [⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩]) ∧ e'.limits = e.limits := by
  obtain ⟨L, r, e1, o1, hr, hLdef, hL, hinv, hfull, hroom, hbig, -, hok⟩ :=
    Http1Bridge.Encoder.field_spec inst e false (Or.inl ⟨hw.st, rfl⟩) out nm vl
  rw [h] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  cases hfo : Http1Bridge.Encoder.fieldOk false ⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩ with
  | false => exact absurd (hinv hfo).1 (by simp)
  | true =>
  have hc' : e.count.val < LINES.val := by
    by_contra hc
    exact absurd (hfull hfo (by omega)).1 (by simp)
  have hfit : e.filled.val + L.length + 2 ≤ out.val.length := by
    by_contra hb
    exact absurd (hroom hfo hc' (by omega)).1 (by simp)
  have hsmall : e.filled.val + L.length + 2 ≤ 4294967295 := by
    by_contra hb
    exact absurd (hbig hfo hc' hfit (by omega)).1 (by simp)
  obtain ⟨we, w, rows, hwe, hww, -, ho, hrows, he⟩ := hok hfo hc' hfit hsmall (fun h => by cases h)
  subst he
  have hLl : L.length = nm.val.length + 2 + vl.val.length := by rw [hLdef]; simp; omega
  have hmax : LINES.val ≤ Usize.max := by scalar_tac
  have hcnt : (core.num.Usize.wrapping_add e.count 1#usize).val = fs.length + 1 := by
    rw [Http1Bridge.wadd_val _ _ (by simp; omega), hw.cnt]
    rfl
  have hlen : e.rows.val.length = LINES.val := Http1Bridge.Encoder.array_length e.rows
  have htake : o.val.take w.val = out.val.take e.filled.val ++ (L ++ [13#u8, 10#u8]) := by
    rw [ho, show w.val = e.filled.val + (L ++ [13#u8, 10#u8]).length by simp; omega]
    exact take_overwrite out.val e.filled.val _ (by simp; omega)
  have htl : (out.val.take e.filled.val).length = e.filled.val := by
    simp only [List.length_take]
    have := hw.fit
    omega
  refine ⟨⟨hw.st, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp only [List.length_append, List.length_singleton]
    exact hcnt
  · simp only [List.length_append, List.length_singleton]
    rw [← hw.cnt]
    omega
  · rw [ho, Http1Bridge.Encoder.overwrite_length, hww, hwe]
    omega
  · simp only [List.length_append, List.length_singleton]
    have := hw.lines
    rw [hww, hwe]
    omega
  · simp only [List.length_append, List.length_singleton]
    have := hw.lines
    omega
  · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    have := hw.sum
    have hv : (Http1Bridge.sb vl).length = vl.val.length := by simp [Http1Bridge.sb, specBytes]
    rw [hv, hww, hwe]
    omega
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    have hr : rowsOf (Std.Array.to_slice rows) k =
        if k = e.count.val then { http1.lines.Row.EMPTY with
          start := UScalar.cast .U32 e.filled, «end» := UScalar.cast .U32 we,
          name_end := UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)),
          value_start := UScalar.cast .U32 (core.num.Usize.wrapping_sub we (Slice.len vl)),
          value_end := UScalar.cast .U32 we, clean := true,
          known := Http1Bridge.Field.knownRef (Http1Bridge.sb nm) }
        else rowsOf (Std.Array.to_slice e.rows) k := by
      unfold rowsOf
      simp only [Http1Bridge.Encoder.to_slice_val, hrows]
      by_cases hke : k = e.count.val
      · subst hke
        simp [List.getElem?_set_self (by rw [hlen]; exact hc')]
      · simp [List.getElem?_set_ne (Ne.symm hke), hke]
    by_cases hkn : k < fs.length
    · have hne : k ≠ e.count.val := by rw [hw.cnt]; omega
      rw [hr, if_f hne]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hw.rows k hkn
      have hget : (fs ++ [⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩])[k]'(by simp; omega) = fs[k] :=
        List.getElem_append_left hkn
      rw [hget]
      refine ⟨h1, h2, h3, h4, by rw [hww, hwe]; omega, ?_, h7, by rw [hww, hwe]; omega, ?_⟩
      · rw [htake, Http1Bridge.Field.seg, range_prefix _ _ _ _ h4 (by rw [htl]; exact h5)]
        exact h6
      · rw [htake, Http1Bridge.Field.seg, range_prefix _ _ _ _ h7 (by rw [htl]; exact h8)]
        exact h9
    · have hke : k = e.count.val := by rw [hw.cnt]; omega
      rw [hr, if_t hke]
      have hget : (fs ++ [⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩])[k]'(by simp; omega) =
          ⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩ := by
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
      rw [hget]
      have hwe32 : we.val < 4294967296 := by omega
      have hvs : (core.num.Usize.wrapping_sub we (Slice.len vl)).val = we.val - vl.val.length := by
        rw [Http1Bridge.wsub_val _ _ (by simp; omega)]
        simp
      have hvs32 : (UScalar.cast .U32 (core.num.Usize.wrapping_sub we (Slice.len vl)) : U32).val =
          we.val - vl.val.length := by
        rw [cast32_small _ (by omega), hvs]
      have hve32 : (UScalar.cast .U32 we : U32).val = we.val := cast32_small _ hwe32
      have hfill32 : (UScalar.cast .U32 e.filled : U32).val = e.filled.val :=
        cast32_small _ (by omega)
      have hne : (core.num.Usize.wrapping_add e.filled (Slice.len nm)).val =
          e.filled.val + nm.val.length := by
        have hum : e.filled.val + nm.val.length ≤ we.val := by omega
        have hwm : we.val ≤ Usize.max := by scalar_tac
        rw [Http1Bridge.wadd_val _ _ (by simp; omega)]
        simp
      have hne32 : (UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)) :
          U32).val = e.filled.val + nm.val.length := by
        rw [cast32_small _ (by omega), hne]
      refine ⟨rfl, by simp [http1.lines.Row.EMPTY], by simp [http1.lines.Row.EMPTY], ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · show (UScalar.cast .U32 (core.num.Usize.wrapping_sub we (Slice.len vl)) : U32).val ≤
          (UScalar.cast .U32 we : U32).val
        rw [hvs32, hve32]
        omega
      · show (UScalar.cast .U32 we : U32).val ≤ w.val
        rw [hve32, hww]
        omega
      · show Http1Bridge.Field.seg (o.val.take w.val)
          (UScalar.cast .U32 (core.num.Usize.wrapping_sub we (Slice.len vl)) : U32).val
          (UScalar.cast .U32 we : U32).val = Http1Bridge.sb vl
        rw [hvs32, hve32, htake, hLdef]
        have hA : (out.val.take e.filled.val ++ (nm.val ++ [58#u8, 32#u8])).length =
            we.val - vl.val.length := by
          simp only [List.length_append, htl, List.length_cons, List.length_nil]
          omega
        have hM : we.val = (out.val.take e.filled.val ++ (nm.val ++ [58#u8, 32#u8])).length +
            vl.val.length := by
          rw [hA]
          omega
        rw [hM, Nat.add_sub_cancel]
        have hre : out.val.take e.filled.val ++ (nm.val ++ [58#u8, 32#u8] ++ vl.val ++
            [13#u8, 10#u8]) = out.val.take e.filled.val ++ (nm.val ++ [58#u8, 32#u8]) ++ vl.val ++
            [13#u8, 10#u8] := by simp only [List.append_assoc]
        rw [hre, Http1Bridge.Field.seg, range_mid]
      · show (UScalar.cast .U32 e.filled : U32).val ≤
          (UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)) : U32).val
        rw [hfill32, hne32]
        omega
      · show (UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)) : U32).val ≤
          w.val
        rw [hne32, hww]
        omega
      · show Http1Bridge.Field.seg (o.val.take w.val) (UScalar.cast .U32 e.filled : U32).val
          (UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)) : U32).val =
          Http1Bridge.sb nm
        rw [hfill32, hne32, htake, hLdef]
        have hre : out.val.take e.filled.val ++ (nm.val ++ [58#u8, 32#u8] ++ vl.val ++
            [13#u8, 10#u8]) = out.val.take e.filled.val ++ nm.val ++
            ([58#u8, 32#u8] ++ vl.val ++ [13#u8, 10#u8]) := by simp only [List.append_assoc]
        have hm := range_mid (out.val.take e.filled.val) nm.val
          ([58#u8, 32#u8] ++ vl.val ++ [13#u8, 10#u8])
        rw [htl] at hm
        rw [hre, Http1Bridge.Field.seg, hm]

/-! ## The calls of a head -/

open Http1Rfc.SendBody (bind_ok_iff)


/-- The state a head leaves for its body kind. -/
def kindState : http1.head.BodyKind → http1.encoder.Sending
  | .Chunked => .Chunked
  | .UntilClose => .UntilClose
  | .Length n => if n.val = 0 then .Idle else .Length n
  | _ => .Idle

theorem head_ok_inv (inst : http1.send.Knowledge K) {e eb : http1.encoder.Encoder K LINES}
    {out ob : Slice U8} {ctx : http1.send.SendContext} {kind : http1.head.BodyKind} {w : Usize}
    (h : http1.encoder.Encoder.head inst e out ctx kind = ok (.Ok w, eb, ob)) :
    e.state = .Head ∧ eb.limits = e.limits ∧ eb.state = kindState kind ∧
      ∃ sec s2 s3 hd n facts,
        http1.head.written_section (Std.Array.to_slice e.rows) e.count = ok (sec, s2) ∧
        http1.class.part out 0#usize e.filled = ok s3 ∧
        http1.send.Headers.new s3 (Std.Array.to_slice (Std.Array.from_slice e.rows s2)) e.count sec =
          ok hd ∧
        http1.encoder.Encoder.head_facts inst
          { e with state := .Head, rows := Std.Array.from_slice e.rows s2, head_names := n } hd n
          ctx kind = ok facts ∧ facts.valid = true := by
  cases hs : e.state
  case Head =>
    unfold http1.encoder.Encoder.head at h
    simp [hs, lift, Std.Array.to_slice_mut] at h
    obtain ⟨⟨sec, s2⟩, hws, h⟩ := bind_ok_iff.mp h
    simp at h
    obtain ⟨s3, hpart, h⟩ := bind_ok_iff.mp h
    obtain ⟨hd, hnew, h⟩ := bind_ok_iff.mp h
    obtain ⟨n, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨facts, hfacts, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨k, -, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i hv
      obtain ⟨⟨ro, rs⟩, -, h⟩ := bind_ok_iff.mp h
      cases ro with
      | none => simp [http1.encoder.Encoder.refuse] at h
      | some en =>
        have hex : ∃ sec s2 s3 hd n facts,
            http1.head.written_section (Std.Array.to_slice e.rows) e.count = ok (sec, s2) ∧
            http1.class.part out 0#usize e.filled = ok s3 ∧
            http1.send.Headers.new s3 (Std.Array.to_slice (Std.Array.from_slice e.rows s2)) e.count
              sec = ok hd ∧
            http1.encoder.Encoder.head_facts inst
              { e with state := .Head, rows := Std.Array.from_slice e.rows s2, head_names := n } hd n
              ctx kind = ok facts ∧ facts.valid = true :=
          ⟨sec, s2, s3, hd, n, facts, hws, hpart, hnew, hfacts, hv⟩
        refine ⟨rfl, ?_⟩
        rcases kind with _ | _ | _ | _ | _ | n0
        rotate_left 5
        · simp at h
          split at h
          · rename_i heq
            simp at h
            obtain ⟨-, rfl, -⟩ := h
            exact ⟨rfl, by simp only [kindState]; rfl, hex⟩
          · rename_i hne
            simp at h
            obtain ⟨-, rfl, -⟩ := h
            refine ⟨rfl, ?_, hex⟩
            simp only [kindState]
            rw [if_f (fun h0 => hne (UScalar.eq_of_val_eq (by rw [h0]; rfl)))]
        all_goals
          simp at h
          obtain ⟨-, rfl, -⟩ := h
          exact ⟨rfl, rfl, hex⟩
    · simp [http1.encoder.Encoder.refuse] at h
  all_goals
    unfold http1.encoder.Encoder.head at h
    simp [hs, http1.encoder.Encoder.refuse] at h

theorem request_facts_framed (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (hd : http1.send.Headers) (names : http1.send.Names LINES) (ctx : http1.send.ClientSendCtx)
    (kind : http1.head.BodyKind) (facts : http1.encoder.HeadFacts)
    (h : http1.encoder.Encoder.request_facts inst e hd names ctx kind = ok facts)
    (hv : facts.valid = true) :
    http1.encoder.framed_as hd.bytes hd.rows hd.section true kind = ok true := by
  unfold http1.encoder.Encoder.request_facts at h
  obtain ⟨⟨o, line⟩, -, h⟩ := bind_ok_iff.mp h
  simp [lift] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
  simp only [ok.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨-, hbt⟩, -⟩ := hv
  subst hbt
  unfold http1.encoder.Encoder.request_ok at hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  split at hb
  · simp at hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  split at hb
  · simp at hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  split at hb
  · simp at hb
  obtain ⟨b3, -, hb⟩ := bind_ok_iff.mp hb
  obtain ⟨b4, hb4, hb⟩ := bind_ok_iff.mp hb
  simp only [ok.injEq, Bool.and_eq_true] at hb
  rw [hb4, hb.2]

/-- `bodiless` decides only a message with no body, a tunnel or a switch. -/
theorem bodiless_some (asked : http1.head.Asked) (status : U16) (k : http1.head.BodyKind)
    (h : http1.head.bodiless asked status = ok (some k)) :
    k = .None ∨ k = .Tunnel ∨ k = .Switched := by
  unfold http1.head.bodiless at h
  cases asked <;> simp at h <;> split_ifs at h <;> simp at h <;> subst h <;> simp

/-- A body kind: one that frames octets. -/
def framesBody : http1.head.BodyKind → Prop
  | .Chunked => True
  | .UntilClose => True
  | .Length _ => True
  | _ => False

theorem response_facts_framed (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (hd : http1.send.Headers) (names : http1.send.Names LINES) (ctx : http1.send.ServerSendCtx)
    (kind : http1.head.BodyKind) (facts : http1.encoder.HeadFacts)
    (h : http1.encoder.Encoder.response_facts inst e hd names ctx kind = ok facts)
    (hv : facts.valid = true) (hk : framesBody kind) :
    http1.encoder.framed_as hd.bytes hd.rows hd.section false kind = ok true := by
  unfold http1.encoder.Encoder.response_facts at h
  obtain ⟨a, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
  simp only [ok.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨-, hbt⟩, -⟩ := hv
  subst hbt
  unfold http1.encoder.Encoder.response_ok at hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  split at hb
  swap
  · simp at hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  split at hb
  · simp at hb
  obtain ⟨_, -, hb⟩ := bind_ok_iff.mp hb
  split at hb
  · simp at hb
  obtain ⟨o, ho, hb⟩ := bind_ok_iff.mp hb
  cases o with
  | none => exact hb
  | some found =>
    exfalso
    rcases bodiless_some _ _ _ ho with rfl | rfl | rfl <;>
      cases kind <;> simp [framesBody] at hk <;> simp [http1.encoder.same_kind] at hb

theorem same_kind_true (a b : http1.head.BodyKind) (h : http1.encoder.same_kind a b = ok true) :
    a = b := by
  unfold http1.encoder.same_kind at h
  cases a <;> cases b <;> simp at h <;> simp [h]

/-- What `framed_as` checked: the framing of the section, as a sender's, is
the body kind asked for. -/
theorem framed_as_te (bytes : Slice U8) (rows : Slice http1.lines.Row) (sec : http1.head.Section)
    (req : Bool) (kind : http1.head.BodyKind)
    (h : http1.encoder.framed_as bytes rows sec req kind = ok true) :
    ∃ te : Usize, http1.head.first_of sec http1.field.TRANSFER_ENCODING = ok te ∧
      (te.val = 0 → kind ≠ .Chunked) ∧
      (te.val ≠ 0 → ∃ found, http1.field.transfer_encoding bytes rows te true = ok found ∧
        found.valid = true ∧ (found.chunked_final = true ↔ kind = .Chunked) ∧
        (kind = .Chunked ∨ kind = .UntilClose)) := by
  unfold http1.encoder.framed_as at h
  obtain ⟨framed, hf, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  split at h
  swap
  · simp at h
  rename_i found hk
  split at h
  · simp at h
  have hfound := same_kind_true _ _ h
  subst hfound
  unfold http1.head.framing at hf
  obtain ⟨lengths, -, hf⟩ := bind_ok_iff.mp hf
  obtain ⟨te, hte, hf⟩ := bind_ok_iff.mp hf
  refine ⟨te, hte, ?_⟩
  split at hf
  · rename_i hte0
    have hne : te.val ≠ 0 := by
      intro h0
      simp [show te = 0#usize from UScalar.eq_of_val_eq (by rw [h0]; rfl)] at hte0
    refine ⟨fun h0 => absurd h0 hne, fun _ => ?_⟩
    split at hf
    · simp only [ok.injEq] at hf
      subst hf
      simp at hk
    obtain ⟨tf, htf, hf⟩ := bind_ok_iff.mp hf
    refine ⟨tf, htf, ?_⟩
    split at hf
    · rename_i hvalid
      refine ⟨hvalid, ?_⟩
      split at hf
      · rename_i hcf
        simp only [lift, bind_ok, ok.injEq] at hf
        subst hf
        simp only [core.result.Result.Ok.injEq] at hk
        subst hk
        exact ⟨⟨fun _ => rfl, fun _ => hcf⟩, Or.inl rfl⟩
      · rename_i hcf
        split at hf
        · simp only [ok.injEq] at hf
          subst hf
          simp at hk
        · simp only [ok.injEq] at hf
          subst hf
          simp only [core.result.Result.Ok.injEq] at hk
          subst hk
          refine ⟨⟨fun h => absurd h hcf, fun h => by cases h⟩, Or.inr rfl⟩
    · simp only [ok.injEq] at hf
      subst hf
      simp at hk
  · rename_i hte0
    have h0 : te.val = 0 := by simpa using hte0
    refine ⟨fun _ => ?_, fun h => absurd h0 h⟩
    obtain ⟨cl, -, hf⟩ := bind_ok_iff.mp hf
    intro hc
    subst hc
    cases cl <;> simp at hf <;> (try split at hf) <;> (try simp only [ok.injEq] at hf) <;>
      (try subst hf) <;> simp at hk



theorem status_line_ok_inv (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out o : Slice U8} {v : http1.start.Version} {status : U16} {reason : Slice U8}
    (h : http1.encoder.Encoder.status_line inst e out v status reason = ok (.Ok (), e', o)) :
    e'.state = .Head ∧ e'.count.val = 0 ∧ e'.filled.val ≤ o.val.length ∧ e'.limits = e.limits := by
  unfold http1.encoder.Encoder.status_line at h
  cases hs : e.state <;> simp [hs, lift, http1.encoder.Encoder.refuse] at h
  repeat' (first
    | (split at h)
    | (rw [bind_ok_iff] at h; obtain ⟨⟨_, _⟩, _, h⟩ := h; try simp at h))
  all_goals (try (simp at h; done))
  all_goals
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, ?_, rfl⟩
    exact (Http1Rfc.SendBody.write_take
      ‹http1.encoder.write _ _ (Array.make 2#usize [13#u8, 10#u8] _).to_slice = ok (some _, _)›).2

theorem request_line_ok_inv (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out o method target : Slice U8} {v : http1.start.Version}
    (h : http1.encoder.Encoder.request_line inst e out method target v = ok (.Ok (), e', o)) :
    e'.state = .Head ∧ e'.count.val = 0 ∧ e'.filled.val ≤ o.val.length ∧ e'.limits = e.limits := by
  unfold http1.encoder.Encoder.request_line at h
  cases hs : e.state <;> simp [hs, lift, http1.encoder.Encoder.refuse] at h
  repeat' (first
    | (split at h)
    | (rw [bind_ok_iff] at h; obtain ⟨⟨_, _⟩, _, h⟩ := h; try simp at h))
  all_goals (try (simp at h; done))
  all_goals
    try simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, ?_, rfl⟩
    exact (Http1Rfc.SendBody.write_take
      ‹http1.encoder.write _ _ (Array.make 2#usize [13#u8, 10#u8] _).to_slice = ok (some _, _)›).2

/-! ## The framing of the head as written -/

/-- A combined field value is no longer than the values it joins, with a
comma each. -/
theorem combined_le (fs : List Field) (N v : Bytes) (h : combinedValue fs N = some v) :
    v.length + 1 ≤ (fs.map (fun f => f.value.length + 1)).sum := by
  have hj := congrArg List.length (Http1Rfc.combined_join fs N v h)
  rw [List.length_cons, Http1Rfc.joinVals_length] at hj
  rw [hj]
  unfold valuesOf
  rw [List.map_map]
  exact Http1Rfc.sum_sublist (List.filter_sublist.map _)

/-- What the framing check of a head accepted with body kind `kind`, written
as `fs`, says of its Transfer-Encoding: a chunked body has one whose final
coding is chunked, as a sender writes it; a body that runs to the close has
none or one whose final coding is not chunked; any other body has none. The
head is a request's, or one with a body. -/
theorem head_te (inst : http1.send.Knowledge K) {e eb : http1.encoder.Encoder K LINES}
    {out ob : Slice U8} {ctx : http1.send.SendContext} {kind : http1.head.BodyKind} {w : Usize}
    {fs : List Field} (hw : Written e out fs)
    (h : http1.encoder.Encoder.head inst e out ctx kind = ok (.Ok w, eb, ob))
    (hk : (∃ c, ctx = .Request c) ∨ framesBody kind) :
    eb.limits = e.limits ∧ eb.state = kindState kind ∧
      (combinedValue fs (str "Transfer-Encoding") = none → kind ≠ .Chunked) ∧
      (∀ tv, combinedValue fs (str "Transfer-Encoding") = some tv →
        ∃ tcs, SenderTransferEncoding tv tcs ∧ (chunkedFinal tcs = true ↔ kind = .Chunked) ∧
          (kind = .Chunked ∨ kind = .UntilClose)) := by
  obtain ⟨-, hlim, hstate, sec, s2, s3, hd, n, facts, hws, hpart, hnew, hfacts, hv⟩ :=
    head_ok_inv inst h
  refine ⟨hlim, hstate, ?_⟩
  -- the section `head` chained
  have hrl : e.rows.val.length = LINES.val := Http1Bridge.Encoder.array_length e.rows
  obtain ⟨out', rows', hws', hsi, hra⟩ := written_section_spec (Std.Array.to_slice e.rows) e.count
    (by rw [Http1Bridge.Encoder.to_slice_val, hrl, hw.cnt]; exact hw.tbl)
    (by rw [hw.cnt]; exact hw.small)
    (fun k hk => by rw [hw.cnt] at hk; exact (hw.rows k hk).2.2.1)
  rw [hws] at hws'
  simp only [ok.injEq, Prod.mk.injEq] at hws'
  obtain ⟨rfl, rfl⟩ := hws'
  -- the head's octets and rows
  obtain ⟨s3', hpart', hs3⟩ := Http1Bridge.part_spec out 0#usize e.filled
  rw [hpart] at hpart'
  simp only [ok.injEq] at hpart'
  subst hpart'
  have hs3v : s3.val = out.val.take e.filled.val := by
    rw [hs3]
    unfold Http1Bridge.range
    rw [if_t ⟨by simp, hw.fit⟩]
    simp
  unfold http1.send.Headers.new at hnew
  obtain ⟨_, -, hnew⟩ := bind_ok_iff.mp hnew
  obtain ⟨⟨_, _⟩, -, hnew⟩ := bind_ok_iff.mp hnew
  simp at hnew
  subst hnew
  have hrows : (Std.Array.to_slice (Std.Array.from_slice e.rows s2)).val = s2.val := by
    rw [Http1Bridge.Encoder.to_slice_val]
    exact Std.Array.from_slice_val _ _ (by
      rw [hra.length, Http1Bridge.Encoder.to_slice_val, hrl])
  -- the framing the check accepted
  have hfr : ∃ req, http1.encoder.framed_as s3 (Std.Array.to_slice (Std.Array.from_slice e.rows s2))
      sec req kind = ok true := by
    unfold http1.encoder.Encoder.head_facts at hfacts
    rcases ctx with c | c
    · exact ⟨true, request_facts_framed inst _ _ n c kind facts hfacts hv⟩
    · have hb : framesBody kind := by
        rcases hk with ⟨c', hc'⟩ | hb
        · cases hc'
        · exact hb
      exact ⟨false, response_facts_framed inst _ _ n c kind facts hfacts hv hb⟩
  obtain ⟨req, hfr⟩ := hfr
  obtain ⟨te, hte, hte0, hte1⟩ := framed_as_te _ _ _ _ _ hfr
  -- the lines as the section reads them
  have hl : Http1Rfc.LinesAre s3.val fieldShape (rowsOf (Std.Array.to_slice e.rows)) fs := by
    refine ⟨fun _ _ => rfl, fun k hk => (hw.rows k hk).1, fun k hk => (hw.rows k hk).2.1,
      fun k hk => (hw.rows k hk).2.2.2.1, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hs3v, List.length_take]
      have := (hw.rows k hk).2.2.2.2.1
      have := hw.fit
      omega
    · rw [hs3v]
      exact (hw.rows k hk).2.2.2.2.2.1
    · obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := hw.rows k hk
      refine ⟨h7, ?_, ?_⟩
      · rw [hs3v, List.length_take]
        have := hw.fit
        omega
      · rw [hs3v]
        exact h9
  have hsi' : SectionIs fieldShape (rowsOf (Std.Array.to_slice e.rows)) fs.length sec := by
    rw [← hw.cnt]; exact hsi
  have hra' : RowsAre (Std.Array.to_slice e.rows) s2 fieldShape (rowsOf (Std.Array.to_slice e.rows))
      fs.length := by
    rw [← hw.cnt]; exact hra
  obtain ⟨-, hz, hj, -⟩ := Http1Rfc.section_known s3 (Std.Array.to_slice e.rows) s2 fieldShape
    (rowsOf (Std.Array.to_slice e.rows)) sec fs hsi' hra' hl 3 (str "Transfer-Encoding")
    (by decide) (by decide) Http1Rfc.knownRef_te
  obtain ⟨fi, hfi, hfiv⟩ := Http1Rfc.first_cast sec http1.field.TRANSFER_ENCODING
  rw [hte] at hfi
  simp only [ok.injEq] at hfi
  subst hfi
  rw [Http1Rfc.TRANSFER_ENCODING_val] at hfiv
  refine ⟨fun hnone => hte0 (by rw [hfiv]; exact hz.mpr hnone), fun tv htv => ?_⟩
  have hne : te.val ≠ 0 := by
    rw [hfiv]
    intro h0
    rw [hz.mp h0] at htv
    cases htv
  obtain ⟨found, htf, hvalid, hcf, hkind⟩ := hte1 hne
  have hjoin : Http1Bridge.Field.Joined s3 (Std.Array.to_slice (Std.Array.from_slice e.rows s2))
      te.val tv := by
    have := hj tv htv
    unfold Http1Bridge.Field.Joined at this ⊢
    rw [hrows, hfiv]
    exact this
  have hvl : tv.length ≤ Usize.max := by
    have h1 := combined_le fs _ tv htv
    have h2 := hw.sum
    have h3 := hw.fit
    have h4 : out.val.length ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨found', hf', hm⟩ := Http1Bridge.Field.transfer_encoding_spec s3
    (Std.Array.to_slice (Std.Array.from_slice e.rows s2)) te tv hjoin hvl true
  rw [htf] at hf'
  simp only [ok.injEq] at hf'
  subst hf'
  have hlo : Http1Bridge.Field.listOf true (Ref.scanTransferCoding (!true)) tv =
      Ref.parseSenderTransferEncoding tv := rfl
  rw [hlo] at hm
  cases hp : Ref.parseSenderTransferEncoding tv with
  | none =>
    rw [hp] at hm
    rw [hm] at hvalid
    cases hvalid
  | some tcs =>
    rw [hp] at hm
    obtain ⟨-, hcf', -⟩ := hm
    refine ⟨tcs, (Ref.parseSenderTransferEncoding_iff tv tcs).mp hp, ?_, hkind⟩
    rw [← hcf', hcf]

end Http1Rfc.SendHead
