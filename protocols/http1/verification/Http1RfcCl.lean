import Http1RfcClList
import Http1BridgeFieldLength

/-! # `field::content_length`, one line at a time

The inner loop of `content_length` reads the value of one Content-Length
line. `inner_spec` says what it computes, in the terms of the recipient's
list parser with the digit scanner (`Http1RfcClList`): from an element place
(`O`), or from the end of an element (`A`), the values the list holds, and,
for the loop's own state, how many members it has seen, the digits of the
first (`DigitsMean`), whether every member so far has the first one's value,
and whether the first member was the whole line. `value_spec` says what
`value` reads from a retained run of digits. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref
open Http1Bridge (wadd_val at_lt at_ge cast16_eq_iff)
open Http1Bridge.Field (DigitsMean seg)

set_option autoImplicit false

namespace Http1Rfc.Cl

/-! ## The value of a run of digits -/

theorem digit_value (x : U8) (h : isDigit (specByte x) = true) :
    Http1NumeralFacts.valueOf x = digitVal (specByte x) ∧
      Http1NumeralFacts.isDigitOf 10 x = true := by
  have hlt : x.val < 256 := by scalar_tac
  have hto : (specByte x).toNat = x.val := by
    unfold specByte
    simp
  have hd : 48 ≤ x.val ∧ x.val ≤ 57 := by
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
    rw [hto] at h
    simpa using h
  refine ⟨?_, ?_⟩
  · unfold Http1NumeralFacts.valueOf digitVal
    rw [hto]
    split <;> omega
  · simp only [Http1NumeralFacts.isDigitOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl hd

theorem fold_dec (l : List U8) (h : (specBytes l).all isDigit = true) :
    ∀ v, Http1NumeralFacts.fold 10 v l =
      (specBytes l).foldl (fun acc x => acc * 10 + digitVal x) v := by
  induction l with
  | nil => intro v; rfl
  | cons x xs ih =>
    intro v
    simp only [specBytes, List.map_cons, List.all_cons, Bool.and_eq_true] at h
    rw [Http1NumeralFacts.fold_cons, ih h.2]
    simp only [specBytes, List.map_cons, List.foldl_cons]
    rw [(digit_value x h.1).1, Nat.mul_comm]

theorem dec_all (l : List U8) (h : (specBytes l).all isDigit = true) :
    l.all (Http1NumeralFacts.isDigitOf 10) = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [specBytes, List.map_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨(digit_value x h.1).2, ih h.2⟩

/-- `value`: the number a retained run of digits stands for, while it is at
most `most`; nothing when it is larger. -/
theorem value_spec (sec : Slice U8) (d : http1.field.Digits) (n : Nat) (most : U64)
    (h : DigitsMean sec d n) :
    ∃ o, http1.field.value sec d most = ok o ∧
      (n ≤ most.val → ∃ x : U64, o = some x ∧ x.val = n) ∧ (most.val < n → o = none) := by
  obtain ⟨st, hst, hm0, hs0, hh0⟩ := Http1ChunkLine.of_spec (Http1Numeral.new_spec most)
  obtain ⟨sl, hsl, hslv⟩ := Http1Bridge.part_spec sec d.start d.end
  obtain ⟨p, hp, hn, hm, hs, hh⟩ := Http1ChunkLine.of_spec (Http1Numeral.decimal_spec st 0 sl hh0)
  obtain ⟨cnt, st'⟩ := p
  obtain ⟨a, ha, hma⟩ := Http1ChunkLine.of_spec (Http1Numeral.amount_spec st' _ hh)
  have hseg : specBytes sl.val = seg sec.val d.start.val d.end.val := by rw [hslv]
  have hall : sl.val.all (Http1NumeralFacts.isDigitOf 10) = true :=
    dec_all sl.val (by rw [hseg]; exact h.digits)
  have hrun : Http1Numeral.run 10 sl.val = sl.val := Http1Numeral.takeWhile_all _ _ hall
  have hfold : Http1NumeralFacts.fold 10 0 sl.val = n := by
    rw [fold_dec sl.val (by rw [hseg]; exact h.digits), hseg, ← h.value]
    rfl
  unfold http1.field.value
  rw [hst, bind_ok, hsl, bind_ok, hp]
  simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, ha]
  rw [hm, hm0, hs, hs0, hrun, hfold] at hma
  cases a with
  | Empty =>
    simp only [Http1Numeral.Means, Bool.false_or, Bool.not_eq_false'] at hma
    have hnil : sl.val = [] := by simpa using hma
    have hn0 : n = 0 := by rw [← hfold, hnil]; rfl
    refine ⟨_, rfl, fun _ => ⟨0#u64, rfl, by rw [hn0]; rfl⟩, fun hlt => ?_⟩
    omega
  | Value x =>
    obtain ⟨-, hle, hx⟩ := hma
    exact ⟨_, rfl, fun _ => ⟨x, rfl, hx⟩, fun hlt => by omega⟩
  | Exceeds =>
    obtain ⟨-, hlt⟩ := hma
    exact ⟨_, rfl, fun hle => by omega, fun _ => rfl⟩

/-! ## The inner loop -/

/-- The loop's state stands for the values `vals` read so far: as many
members, the first one's digits kept, and whether all have its value. -/
structure Holds (sec : Slice U8) (members : Usize) (equal : Bool) (kept : http1.field.Digits)
    (vals : List Nat) : Prop where
  count : members.val = vals.length
  first : ∀ n0, vals.head? = some n0 → DigitsMean sec kept n0 ∧ equal = vals.all (· == n0)
  none : vals = [] → equal = true

theorem inner_invalid (sec : Slice U8) (members : Usize) (equal whole : Bool)
    (kept : http1.field.Digits) (o b : Bool) (start «end» : Usize) (line : Slice U8)
    (here : Usize) :
    http1.field.content_length_loop0_loop0 sec members false equal whole kept o b start «end» line
      here = ok (members, false, equal, whole, kept) := by
  rw [http1.field.content_length_loop0_loop0]
  simp

theorem rem_cons (l : List U8) (i : Nat) (h : i < l.length) :
    specBytes (l.drop i) = specByte l[i] :: specBytes (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem holds_snoc (sec : Slice U8) (members : Usize) (equal : Bool) (kept : http1.field.Digits)
    (vals : List Nat) (h : Holds sec members equal kept vals) (d : http1.field.Digits) (n : Nat)
    (hd : DigitsMean sec d n) (members1 : Usize) (hm1 : members1.val = members.val + 1)
    (equal1 : Bool) (kept1 : http1.field.Digits)
    (he : members = 0#usize → equal1 = equal ∧ kept1 = d)
    (hne : members ≠ 0#usize → ∃ n0, vals.head? = some n0 ∧ equal1 = (equal && decide (n0 = n)) ∧
      kept1 = kept) :
    Holds sec members1 equal1 kept1 (vals ++ [n]) := by
  by_cases h0 : members = 0#usize
  · obtain ⟨rfl, rfl⟩ := he h0
    have hv : vals = [] := by
      have := h.count
      rw [h0] at this
      exact List.length_eq_zero_iff.mp (by simpa using this.symm)
    subst hv
    refine ⟨by rw [hm1, h0]; rfl, fun n0 hn0 => ?_, fun h => by simp at h⟩
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hn0
    subst hn0
    refine ⟨hd, ?_⟩
    rw [h.none rfl]
    simp
  · obtain ⟨n0, hn0, rfl, rfl⟩ := hne h0
    refine ⟨by rw [hm1, h.count]; simp, fun n1 hn1 => ?_, fun h => by simp at h⟩
    cases vals with
    | nil => cases hn0
    | cons v vs =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hn0 hn1
      subst hn0
      subst hn1
      obtain ⟨hk, heq⟩ := h.first v rfl
      refine ⟨hk, ?_⟩
      rw [heq]
      have hb : (n == v) = decide (v = n) := by
        by_cases hnv : n = v
        · subst hnv; simp
        · have : ¬ v = n := fun e => hnv e.symm
          simp [hnv, this]
      simp [List.all_append, Bool.and_comm, hb]

/-- The loop at the end of the line: it stops where it is. -/
theorem inner_end (sec : Slice U8) (start «end» : Usize) (line : Slice U8)
    (hlen : line.val.length = «end».val) (here members : Usize) (equal whole : Bool)
    (kept : http1.field.Digits) (o b : Bool) (vals : List Nat) (heq : here.val = «end».val)
    (hh : Holds sec members equal kept vals) :
    ∃ res, http1.field.content_length_loop0_loop0 sec members true equal whole kept o b start
        «end» line here = ok res ∧
      match (if o then O (specBytes (line.val.drop here.val))
        else A (specBytes (line.val.drop here.val))) with
      | none => res.2.1 = false
      | some ns => res.2.1 = true ∧ Holds sec res.1 res.2.2.1 res.2.2.2.2 (vals ++ ns) ∧
          res.2.2.2.1 = (if vals = [] ∧ ns ≠ [] then
            decide (here.val = start.val ∧ (specBytes (line.val.drop here.val)).all isDigit)
            else whole) := by
  have hrem : specBytes (line.val.drop here.val) = [] := by
    rw [heq, ← hlen, List.drop_length]
    rfl
  have hnlt : ¬ here < «end» := by
    intro h
    have : here.val < «end».val := h
    omega
  rw [http1.field.content_length_loop0_loop0]
  simp only [hnlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [hrem, show O [] = some [] from rfl, A_nil]
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, ne_eq,
    not_true_eq_false, and_false] <;> exact ⟨by trivial, hh, by trivial⟩

theorem head_dropWhile (p : Http1Spec.Byte → Bool) (l : Bytes) (x : Http1Spec.Byte)
    (h : (l.dropWhile p).head? = some x) : p x = false := by
  cases hd : l.dropWhile p with
  | nil => rw [hd] at h; cases h
  | cons y r =>
    rw [hd] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact (dw_cons p l y r hd).1

theorem comma_octet : specByte 44#u8 = bComma := by decide

/-- The digits `decimal` keeps, as a number of the section. -/
theorem digits_mean (sec line : Slice U8) («end» : Usize)
    (hline : line.val = sec.val.take «end».val) (hend : «end».val ≤ sec.val.length)
    (fr stop : Usize) (digits : http1.field.Digits) (raw : Bytes)
    (hraw : raw = (specBytes (line.val.drop fr.val)).takeWhile isDigit)
    (hdend : digits.end = stop) (h2 : digits.start.val ≤ stop.val) (h3 : stop.val ≤ line.val.length)
    (hdseg : seg line.val digits.start.val stop.val = raw.dropWhile (· == bZero)) :
    DigitsMean sec digits (decValue raw) := by
  have hlen : line.val.length = «end».val := by rw [hline]; simp; omega
  have hs : seg sec.val digits.start.val digits.end.val = raw.dropWhile (· == bZero) := by
    rw [hdend, ← hdseg, hline, Http1Bridge.Field.seg_take_self sec.val h2 (by omega) hend]
  refine ⟨by rw [hdend]; exact h2, by rw [hdend]; omega, ?_, ?_, ?_⟩
  · rw [hs]
    have hall : raw.all isDigit = true := by rw [hraw]; exact takeWhile_all isDigit _
    exact List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp hall x ((List.dropWhile_suffix _).subset hx)
  · rw [hs]
    intro h
    have := head_dropWhile (· == bZero) raw bZero h
    simp at this
  · rw [hs, Http1Bridge.Field.decValue_drop_zero]

theorem tw_len (p : Http1Spec.Byte → Bool) :
    ∀ l : Bytes, (l.takeWhile p).length = l.length ↔ l.all p = true
  | [] => by simp
  | x :: r => by
    by_cases hx : p x = true
    · simp [hx, tw_len p r]
    · simp [hx]

theorem ws_not_digit : ∀ z : Http1Spec.Byte, isWsp z = true → isDigit z = false := by decide

theorem usize_eq_iff (a b : Usize) : decide (a = b) = decide (a.val = b.val) := by
  by_cases h : a.val = b.val
  · have : a = b := UScalar.eq_of_val_eq h
    simp [this]
  · have : a ≠ b := fun e => h (by rw [e])
    simp [this, h]

/-- What the inner loop of `content_length` computes from `here` to the end
of the line, from an element place (`o`) or from the end of an element. -/
theorem inner_spec (sec : Slice U8) (start «end» : Usize) (line : Slice U8)
    (hline : line.val = sec.val.take «end».val) (hend : «end».val ≤ sec.val.length) :
    ∀ (k : Nat) (here members : Usize) (equal whole : Bool) (kept : http1.field.Digits)
      (o b : Bool) (vals : List Nat),
      «end».val - here.val ≤ k → here.val ≤ «end».val → start.val ≤ here.val →
      NoEndWs (specBytes (line.val.drop here.val)) →
      (o = true → b = true → startsWs (specBytes (line.val.drop here.val)) = false) →
      Holds sec members equal kept vals → members.val + («end».val - here.val) ≤ Usize.max →
      ∃ res, http1.field.content_length_loop0_loop0 sec members true equal whole kept o b start
          «end» line here = ok res ∧
        match (if o then O (specBytes (line.val.drop here.val))
          else A (specBytes (line.val.drop here.val))) with
        | none => res.2.1 = false
        | some ns => res.2.1 = true ∧ Holds sec res.1 res.2.2.1 res.2.2.2.2 (vals ++ ns) ∧
            res.2.2.2.1 = (if vals = [] ∧ ns ≠ [] then
              decide (here.val = start.val ∧ (specBytes (line.val.drop here.val)).all isDigit)
              else whole) := by
  have hlen : line.val.length = «end».val := by rw [hline]; simp; omega
  have hmax : «end».val ≤ Usize.max := by scalar_tac
  intro k
  induction k with
  | zero =>
    intro here members equal whole kept o b vals hk hle _ _ _ hh _
    exact inner_end sec start «end» line hlen here members equal whole kept o b vals (by omega) hh
  | succ k ih =>
    intro here members equal whole kept o b vals hk hle hst hne hsb hh hm
    by_cases heq : here.val = «end».val
    · exact inner_end sec start «end» line hlen here members equal whole kept o b vals heq hh
    have hlt : here.val < «end».val := by omega
    obtain ⟨rem, hrem⟩ : ∃ rem, rem = specBytes (line.val.drop here.val) := ⟨_, rfl⟩
    rw [← hrem] at hne hsb ⊢
    have hremlen : rem.length = «end».val - here.val := by rw [hrem]; simp [specBytes]; omega
    -- the whitespace before the next octet
    obtain ⟨gap, hgap, hgapv⟩ := Http1Bridge.spaces_spec line here
    rw [Http1Bridge.Field.ws_count, ← hrem] at hgapv
    have hgl : gap.val ≤ rem.length := by
      rw [hgapv]; exact Http1Bridge.Field.takeWhile_length_le _ _
    obtain ⟨fr, hfr⟩ : ∃ fr, fr = core.num.Usize.wrapping_add here gap := ⟨_, rfl⟩
    have hfrv : fr.val = here.val + gap.val := by rw [hfr]; exact wadd_val _ _ (by omega)
    have ht : rem.dropWhile isWsp = specBytes (line.val.drop fr.val) := by
      rw [Http1Bridge.Field.dropWhile_eq_drop, ← hgapv, hrem, Http1Bridge.specBytes_drop',
        List.drop_drop, hfrv, Nat.add_comm]
    have hrem0 : rem ≠ [] := by
      intro h; rw [h] at hremlen; simp at hremlen; omega
    have hfrlt : fr.val < «end».val := by
      by_contra hc
      have hnil : rem.dropWhile isWsp = [] := by
        rw [ht, List.drop_eq_nil_of_le (by omega)]
        rfl
      obtain ⟨y, hy, hyw⟩ := noEnd_not_all rem hrem0 hne
      have := dw_nil isWsp rem hnil y hy
      rw [hyw] at this
      cases this
    have hfrl : fr.val < line.val.length := by omega
    have htc := rem_cons line.val fr.val hfrl
    rw [← ht] at htc
    have hyw : isWsp (specByte line.val[fr.val]) = false := (dw_cons isWsp rem _ _ htc).1
    have hsuf : (rem.dropWhile isWsp) <:+ rem := List.dropWhile_suffix isWsp
    rw [htc] at hsuf
    -- one step of the loop
    rw [http1.field.content_length_loop0_loop0]
    have hlt' : here < «end» := hlt
    simp only [hlt', decide_true, Bool.true_and, ↓reduceIte, hgap, bind_ok, lift, ← hfr,
      at_lt line fr hfrl, cast16_eq_iff]
    by_cases hy : line.val[fr.val] = 44#u8
    · -- a comma
      rw [hy, comma_octet] at htc hsuf
      simp only [hy, ↓reduceIte]
      obtain ⟨h1, hh1⟩ : ∃ h1, h1 = core.num.Usize.wrapping_add fr 1#usize := ⟨_, rfl⟩
      have h1v : h1.val = fr.val + 1 := by rw [hh1]; exact wadd_val _ _ (by simp; omega)
      rw [← hh1]
      have hr : specBytes (line.val.drop h1.val) = specBytes (line.val.drop (fr.val + 1)) := by
        rw [h1v]
      have hne1 : NoEndWs (specBytes (line.val.drop h1.val)) := by
        rw [hr]
        exact noEnd_suffix ((List.suffix_cons _ _).trans hsuf) hne
      obtain ⟨res, hres, hm1⟩ := ih h1 members equal whole kept true false vals (by omega)
        (by omega) (by omega) hne1 (by simp) hh (by omega)
      refine ⟨res, hres, ?_⟩
      have hmod : (if o then O rem else A rem) = O (specBytes (line.val.drop h1.val)) := by
        rw [hr]
        cases o
        · rw [A_shape, htc]
          simp
        · show G (rem.dropWhile isWsp) = _
          rw [htc, G_comma]
      rw [hmod]
      simp only [↓reduceIte] at hm1
      have hd0 : decide (here.val = start.val ∧ rem.all isDigit) = false := by
        have : rem.all isDigit = false := by
          apply List.all_eq_false.mpr
          refine ⟨bComma, hsuf.subset (List.mem_cons_self ..), by decide⟩
        simp [this]
      have hd1 : decide (h1.val = start.val ∧
          (specBytes (line.val.drop h1.val)).all isDigit) = false := by
        have : h1.val ≠ start.val := by omega
        simp [this]
      rw [hd0]
      rw [hd1] at hm1
      exact hm1
    · -- the start of an element, or anything else
      have hyc : specByte line.val[fr.val] ≠ bComma := by
        intro e
        exact hy (Http1ChunkLine.specByte_inj (e.trans comma_octet.symm))
      simp only [hy, ↓reduceIte]
      cases o with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, inner_invalid]
        refine ⟨_, rfl, ?_⟩
        rw [A_shape, htc]
        have hb : (specByte line.val[fr.val] == bComma) = false := by simpa using hyc
        simp [hb]
      | true =>
        have hgap0 : b = true → gap = 0#usize := by
          intro hb
          have hs := hsb rfl hb
          apply UScalar.eq_of_val_eq
          rw [hgapv]
          cases hr : rem with
          | nil => rfl
          | cons z zs =>
            rw [hr] at hs
            simp [startsWs] at hs
            simp [hs]
        have hloose : (decide (gap = 0#usize) || decide (¬b = true)) = true := by
          cases b
          · simp
          · simp [hgap0 rfl]
        simp only [Bool.true_and, hloose, ↓reduceIte]
        obtain ⟨stop, digits, hdec, hstop, hdend, hdstart, h1, h2, h3, hdseg⟩ :=
          Http1Bridge.Field.decimal_spec line fr (by omega)
        rw [hdec]
        obtain ⟨raw, hraw⟩ : ∃ raw, raw = (specBytes (line.val.drop fr.val)).takeWhile isDigit :=
          ⟨_, rfl⟩
        rw [← hraw] at hstop hdstart hdseg ⊢
        rw [show O rem = G (rem.dropWhile isWsp) from rfl, htc, G_elem _ _ hyc hyw, ← htc, ht]
        have hscan := Fields.scanDecElem_eq (specBytes (line.val.drop fr.val))
        rw [← hraw] at hscan
        by_cases hre : raw.isEmpty = true
        · simp only [hre, ↓reduceIte, bind_ok, inner_invalid]
          rw [hscan, if_t hre]
          refine ⟨_, rfl, ?_⟩
          rfl
        · simp only [hre, Bool.false_eq_true, ↓reduceIte]
          rw [hscan, if_f hre]
          simp only
          have hdm := digits_mean sec line «end» hline hend fr stop digits raw hraw hdend h2 h3
            hdseg
          have hrest : specBytes (line.val.drop stop.val) =
              (specBytes (line.val.drop fr.val)).dropWhile isDigit := by
            rw [Http1Bridge.Field.dropWhile_eq_drop, ← hraw, Http1Bridge.specBytes_drop',
              List.drop_drop, hstop, Nat.add_comm]
          have hrl : 0 < raw.length := by
            cases raw with
            | nil => simp at hre
            | cons _ _ => simp
          have hne2 : NoEndWs (specBytes (line.val.drop stop.val)) := by
            rw [hrest]
            refine noEnd_suffix ?_ hne
            rw [← ht]
            exact (List.dropWhile_suffix isDigit).trans (List.dropWhile_suffix isWsp)
          obtain ⟨m1, hm1d⟩ : ∃ m1, m1 = core.num.Usize.wrapping_add members 1#usize := ⟨_, rfl⟩
          have hm1v : m1.val = members.val + 1 := by
            rw [hm1d]; exact wadd_val _ _ (by simp; omega)
          by_cases hm0 : members = 0#usize
          · simp only [hm0, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair]
            rw [← hm0, ← hm1d]
            have hvals : vals = [] := by
              have := hh.count
              rw [hm0] at this
              exact List.length_eq_zero_iff.mp (by simpa using this.symm)
            have hh2 := holds_snoc sec members equal kept vals hh digits (decValue raw) hdm m1 hm1v
              equal digits (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hm0 h)
            obtain ⟨res, hres, hres2⟩ := ih stop m1 equal
              (decide (fr = start) && decide (stop = «end»)) digits false true
              (vals ++ [decValue raw]) (by omega) (by omega) (by omega) hne2 (by simp) hh2
              (by omega)
            refine ⟨res, hres, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hres2
            rw [hrest] at hres2
            cases hA : A ((specBytes (line.val.drop fr.val)).dropWhile isDigit) with
            | none => rw [hA] at hres2; exact hres2
            | some ns =>
              rw [hA] at hres2
              obtain ⟨hv, hh3, hw⟩ := hres2
              simp only [Option.map_some]
              refine ⟨hv, by simpa using hh3, ?_⟩
              rw [hw, hvals]
              have e1 : ¬ (([] ++ [decValue raw] : List Nat) = [] ∧ ns ≠ []) := by simp
              have e2 : ([] : List Nat) = [] ∧ (decValue raw :: ns) ≠ [] := by simp
              rw [if_f e1, if_t e2, usize_eq_iff, usize_eq_iff]
              by_cases hg : gap.val = 0
              · have hfh : fr.val = here.val := by omega
                have hremeq : rem = specBytes (line.val.drop fr.val) := by rw [hrem, hfh]
                have hiff : (stop.val = «end».val) ↔ rem.all isDigit = true := by
                  have hrw : raw = rem.takeWhile isDigit := by rw [hraw, hremeq]
                  rw [hstop, hfh, ← tw_len isDigit rem, ← hrw, hremlen]
                  omega
                rw [hfh]
                by_cases hP : here.val = start.val <;> by_cases hR : rem.all isDigit = true <;>
                  simp [hP, hR, hiff]
              · have hb : b = false := by
                  cases b
                  · rfl
                  · exact absurd (congrArg UScalar.val (hgap0 rfl)) (by simpa using hg)
                have hne' : fr.val ≠ start.val := by omega
                have hall : rem.all isDigit = false := by
                  cases hr : rem with
                  | nil => exact absurd hr hrem0
                  | cons z zs =>
                    have : isWsp z = true := by
                      rw [hgapv, hr] at hg
                      by_contra hz
                      simp at hz
                      simp [hz] at hg
                    have hzd : isDigit z = false := ws_not_digit z this
                    simp [hzd]
                simp [hne', hall]
          · simp only [hm0, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair]
            have hvne : vals ≠ [] := by
              intro hv
              have := hh.count
              rw [hv] at this
              exact hm0 (UScalar.eq_of_val_eq (by simpa using this))
            obtain ⟨n0, hn0⟩ : ∃ n0, vals.head? = some n0 := by
              cases vals with
              | nil => exact absurd rfl hvne
              | cons v vs => exact ⟨v, rfl⟩
            obtain ⟨hk, -⟩ := hh.first n0 hn0
            rw [Http1Bridge.Field.same_value_spec sec kept digits n0 (decValue raw) hk hdm]
            simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
            rw [← hm1d]
            have hh2 := holds_snoc sec members equal kept vals hh digits (decValue raw) hdm m1 hm1v
              (equal && decide (n0 = decValue raw)) kept (fun h => absurd h hm0)
              (fun _ => ⟨n0, hn0, rfl, rfl⟩)
            obtain ⟨res, hres, hres2⟩ := ih stop m1 (equal && decide (n0 = decValue raw)) whole kept
              false true (vals ++ [decValue raw]) (by omega) (by omega) (by omega) hne2 (by simp)
              hh2 (by omega)
            refine ⟨res, hres, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hres2
            rw [hrest] at hres2
            cases hA : A ((specBytes (line.val.drop fr.val)).dropWhile isDigit) with
            | none => rw [hA] at hres2; exact hres2
            | some ns =>
              rw [hA] at hres2
              obtain ⟨hv, hh3, hw⟩ := hres2
              simp only [Option.map_some]
              refine ⟨hv, by simpa using hh3, ?_⟩
              rw [hw]
              simp [hvne]

end Http1Rfc.Cl
