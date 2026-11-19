import Http2EngineIpv6

/-! # The origin key of an authority, against `keyB`

RFC 3986 sections 3.2.2 and 6.2.3 (`originKey`, `canonicalHost`): the
engine writes an authority's origin key into scratch, octet for octet as
the spec's `keyB` (`Http2EngineOriginSpec`) makes it.

- `put_host_spec`: `fields::put_host` writes `hostB` of the host: an IPv6
  literal as its eight decimal words between "[" and "]" (`ipv6_words_spec`,
  `put_host_words_spec`), anything else as the UTF-8 of its octets
  (`put_chars`), "]" after it when the split at "]:" took it from the host.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineUri Http2EngineLength Http2EngineSection
open Http2EngineOriginSpec Http2EngineOrigin Http2EnginePort Http2EngineSplit Http2EngineIpv6

namespace Http2EngineKey

/-! ## `put_host` against `hostB` -/

/-- Decimal words, each after ":" (`canonicalHost` past its first word). -/
def colonWords (l : List Nat) : List UInt8 :=
  l.flatMap (fun y => Http2Spec.Interface.ascii ":" ++ Http2Spec.Interface.ascii (toString y))

theorem ascii_colon : Http2Spec.Interface.ascii ":" = [58] := by decide +kernel

theorem ascii_intercalate (x : Nat) (l : List Nat) :
    Http2Spec.Interface.ascii (String.intercalate ":" ((x :: l).map toString)) =
      Http2Spec.Interface.ascii (toString x) ++ colonWords l := by
  induction l generalizing x with
  | nil => simp [colonWords]
  | cons y l ih =>
    rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, ascii_append, ascii_append,
      ← List.map_cons, ih]
    simp [colonWords, List.append_assoc]

theorem colonWords_cons (y : Nat) (l : List Nat) :
    colonWords (y :: l) = 58 :: (Http2Spec.Interface.ascii (toString y) ++ colonWords l) := by
  simp [colonWords, ascii_colon]

theorem put_host_loop_spec (words : Array U32 8#usize) :
    ∀ (n : Nat) (s : Slice U8) (out k : Usize), 8 - k.val ≤ n → 1 ≤ k.val → k.val ≤ 8 →
      out.val + (colonWords ((words.val.drop k.val).map (·.val))).length ≤ s.val.length →
      ∃ (s' : Slice U8) (n' : Usize) (w : List U8),
        fictionet_engine_http2.fields.put_host_loop s words out k = ok (s', n') ∧
        n'.val = out.val + w.length ∧ Wrote s s' out.val w ∧
        w.map octet = colonWords ((words.val.drop k.val).map (·.val)) := by
  intro n
  induction n with
  | zero =>
    intro s out k hn hk1 hk8 hroom
    rw [fictionet_engine_http2.fields.put_host_loop]
    have hlt : ¬ k < 8#usize := by rw [UScalar.lt_equiv]; simp; omega
    simp only [hlt, ↓reduceIte]
    have hk : k.val = 8 := by omega
    refine ⟨s, out, [], rfl, by simp, wrote_nil s _ (by omega), ?_⟩
    rw [hk]; simp [colonWords]
  | succ n ih =>
    intro s out k hn hk1 hk8 hroom
    rw [fictionet_engine_http2.fields.put_host_loop]
    by_cases hlt : k < 8#usize
    · have hltv : k.val < 8 := by have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
      have hl8 : words.val.length = 8 := by simp
      have hdrop : (words.val.drop k.val).map (·.val) =
          (words.val[k.val]'(by omega)).val :: (words.val.drop (k.val + 1)).map (·.val) := by
        rw [List.drop_eq_getElem_cons (by omega)]; rfl
      rw [hdrop, colonWords_cons] at hroom
      simp only [List.length_cons, List.length_append] at hroom
      have hpos : k > 0#usize := (UScalar.lt_equiv 0#usize k).mpr (by simp; omega)
      obtain ⟨n1, s1, hp1, hn1, w1⟩ := put_spec s out 58#u8 (by omega)
      simp only [List.length_singleton] at hn1
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec words k (by simp; omega))
      obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_decimal_spec s1 n1 x (by
        rw [w1.1, hn1, hxv]; omega)
      have hl2 : w2.length = (Http2Spec.Interface.ascii (toString x.val)).length := by
        rw [← hw2, List.length_map]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; scalar_tac)
      have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
      obtain ⟨s3, n3, w3, hr3, hn3, wr3, hw3⟩ := ih s2 n2 k1 (by omega) (by omega) (by omega) (by
        rw [wr2.1, w1.1, hn2, hn1, hk1v', hl2, hxv]; omega)
      refine ⟨s3, n3, 58#u8 :: (w2 ++ w3), ?_, ?_, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, hpos, hp1, hx, bind_ok]
        simp [hp2, hk1, hr3]
      · rw [hn3, hn2, hn1]; simp; omega
      · apply wrote_cons s s1 s3 _ _ _ w1
        rw [← hn1]
        exact wrote_trans s1 s2 s3 _ w2 w3 wr2 (by rw [← hn2]; exact wr3)
      · rw [hdrop, colonWords_cons, List.map_cons, List.map_append, hw2, hw3, hk1v', hxv]
        rfl
    · have hk : k.val = 8 := by
        have := (UScalar.lt_equiv k 8#usize).not.mp hlt; simp at this; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨s, out, [], rfl, by simp, wrote_nil s _ (by omega), ?_⟩
      rw [hk]; simp [colonWords]

/-- The whole loop: the eight words, ":" between them. -/
theorem put_host_words_spec (words : Array U32 8#usize) (s : Slice U8) (out : Usize)
    (hroom : out.val + (Http2Spec.Interface.ascii
      (String.intercalate ":" ((words.val.map (·.val)).map toString))).length ≤ s.val.length) :
    ∃ (s' : Slice U8) (n' : Usize) (w : List U8),
      fictionet_engine_http2.fields.put_host_loop s words out 0#usize = ok (s', n') ∧
      n'.val = out.val + w.length ∧ Wrote s s' out.val w ∧
      w.map octet = Http2Spec.Interface.ascii
        (String.intercalate ":" ((words.val.map (·.val)).map toString)) := by
  have hl8 : words.val.length = 8 := by simp
  have hws : words.val.map (·.val) =
      (words.val[0]'(by omega)).val :: (words.val.drop 1).map (·.val) := by
    have h : words.val[0]'(by omega) :: words.val.drop 1 = words.val := by
      have hne : words.val ≠ [] := by intro h; rw [h] at hl8; simp at hl8
      rw [List.drop_one]
      have := List.cons_head_tail hne
      rw [List.head_eq_getElem] at this
      exact this
    conv_lhs => rw [← h]
    rfl
  rw [hws, ascii_intercalate] at hroom ⊢
  simp only [List.length_append] at hroom
  rw [fictionet_engine_http2.fields.put_host_loop]
  have h0 : (0#usize : Usize) < 8#usize := by decide
  have hn0 : ¬ (0#usize : Usize) > 0#usize := by decide
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec words 0#usize (by simp))
  have hxv' : x = words.val[0]'(by omega) := by rw [hxv]; rfl
  obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_decimal_spec s out x (by rw [hxv']; omega)
  have hl2 : w2.length = (Http2Spec.Interface.ascii (toString x.val)).length := by
    rw [← hw2, List.length_map]
  obtain ⟨k1, hk1, hk1v⟩ := usize_add 0#usize 1#usize (by scalar_tac)
  have hk1v' : k1.val = 1 := by simpa using hk1v
  obtain ⟨s3, n3, w3, hr3, hn3, wr3, hw3⟩ := put_host_loop_spec words _ s2 n2 k1 le_rfl
    (by omega) (by omega) (by rw [wr2.1, hn2, hk1v', hl2, hxv']; omega)
  refine ⟨s3, n3, w2 ++ w3, ?_, ?_, ?_, ?_⟩
  · simp only [h0, ↓reduceIte, hn0, hx, bind_ok]
    simp [hp2, hk1, hr3]
  · rw [hn3, hn2]; simp; omega
  · exact wrote_trans s s2 s3 _ w2 w3 wr2 (by rw [← hn2]; exact wr3)
  · rw [List.map_append, hw2, hw3, hk1v', hxv']

/-- The host `hostB` reads (`originKey`): `s[a..e]`, then "]" when the
authority's "]:" split took it from the host. -/
def hostIn (s : Slice U8) (a e : Nat) (bracket : Bool) : List UInt8 :=
  if bracket then (seg s a e).map octet ++ [93] else (seg s a e).map octet

theorem put_chars_spec (s : Slice U8) (a e at0 : Usize) (hae : a.val ≤ e.val)
    (hea : e.val ≤ at0.val)
    (hroom : at0.val + (((seg s a.val e.val).map octet).flatMap latin1).length ≤ s.val.length) :
    ∃ w, Puts (fictionet_engine_http2.fields.put_chars s a e at0) s at0.val w ∧
      w.map octet = ((seg s a.val e.val).map octet).flatMap latin1 := by
  unfold fictionet_engine_http2.fields.put_chars
  exact put_chars_loop_spec e _ a at0 s le_rfl hae hea hroom

/-- The plain arm of `put_host`, past `put_chars`: "]" after the host when
`bracket`. -/
theorem plain_tail (s s1 : Slice U8) (n : Usize) (a : Nat) (w1 : List U8)
    (hn : n.val = a + w1.length) (wr : Wrote s s1 a w1) (bracket : Bool)
    (hroom : a + w1.length + (if bracket then 1 else 0) ≤ s.val.length) :
    Puts (if bracket then fictionet_engine_http2.fields.put s1 n 93#u8 else ok (n, s1)) s a
      (w1 ++ if bracket then [93#u8] else []) := by
  cases bracket with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨n, s1, rfl, hn, wr⟩
  | true =>
    simp only [↓reduceIte] at hroom ⊢
    obtain ⟨n2, s2, hp, hn2, wr2⟩ := put_spec s1 n 93#u8 (by rw [wr.1]; omega)
    refine ⟨n2, s2, hp, by rw [hn2, hn]; simp; omega, ?_⟩
    exact wrote_trans s s1 s2 a w1 [93#u8] wr (by rw [← hn]; exact wr2)

theorem hostIn_latin1 (s : Slice U8) (a e : Nat) (bracket : Bool) :
    (hostIn s a e bracket).flatMap latin1 =
      ((seg s a e).map octet).flatMap latin1 ++ (if bracket then [93] else []) := by
  cases bracket <;> simp [hostIn, latin1]

/-- The plain arm of `put_host` whole. -/
theorem put_plain (s : Slice U8) (a e at0 : Usize) (bracket : Bool) (hae : a.val ≤ e.val)
    (hea : e.val ≤ at0.val)
    (hroom : at0.val + ((hostIn s a.val e.val bracket).flatMap latin1).length ≤ s.val.length) :
    ∃ (n : Usize) (s1 : Slice U8) (w1 : List U8),
      fictionet_engine_http2.fields.put_chars s a e at0 = ok (n, s1) ∧
      Puts (if bracket then fictionet_engine_http2.fields.put s1 n 93#u8 else ok (n, s1)) s at0.val
        (w1 ++ if bracket then [93#u8] else []) ∧
      (w1 ++ if bracket then [93#u8] else []).map octet = (hostIn s a.val e.val bracket).flatMap latin1 := by
  rw [hostIn_latin1] at hroom ⊢
  simp only [List.length_append] at hroom
  obtain ⟨w1, ⟨n, s1, hp, hn, wr⟩, hw1⟩ := put_chars_spec s a e at0 hae hea (by omega)
  have hl1 : w1.length = (((seg s a.val e.val).map octet).flatMap latin1).length := by
    rw [← hw1, List.length_map]
  refine ⟨n, s1, w1, hp, plain_tail s s1 n at0.val w1 hn wr bracket (by
    cases bracket <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_singleton]
        at hroom ⊢ <;> omega), ?_⟩
  rw [List.map_append, hw1]
  cases bracket <;> rfl

theorem ascii_open : Http2Spec.Interface.ascii "[" = [91] := by decide +kernel

theorem ascii_close : Http2Spec.Interface.ascii "]" = [93] := by decide +kernel

theorem beq_octet (x n : U8) (m : UInt8) (hm : m = octet n) :
    (some (octet x) == some m) = decide (x = n) := by
  subst hm
  exact octet_inj x n

/-- `hostB` past its bracket test: the octets as UTF-8. -/
theorem hostB_plain (x : List UInt8) (h : (x.head? == some 91 && x.getLast? == some 93) = false) :
    hostB x = x.flatMap latin1 := by
  unfold hostB; rw [h]; rfl

/-- RFC 3986 section 3.2.2 and `canonicalHost`: `put_host` writes the host
`hostB` makes of `s[a..e]` (and "]" when `bracket`) from `at0`. -/
theorem put_host_spec (s : Slice U8) (a e at0 : Usize) (bracket : Bool) (hae : a.val ≤ e.val)
    (he : e.val ≤ s.val.length) (hea : e.val ≤ at0.val) (he2 : e.val + 2 ≤ Usize.max)
    (hroom : at0.val + (hostB (hostIn s a.val e.val bracket)).length ≤ s.val.length) :
    ∃ w, Puts (fictionet_engine_http2.fields.put_host s a e bracket at0) s at0.val w ∧
      w.map octet = hostB (hostIn s a.val e.val bracket) := by
  unfold fictionet_engine_http2.fields.put_host
  by_cases hlt : a < e
  · have hltv : a.val < e.val := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨e1, he1, he1v⟩ := usize_sub e 1#usize (by simp; omega)
    have he1v' : e1.val = e.val - 1 := by simpa using he1v
    simp only [hlt, ↓reduceIte, sindex_ok s a (by omega), he1, sindex_ok s e1 (by omega), bind_ok]
    have hhead : (hostIn s a.val e.val bracket).head? = some (octet (s.val[a.val]'(by omega))) := by
      unfold hostIn; rw [seg_cons s _ _ hltv he]; cases bracket <;> rfl
    have hlast : (hostIn s a.val e.val bracket).getLast? =
        if bracket then some 93 else some (octet (s.val[e1.val]'(by omega))) := by
      unfold hostIn
      cases bracket
      · simp only [Bool.false_eq_true, ↓reduceIte, List.getLast?_map,
          seg_getLast s _ _ hltv he, Option.map_some]
        simp only [he1v']
      · simp
    have hcond : ((hostIn s a.val e.val bracket).head? == some 91 &&
        (hostIn s a.val e.val bracket).getLast? == some 93) =
        (decide (s.val[a.val]'(by omega) = 91#u8) &&
          (bracket || decide (s.val[e1.val]'(by omega) = 93#u8))) := by
      rw [hhead, hlast, beq_octet _ 91#u8 91 rfl]
      cases bracket
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_octet _ 93#u8 93 rfl, Bool.false_or]
      · simp only [↓reduceIte, Bool.true_or, Bool.and_true]
        rw [show (some (93 : UInt8) == some 93) = true from rfl, Bool.and_true]
    by_cases hc : (decide (s.val[a.val]'(by omega) = 91#u8) &&
        (bracket || decide (s.val[e1.val]'(by omega) = 93#u8))) = true
    · show ∃ w, Puts (if (decide (s.val[a.val]'(by omega) = 91#u8) &&
          (bracket || decide (s.val[e1.val]'(by omega) = 93#u8))) = true then _ else _)
          s at0.val w ∧ _
      rw [hc]
      simp only [↓reduceIte]
      have h91 : s.val[a.val]'(by omega) = 91#u8 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
      -- where the IPv6 literal ends: before the "]" (or at `e` when the split took it)
      obtain ⟨inner, hin, hinv, hine, hinner⟩ : ∃ inner : Usize,
          (if bracket = true then ok e else ok e1) = ok inner ∧ a.val + 1 ≤ inner.val ∧
          inner.val ≤ e.val ∧
          ((hostIn s a.val e.val bracket).drop 1).dropLast =
            (seg s (a.val + 1) inner.val).map octet := by
        cases bracket with
        | true =>
          refine ⟨e, rfl, by omega, le_rfl, ?_⟩
          unfold hostIn
          simp only [↓reduceIte]
          rw [seg_cons s _ _ hltv he, List.map_cons, List.cons_append, List.drop_one,
            List.tail_cons, List.dropLast_concat]
        | false =>
          have h93 : s.val[e1.val]'(by omega) = 93#u8 := by
            simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have hne : a.val ≠ e1.val := by
            intro h
            have : s.val[a.val]'(by omega) = s.val[e1.val]'(by omega) := by simp only [h]
            rw [h91, h93] at this
            exact absurd this (by decide)
          refine ⟨e1, rfl, by omega, by omega, ?_⟩
          unfold hostIn
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [seg_cons s _ _ hltv he, List.map_cons, List.drop_one, List.tail_cons,
            ← List.map_dropLast, seg_dropLast s _ _ (by omega) he, he1v']
      rw [hin]
      obtain ⟨i, hi, hiv⟩ := usize_add a 1#usize (by simp; omega)
      have hiv' : i.val = a.val + 1 := by simpa using hiv
      obtain ⟨r, hr, hrv⟩ := ipv6_words_spec s i inner (by omega) (by omega) (by omega)
      simp only [bind_ok, hi, hr]
      have hB : hostB (hostIn s a.val e.val bracket) =
          match ipv6B ((seg s (a.val + 1) inner.val).map octet) with
          | some ws => Http2Spec.Interface.ascii
              ("[" ++ String.intercalate ":" (ws.map toString) ++ "]")
          | none => (hostIn s a.val e.val bracket).flatMap latin1 := by
        unfold hostB
        rw [hcond, hc, hinner]
        rfl
      rw [hB, ← hiv', ← hrv] at hroom ⊢
      cases r with
      | none =>
        simp only [Option.map_none] at hroom ⊢
        obtain ⟨n, s1, w1, hpc, hputs, hw⟩ := put_plain s a e at0 bracket hae hea hroom
        obtain ⟨n2, s2, hr2, hn2, wr2⟩ := hputs
        refine ⟨_, ⟨n2, s2, ?_, hn2, wr2⟩, hw⟩
        rw [hpc]
        cases bracket <;> simpa using hr2
      | some words =>
        simp only [Option.map_some, ascii_append, ascii_open, ascii_close,
          List.length_append, List.length_singleton] at hroom ⊢
        obtain ⟨n1, s1, hp1, hn1, w1⟩ := put_spec s at0 91#u8 (by omega)
        simp only [List.length_singleton] at hn1
        obtain ⟨s2, n2, w2, hr2, hn2, wr2, hw2⟩ := put_host_words_spec words s1 n1 (by
          rw [w1.1, hn1]
          omega)
        have hl2 : w2.length = (Http2Spec.Interface.ascii
            (String.intercalate ":" ((words.val.map (·.val)).map toString))).length := by
          rw [← hw2, List.length_map]
        obtain ⟨n3, s3, hp3, hn3, w3⟩ := put_spec s2 n2 93#u8 (by
          rw [wr2.1, w1.1, hn2, hn1, hl2]
          omega)
        refine ⟨91#u8 :: (w2 ++ [93#u8]), ⟨n3, s3, ?_, ?_, ?_⟩, ?_⟩
        · simp [hp1, hr2, hp3]
        · rw [hn3, hn2, hn1]; simp; omega
        · apply wrote_cons s s1 s3 _ _ _ w1
          rw [← hn1]
          exact wrote_trans s1 s2 s3 _ w2 [93#u8] wr2 (by rw [← hn2]; exact w3)
        · rw [List.map_cons, List.map_append, hw2]
          simp only [List.map_cons, List.map_nil, List.cons_append]; rfl
    · have hc' : (decide (s.val[a.val]'(by omega) = 91#u8) &&
          (bracket || decide (s.val[e1.val]'(by omega) = 93#u8))) = false := by simpa using hc
      rw [hostB_plain _ (by rw [hcond, hc'])] at hroom ⊢
      show ∃ w, Puts (if (decide (s.val[a.val]'(by omega) = 91#u8) &&
          (bracket || decide (s.val[e1.val]'(by omega) = 93#u8))) = true then _ else _)
          s at0.val w ∧ _
      rw [hc']
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨n, s1, w1, hpc, hputs, hw⟩ := put_plain s a e at0 bracket hae hea hroom
      obtain ⟨n2, s2, hr2, hn2, wr2⟩ := hputs
      refine ⟨_, ⟨n2, s2, ?_, hn2, wr2⟩, hw⟩
      rw [hpc]
      cases bracket <;> simpa using hr2
  · have hae' : a.val = e.val := by have := (UScalar.lt_equiv a e).not.mp hlt; omega
    have hx : hostIn s a.val e.val bracket = if bracket then [93] else [] := by
      unfold hostIn; rw [seg_nil s _ _ (by omega)]; cases bracket <;> rfl
    have hb : ((hostIn s a.val e.val bracket).head? == some 91 &&
        (hostIn s a.val e.val bracket).getLast? == some 93) = false := by
      rw [hx]; cases bracket <;> rfl
    rw [hostB_plain _ hb] at hroom ⊢
    simp only [hlt, ↓reduceIte, bind_ok]
    show ∃ w, Puts (if (false && bracket) = true then _ else _) s at0.val w ∧ _
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n, s1, w1, hpc, hputs, hw⟩ := put_plain s a e at0 bracket hae hea hroom
    obtain ⟨n2, s2, hr2, hn2, wr2⟩ := hputs
    refine ⟨_, ⟨n2, s2, ?_, hn2, wr2⟩, hw⟩
    rw [hpc]
    cases bracket <;> simpa using hr2

end Http2EngineKey
#print axioms Http2EngineKey.put_host_spec
