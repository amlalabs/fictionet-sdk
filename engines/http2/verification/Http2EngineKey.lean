import Http2EngineIpv6

/-! # The origin key of an authority, against `keyB`

RFC 3986 sections 3.2.2 and 6.2.3 (`originKey`, `canonicalHost`): the
engine writes an authority's origin key into scratch, octet for octet as
the spec's `keyB` (`Http2EngineOriginSpec`) makes it.

- `put_host_spec`: `fields::put_host` writes `hostB` of the host: an IPv6
  literal as its eight hexadecimal words between "[" and "]" (`ipv6_words_spec`,
  `put_host_words_spec`), anything else as the UTF-8 of its octets
  (`put_chars`), "]" after it when the split at "]:" took it from the host.
- `origin_key_spec`: `fields::origin_key` writes the normalized authority
  (`normOf`, originKey's `lower (percentNormalize a)`) and then its key,
  `keyB` of the scheme and the authority, and returns where the key starts
  and ends. The scheme tests are `lower scheme == ascii "http"` and
  `... "https"` (`same_http`, `same_https`, through the shared `sameName`);
  the three port arms follow `port_kind_spec`.
- `authority_differs_spec` (RFC 9113 section 8.3.1): `authority_differs`
  is `classify`'s test `(one fs ":authority").any (fun a => (values fs
  "host").any (fun h => keyB scheme a != keyB scheme h))`. The authority's
  key stays at the front of scratch while each Host key is written after
  it (`Wrote`); the room it needs is `keyRoom`, stated in spec terms.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineUri Http2EngineLength Http2EngineSection
open Http2EngineOriginSpec Http2EngineOrigin Http2EnginePort Http2EngineSplit Http2EngineIpv6

namespace Http2EngineKey

/-! ## `put_host` against `hostB` -/

/-- Hexadecimal words, each after ":" (`canonicalHost` past its first word). -/
def colonWords (l : List Nat) : List UInt8 :=
  l.flatMap (fun y => Http2Spec.Interface.ascii ":" ++ Http2Spec.Interface.ascii (Http2Spec.Interface.hexText y))

theorem ascii_colon : Http2Spec.Interface.ascii ":" = [58] := by decide +kernel

theorem ascii_intercalate (x : Nat) (l : List Nat) :
    Http2Spec.Interface.ascii (String.intercalate ":" ((x :: l).map Http2Spec.Interface.hexText)) =
      Http2Spec.Interface.ascii (Http2Spec.Interface.hexText x) ++ colonWords l := by
  induction l generalizing x with
  | nil => simp [colonWords]
  | cons y l ih =>
    rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, ascii_append, ascii_append,
      ← List.map_cons, ih]
    simp [colonWords, List.append_assoc]

theorem colonWords_cons (y : Nat) (l : List Nat) :
    colonWords (y :: l) = 58 :: (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText y) ++ colonWords l) := by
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
      obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_hex_spec s1 n1 x (by
        rw [w1.1, hn1, hxv]; omega)
      have hl2 : w2.length = (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText x.val)).length := by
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
      (String.intercalate ":" ((words.val.map (·.val)).map Http2Spec.Interface.hexText))).length ≤ s.val.length) :
    ∃ (s' : Slice U8) (n' : Usize) (w : List U8),
      fictionet_engine_http2.fields.put_host_loop s words out 0#usize = ok (s', n') ∧
      n'.val = out.val + w.length ∧ Wrote s s' out.val w ∧
      w.map octet = Http2Spec.Interface.ascii
        (String.intercalate ":" ((words.val.map (·.val)).map Http2Spec.Interface.hexText)) := by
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
  obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_hex_spec s out x (by rw [hxv']; omega)
  have hl2 : w2.length = (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText x.val)).length := by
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
              ("[" ++ String.intercalate ":" (ws.map Http2Spec.Interface.hexText) ++ "]")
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
            (String.intercalate ":" ((words.val.map (·.val)).map Http2Spec.Interface.hexText))).length := by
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

/-! ## `origin_key` against `keyB` -/

/-- `origin_key` with its two pair arguments taken apart. -/
theorem origin_key_eq (o : Slice U8) (s0 s1 v0 v1 : Usize) (s : Slice U8) (at0 : Usize) :
    fictionet_engine_http2.fields.origin_key o (s0, s1) (v0, v1) s at0 = (do
      let («end», scratch1) ← fictionet_engine_http2.fields.normalize o v0 v1 s at0
      let bracket ←
        if at0 < «end» then do
            let i2 ← scratch1.index_usize at0
            ok (decide (i2 = 91#u8))
          else ok false
      let split ← fictionet_engine_http2.fields.split_at scratch1 at0 «end» bracket
      if split ≥ «end» then do
          let (key_end, scratch2) ← fictionet_engine_http2.fields.put_host scratch1 at0 «end» false «end»
          ok ((«end», key_end), scratch2)
        else do
          let port ← if bracket = true then split + 2#usize else split + 1#usize
          let http ← fictionet_engine_http2.fields.same o s0 s1 fictionet_engine_http2.fields.Word.Http
          let https ← fictionet_engine_http2.fields.same o s0 s1 fictionet_engine_http2.fields.Word.Https
          let p ← fictionet_engine_http2.fields.port_kind scratch1 port «end» http https
          match p with
            | fictionet_engine_http2.fields.Port.Default => do
              let (i4, scratch2) ← fictionet_engine_http2.fields.put_host scratch1 at0 split bracket «end»
              ok ((«end», i4), scratch2)
            | fictionet_engine_http2.fields.Port.Number «from» => do
              let (host_end, scratch2) ← fictionet_engine_http2.fields.put_host scratch1 at0 split bracket «end»
              let (out, scratch3) ← fictionet_engine_http2.fields.put scratch2 host_end 58#u8
              let (scratch4, out1) ←
                if «from» = «end» then do
                    let (out2, scratch5) ← fictionet_engine_http2.fields.put scratch3 out 48#u8
                    ok (scratch5, out2)
                  else ok (scratch3, out)
              let (i4, scratch5) ← fictionet_engine_http2.fields.put_copy scratch4 «from» «end» out1
              ok ((«end», i4), scratch5)
            | fictionet_engine_http2.fields.Port.Other => do
              let (i4, scratch2) ← fictionet_engine_http2.fields.put_copy scratch1 at0 «end» «end»
              ok ((«end», i4), scratch2)) := rfl

/-- `origin_key` past `normalize`. -/
theorem origin_key_norm (o : Slice U8) (s0 s1 v0 v1 : Usize) (s : Slice U8) (at0 e : Usize)
    (s1' : Slice U8) (hpn : fictionet_engine_http2.fields.normalize o v0 v1 s at0 = ok (e, s1')) :
    fictionet_engine_http2.fields.origin_key o (s0, s1) (v0, v1) s at0 = (do
      let bracket ←
        if at0 < e then do
            let i2 ← s1'.index_usize at0
            ok (decide (i2 = 91#u8))
          else ok false
      let split ← fictionet_engine_http2.fields.split_at s1' at0 e bracket
      if split ≥ e then do
          let (key_end, scratch2) ← fictionet_engine_http2.fields.put_host s1' at0 e false e
          ok ((e, key_end), scratch2)
        else do
          let port ← if bracket = true then split + 2#usize else split + 1#usize
          let http ← fictionet_engine_http2.fields.same o s0 s1 fictionet_engine_http2.fields.Word.Http
          let https ← fictionet_engine_http2.fields.same o s0 s1 fictionet_engine_http2.fields.Word.Https
          let p ← fictionet_engine_http2.fields.port_kind s1' port e http https
          match p with
            | fictionet_engine_http2.fields.Port.Default => do
              let (i4, scratch2) ← fictionet_engine_http2.fields.put_host s1' at0 split bracket e
              ok ((e, i4), scratch2)
            | fictionet_engine_http2.fields.Port.Number «from» => do
              let (host_end, scratch2) ← fictionet_engine_http2.fields.put_host s1' at0 split bracket e
              let (out, scratch3) ← fictionet_engine_http2.fields.put scratch2 host_end 58#u8
              let (scratch4, out1) ←
                if «from» = e then do
                    let (out2, scratch5) ← fictionet_engine_http2.fields.put scratch3 out 48#u8
                    ok (scratch5, out2)
                  else ok (scratch3, out)
              let (i4, scratch5) ← fictionet_engine_http2.fields.put_copy scratch4 «from» e out1
              ok ((e, i4), scratch5)
            | fictionet_engine_http2.fields.Port.Other => do
              let (i4, scratch2) ← fictionet_engine_http2.fields.put_copy s1' at0 e e
              ok ((e, i4), scratch2)) := by
  rw [origin_key_eq, hpn]
  simp only [bind_ok]
  rfl

theorem map_octet_beq (x y : List U8) : (x.map octet == y.map octet) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact (List.map_injective_iff.mpr octet_injective).eq_iff

theorem lower_octets (l : List U8) :
    Http2Spec.Interface.lower (l.map octet) = (HttpSemantics.lower l).map octet := by
  rw [lower_map, List.map_map, HttpSemantics.lower, List.map_map]
  congr 1
  funext x
  exact (lowerByte_octet x).symm

/-- The shared `sameName` of a scheme with a lowercase word is `originKey`'s
`lower scheme == ascii word`. -/
theorem sameName_scheme (l : List U8) (t : String)
    (hl : HttpSemantics.lower (HttpSemantics.ascii t) = HttpSemantics.ascii t)
    (ha : (HttpSemantics.ascii t).map octet = Http2Spec.Interface.ascii t) :
    HttpSemantics.sameName l (HttpSemantics.ascii t) =
      (Http2Spec.Interface.lower (l.map octet) == Http2Spec.Interface.ascii t) := by
  unfold HttpSemantics.sameName
  rw [hl, lower_octets, ← ha, map_octet_beq]

theorem same_http (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.same o a b .Http =
      ok (Http2Spec.Interface.lower ((seg o a.val b.val).map octet) ==
        Http2Spec.Interface.ascii "http") := by
  rw [same_spec o a b _ hab hb, show wordText .Http = "http" from rfl,
    sameName_scheme _ _ (by decide +kernel) (by decide +kernel)]

theorem same_https (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.same o a b .Https =
      ok (Http2Spec.Interface.lower ((seg o a.val b.val).map octet) ==
        Http2Spec.Interface.ascii "https") := by
  rw [same_spec o a b _ hab hb, show wordText .Https = "https" from rfl,
    sameName_scheme _ _ (by decide +kernel) (by decide +kernel)]

theorem sep_octets (br : Bool) :
    (if br then [93, 58] else [58] : List UInt8) = (sepOf br).map octet := by
  cases br <;> rfl

/-- RFC 3986 sections 3.2 and 6.2.3 (`originKey`): `origin_key` writes the
normalized authority `octets[v0..v1]` and then its key under the scheme
`octets[s0..s1]`, as `keyB` makes it, and returns where the key starts and
ends. -/
theorem origin_key_spec (o : Slice U8) (s0 s1 v0 v1 : Usize) (s : Slice U8) (at0 : Usize)
    (hs01 : s0.val ≤ s1.val) (hs1 : s1.val ≤ o.val.length)
    (hv01 : v0.val ≤ v1.val) (hv1 : v1.val ≤ o.val.length)
    (hmax : s.val.length + 2 ≤ Usize.max)
    (hroom : at0.val + (normOf (seg o v0.val v1.val)).length +
      (keyB ((seg o s0.val s1.val).map octet) ((seg o v0.val v1.val).map octet)).length ≤
        s.val.length) :
    ∃ (k1 k2 : Usize) (s' : Slice U8) (wn wk : List U8),
      fictionet_engine_http2.fields.origin_key o (s0, s1) (v0, v1) s at0 = ok ((k1, k2), s') ∧
      k1.val = at0.val + wn.length ∧ k2.val = k1.val + wk.length ∧
      Wrote s s' at0.val (wn ++ wk) ∧
      wn.map octet = normOf (seg o v0.val v1.val) ∧
      wk.map octet = keyB ((seg o s0.val s1.val).map octet) ((seg o v0.val v1.val).map octet) := by
  obtain ⟨wn, ⟨e, s1', hpn, hen, wrn⟩, hwn⟩ :=
    normalize_loop_spec o v1 hv1 _ v0 at0 s le_rfl hv01 (by omega)
  have hln : wn.length = (normOf (seg o v0.val v1.val)).length := by
    rw [← hwn, List.length_map]
  have hseg : seg s1' at0.val e.val = wn := by rw [hen]; exact wrn.2.2.1
  have hl1 : s1'.val.length = s.val.length := wrn.1
  obtain ⟨br, hbr, hbrs⟩ : ∃ br : Bool,
      (if at0 < e then do
          let i2 ← s1'.index_usize at0
          ok (decide (i2 = 91#u8))
        else ok false) = ok br ∧ ((wn.map octet).head? == some 91) = br := by
    by_cases h : at0 < e
    · have hv : at0.val < e.val := (UScalar.lt_equiv _ _).mp h
      refine ⟨decide (s1'.val[at0.val]'(by omega) = 91#u8), ?_, ?_⟩
      · simp only [h, ↓reduceIte, sindex_ok s1' at0 (by omega), bind_ok]
      · have hcons := seg_cons s1' at0.val e.val hv (by omega)
        rw [hseg] at hcons
        simp only [hcons, List.map_cons, List.head?_cons]
        exact beq_octet _ 91#u8 91 rfl
    · have hv : e.val = at0.val := by have := (UScalar.lt_equiv at0 e).not.mp h; omega
      refine ⟨false, by simp only [h, ↓reduceIte], ?_⟩
      have : wn = [] := by rw [← hseg, seg_nil s1' _ _ (by omega)]
      rw [this]; rfl
  obtain ⟨r, hr, hsplit⟩ := split_at_spec s1' at0 e br (by omega) (by omega) (by omega)
  rw [origin_key_norm o s0 s1 v0 v1 s at0 e s1' hpn, hbr]
  simp only [bind_ok]
  rw [hr]
  simp only [bind_ok]
  -- the spec's key, by the split
  have hkey : keyB ((seg o s0.val s1.val).map octet) ((seg o v0.val v1.val).map octet) =
      match (splitL (sepOf br) (seg s1' at0.val e.val)).map (List.map octet) with
      | [h, p] =>
        if defaultPort (Http2Spec.Interface.lower ((seg o s0.val s1.val).map octet) ==
            Http2Spec.Interface.ascii "http")
          (Http2Spec.Interface.lower ((seg o s0.val s1.val).map octet) ==
            Http2Spec.Interface.ascii "https") p then hostB (if br then h ++ [93] else h)
        else match Http2Spec.Interface.decimal p with
          | some k => hostB (if br then h ++ [93] else h) ++ Http2Spec.Interface.ascii ":" ++
              Http2Spec.Interface.ascii (toString k)
          | none => wn.map octet
      | _ => hostB (wn.map octet) := by
    have hn : Http2Spec.Interface.lower (Http2Spec.Interface.percentNormalize
        ((seg o v0.val v1.val).map octet)) = wn.map octet := hwn.symm
    unfold keyB
    simp only [hn, hbrs, sep_octets, hseg]
    rw [splitL_map octet octet_injective _ _ _ (Nat.lt_succ_self _)]
    rfl
  have hroomK : e.val + (keyB ((seg o s0.val s1.val).map octet)
      ((seg o v0.val v1.val).map octet)).length ≤ s1'.val.length := by
    rw [hl1, hen, hln]; omega
  have hsep1 : 1 ≤ (sepOf br).length := by cases br <;> simp [sepOf]
  by_cases hge : r ≥ e
  · have hgev : e.val ≤ r.val := (UScalar.le_equiv _ _).mp hge
    -- one part, or more than two: the key is the host of the whole authority
    have hK : keyB ((seg o s0.val s1.val).map octet) ((seg o v0.val v1.val).map octet) =
        hostB (wn.map octet) := by
      rw [hkey]
      rcases hsplit with ⟨_, h1⟩ | ⟨_, h2, _⟩ | ⟨_, h3⟩
      · rw [h1]; rfl
      · omega
      · rcases hX : splitL (sepOf br) (seg s1' at0.val e.val) with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
        · rw [hX] at h3; simp at h3
        · rw [hX] at h3; simp at h3
        · rw [hX] at h3; simp at h3
        · rfl
    have hin : hostIn s1' at0.val e.val false = wn.map octet := by
      unfold hostIn; rw [hseg]; rfl
    obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_host_spec s1' at0 e e false (by omega)
      (by omega) le_rfl (by omega) (by rw [hin, ← hK]; omega)
    simp only [hge, ↓reduceIte]
    refine ⟨e, n2, s2, wn, w2, by simp [hp2], hen, hn2,
      wrote_trans s s1' s2 at0.val wn w2 wrn (by rw [← hen]; exact wr2), hwn, ?_⟩
    rw [hw2, hin, hK]
  · have hltv : r.val < e.val := by have := (UScalar.le_equiv e r).not.mp hge; omega
    obtain ⟨har, hre, h2⟩ : at0.val ≤ r.val ∧ r.val + (sepOf br).length ≤ e.val ∧
        splitL (sepOf br) (seg s1' at0.val e.val) =
          [seg s1' at0.val r.val, seg s1' (r.val + (sepOf br).length) e.val] := by
      rcases hsplit with ⟨h, _⟩ | h | ⟨h, _⟩
      · omega
      · exact h
      · omega
    simp only [hge, ↓reduceIte]
    obtain ⟨port, hport, hportv⟩ : ∃ port : Usize,
        (if br = true then r + 2#usize else r + 1#usize) = ok port ∧
          port.val = r.val + (sepOf br).length := by
      cases br with
      | true =>
        obtain ⟨p, hp, hpv⟩ := usize_add r 2#usize (by simp; omega)
        exact ⟨p, by simpa using hp, by simpa [sepOf] using hpv⟩
      | false =>
        obtain ⟨p, hp, hpv⟩ := usize_add r 1#usize (by simp; omega)
        exact ⟨p, by simpa using hp, by simpa [sepOf] using hpv⟩
    rw [hport]
    simp only [bind_ok, same_http o s0 s1 hs01 hs1, same_https o s0 s1 hs01 hs1]
    obtain ⟨k, hk, hpk⟩ := port_kind_spec s1' port e
      (Http2Spec.Interface.lower ((seg o s0.val s1.val).map octet) == Http2Spec.Interface.ascii "http")
      (Http2Spec.Interface.lower ((seg o s0.val s1.val).map octet) == Http2Spec.Interface.ascii "https")
      (by omega) (by omega)
    rw [hk]
    simp only [bind_ok]
    rw [hkey, h2] at hroomK ⊢
    simp only [List.map_cons, List.map_nil] at hroomK ⊢
    rw [← hportv] at hroomK ⊢
    have hhost : (if br = true then (seg s1' at0.val r.val).map octet ++ [93]
        else (seg s1' at0.val r.val).map octet) = hostIn s1' at0.val r.val br := rfl
    rw [hhost] at hroomK ⊢
    cases k with
    | Default =>
      simp only [PortIs] at hpk
      simp only [hpk, ↓reduceIte] at hroomK ⊢
      obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_host_spec s1' at0 r e br har
        (by omega) (by omega) (by omega) hroomK
      refine ⟨e, n2, s2, wn, w2, by simp [hp2], hen, hn2,
        wrote_trans s s1' s2 at0.val wn w2 wrn (by rw [← hen]; exact wr2), hwn, hw2⟩
    | Other =>
      simp only [PortIs] at hpk
      obtain ⟨hdp, hdec⟩ := hpk
      simp only [hdp, hdec, Bool.false_eq_true, ↓reduceIte] at hroomK ⊢
      have hlw : wn.length = e.val - at0.val := by omega
      have hpc := put_copy_spec s1' at0 e e (by omega) le_rfl (by
        rw [List.length_map] at hroomK; omega)
      obtain ⟨n2, s2, hp2, hn2, wr2⟩ := hpc
      rw [hseg] at hn2 wr2
      refine ⟨e, n2, s2, wn, wn, by simp [hp2], hen, hn2,
        wrote_trans s s1' s2 at0.val wn wn wrn (by rw [← hen]; exact wr2), hwn, rfl⟩
    | Number f =>
      simp only [PortIs] at hpk
      obtain ⟨hdp, hpf, hfe, hdec, hdig, hnl⟩ := hpk
      have hq := toString_num (seg s1' f.val e.val) hdig hnl
      simp only [hdp, hdec, Bool.false_eq_true, ↓reduceIte, hq, ascii_colon,
        List.length_append, List.length_singleton] at hroomK ⊢
      have hqe : (seg s1' f.val e.val = []) ↔ f.val = e.val := by
        constructor
        · intro h
          by_contra hne
          have := seg_ne_nil s1' f.val e.val (by omega) (by omega)
          rw [h] at this; simp at this
        · intro h; exact seg_nil s1' _ _ (by omega)
      have hlq : (if seg s1' f.val e.val = [] then [(48 : UInt8)]
          else (seg s1' f.val e.val).map octet).length =
          (if f.val = e.val then 1 else e.val - f.val) := by
        by_cases h : f.val = e.val
        · rw [ite_yes (hqe.mpr h), ite_yes h]; rfl
        · have : seg s1' f.val e.val ≠ [] := fun h' => h (hqe.mp h')
          rw [ite_no this, ite_no h, List.length_map, seg_length s1' _ _ (by omega)]
      rw [hlq] at hroomK
      obtain ⟨w2, ⟨n2, s2, hp2, hn2, wr2⟩, hw2⟩ := put_host_spec s1' at0 r e br har
        (by omega) (by omega) (by omega) (by omega)
      have hl2 : w2.length = (hostB (hostIn s1' at0.val r.val br)).length := by
        rw [← hw2, List.length_map]
      obtain ⟨n3, s3, hp3, hn3, wr3⟩ := put_spec s2 n2 58#u8 (by rw [wr2.1, hn2, hl2]; omega)
      simp only [List.length_singleton] at hn3
      -- the "0" of a port of zeros, then the significant digits
      obtain ⟨n4, s4, w4, hp4, hn4, wr4, hw4⟩ : ∃ (n4 : Usize) (s4 : Slice U8) (w4 : List U8),
          (if f = e then do
              let (out2, scratch5) ← fictionet_engine_http2.fields.put s3 n3 48#u8
              ok (scratch5, out2)
            else ok (s3, n3)) = ok (s4, n4) ∧ n4.val = n3.val + w4.length ∧
          Wrote s3 s4 n3.val w4 ∧ w4 = (if f.val = e.val then [48#u8] else []) := by
        by_cases hfe' : f = e
        · have hfv : f.val = e.val := by rw [hfe']
          obtain ⟨n4, s4, hp4, hn4, wr4⟩ := put_spec s3 n3 48#u8 (by
            rw [wr3.1, wr2.1, hn3, hn2, hl2]; simp only [hfv, ↓reduceIte] at hroomK; omega)
          refine ⟨n4, s4, [48#u8], by simp [hfe', hp4], hn4, wr4, by simp [hfv]⟩
        · have hfv : f.val ≠ e.val := fun h => hfe' (UScalar.eq_of_val_eq h)
          refine ⟨n3, s3, [], by simp [hfe'], by simp, wrote_nil s3 _ (by
            rw [wr3.1, wr2.1, hn3, hn2, hl2]; omega), by simp [hfv]⟩
      have hseg4 : seg s4 f.val e.val = seg s1' f.val e.val := by
        rw [seg_wrote s3 s4 n3.val w4 wr4 _ _ (by rw [hn3, hn2]; omega),
          seg_wrote s2 s3 n2.val [58#u8] wr3 _ _ (by rw [hn2]; omega),
          seg_wrote s1' s2 e.val w2 wr2 _ _ le_rfl]
      have hl4 : w4.length = (if f.val = e.val then 1 else 0) := by
        rw [hw4]; split <;> rfl
      obtain ⟨n5, s5, hp5, hn5, wr5⟩ := put_copy_spec s4 f e n4 hfe (by
        rw [hn4, hn3, hn2]; omega) (by
          rw [wr4.1, wr3.1, wr2.1, hn4, hn3, hn2, hl2, hl4]
          split <;> rename_i h <;> simp only [h, ↓reduceIte] at hroomK <;> omega)
      rw [hseg4] at hn5 wr5
      refine ⟨e, n5, s5, wn, w2 ++ [58#u8] ++ w4 ++ seg s1' f.val e.val, ?_, hen, ?_, ?_, hwn, ?_⟩
      · simp [hp2, hp3, hp4, hp5]
      · rw [hn5, hn4, hn3, hn2]; simp; omega
      · have w23 := wrote_trans s1' s2 s3 e.val w2 [58#u8] wr2 (by rw [← hn2]; exact wr3)
        have w234 := wrote_trans s1' s3 s4 e.val _ w4 w23 (by
          rw [show e.val + (w2 ++ [58#u8]).length = n3.val by rw [hn3, hn2]; simp; omega]; exact wr4)
        have w2345 := wrote_trans s1' s4 s5 e.val _ _ w234 (by
          rw [show e.val + (w2 ++ [58#u8] ++ w4).length = n4.val by rw [hn4, hn3, hn2]; simp; omega]; exact wr5)
        exact wrote_trans s s1' s5 at0.val wn _ wrn (by rw [← hen]; exact w2345)
      · rw [List.map_append, List.map_append, List.map_append, hw2, hw4]
        by_cases h : f.val = e.val
        · have : seg s1' f.val e.val = [] := hqe.mpr h
          rw [ite_yes h, this, ite_yes rfl]
          simp only [List.map_cons, List.map_nil, List.append_nil]
          rfl
        · have : seg s1' f.val e.val ≠ [] := fun h' => h (hqe.mp h')
          rw [ite_no h, ite_no this]
          simp only [List.map_cons, List.map_nil, List.append_nil]
          rfl

/-! ## `authority_differs`: RFC 9113 section 8.3.1 -/

/-- Scratch an origin key of the authority value `v` takes: the normalized
value, then the key. -/
def keyRoom (S v : List UInt8) : Nat :=
  (Http2Spec.Interface.lower (Http2Spec.Interface.percentNormalize v)).length + (keyB S v).length

theorem same_key_spec (s : Slice U8) (a0 a1 b0 b1 : Usize) (ha : a0.val ≤ a1.val)
    (ha1 : a1.val ≤ s.val.length) (hb : b0.val ≤ b1.val) (hb1 : b1.val ≤ s.val.length) :
    fictionet_engine_http2.fields.same_key s (a0, a1) (b0, b1) =
      ok (decide (seg s a0.val a1.val = seg s b0.val b1.val)) := by
  rw [← same_octets_spec s a0 a1 b0 b1 ha ha1 hb hb1]
  rfl

/-- The part `w2` of what `Wrote` wrote as `w1 ++ w2`. -/
theorem wrote_right (s s' : Slice U8) (a : Nat) (w1 w2 : List U8) (h : Wrote s s' a (w1 ++ w2)) :
    seg s' (a + w1.length) (a + w1.length + w2.length) = w2 := by
  obtain ⟨hl, hr, hseg, _⟩ := h
  simp only [List.length_append] at hr hseg
  rw [← Nat.add_assoc, seg_append_split s' a (a + w1.length) _ (by omega) (by omega)] at hseg
  have hlen : (seg s' a (a + w1.length)).length = w1.length := by
    rw [seg_length s' _ _ (by omega)]; omega
  exact (List.append_inj hseg hlen).2

theorem map_octet_inj (x y : List U8) : (x.map octet = y.map octet) ↔ x = y :=
  (List.map_injective_iff.mpr octet_injective).eq_iff

/-- `authority_differs_loop` with its key taken apart. -/
theorem authority_differs_loop_eq (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (sc : Usize × Usize) (s : Slice U8) (k0 k1 start i : Usize) :
    fictionet_engine_http2.fields.authority_differs_loop o l sc s (k0, k1) start i =
      if i < Slice.len l then do
        let f ← fictionet_engine_http2.fields.bounds o l start i
        let b ← fictionet_engine_http2.fields.is o f.start f.name_end fictionet_engine_http2.fields.Word.Host
        if b then do
          let (other, scratch1) ←
            fictionet_engine_http2.fields.origin_key o sc (f.name_end, f.value_end) s k1
          let b1 ← fictionet_engine_http2.fields.same_key scratch1 (k0, k1) other
          if b1 then do
            let i3 ← i + 1#usize
            fictionet_engine_http2.fields.authority_differs_loop o l sc scratch1 (k0, k1)
              f.value_end i3
          else ok (true, scratch1)
        else do
          let i2 ← i + 1#usize
          fictionet_engine_http2.fields.authority_differs_loop o l sc s (k0, k1) f.value_end i2
      else ok (false, s) := by
  rw [fictionet_engine_http2.fields.authority_differs_loop]
  rfl

theorem authority_differs_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (s0 s1 : Usize) (hs01 : s0.val ≤ s1.val) (hs1 : s1.val ≤ o.val.length) (k0 k1 : Usize)
    (KA : List UInt8) :
    ∀ (n : Nat) (s : Slice U8) (start i : Usize), l.val.length - i.val ≤ n →
      start.val ≤ o.val.length → k0.val ≤ k1.val → s.val.length + 2 ≤ Usize.max →
      (seg s k0.val k1.val).map octet = KA →
      (∀ h ∈ Http2Spec.Interface.values (decode ((o.val.map octet).drop start.val)
          ((l.val.drop i.val).map fun x => (x.name.val, x.value.val))) "host",
        k1.val + keyRoom ((seg o s0.val s1.val).map octet) h ≤ s.val.length) →
      ∃ (b : Bool) (s' : Slice U8),
        fictionet_engine_http2.fields.authority_differs_loop o l (s0, s1) s (k0, k1) start i =
          ok (b, s') ∧
        b = (Http2Spec.Interface.values (decode ((o.val.map octet).drop start.val)
          ((l.val.drop i.val).map fun x => (x.name.val, x.value.val))) "host").any
            (fun h => KA != keyB ((seg o s0.val s1.val).map octet) h) ∧
        s'.val.length = s.val.length := by
  intro n
  induction n with
  | zero =>
    intro s start i hn hs hk hmax hka hroom
    rw [authority_differs_loop_eq]
    have hlt : ¬ i < Slice.len l := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, List.drop_of_length_le (show l.val.length ≤ i.val by omega),
      List.map_nil, decode]
    exact ⟨false, s, rfl, rfl, rfl⟩
  | succ n ih =>
    intro s start i hn hs hk hmax hka hroom
    rw [authority_differs_loop_eq]
    by_cases hlt : i < Slice.len l
    · have hi : i.val < l.val.length := by have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
      obtain ⟨f, hf', hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h2 : f.name_end.val ≤ f.value_end.val := by rw [hfv]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
      rw [List.drop_eq_getElem_cons hi, List.map_cons,
        decode_at o start.val f.name_end.val f.value_end.val _ _ _ hfn hfv, values_cons] at hroom ⊢
      have hname : (fieldAt o start.val f.name_end.val f.value_end.val).name =
          (seg o f.start.val f.name_end.val).map octet := by rw [hfs]; rfl
      have hvalue : (fieldAt o start.val f.name_end.val f.value_end.val).value =
          (seg o f.name_end.val f.value_end.val).map octet := rfl
      rw [hname, hvalue] at hroom ⊢
      simp only [hlt, ↓reduceIte, hf', bind_ok, is_spec o f.start f.name_end _ h1 (by omega)]
      rw [show wordText .Host = "host" from rfl]
      by_cases hb : ((seg o f.start.val f.name_end.val).map octet ==
          Http2Spec.Interface.ascii "host") = true
      · simp only [hb, ↓reduceIte, List.singleton_append, List.any_cons] at hroom ⊢
        have hr1 := hroom _ List.mem_cons_self
        unfold keyRoom at hr1
        obtain ⟨q1, q2, s', wn, wk, hok, hq1, hq2, wr, hwn, hwk⟩ :=
          origin_key_spec o s0 s1 f.name_end f.value_end s k1 hs01 hs1 h2 h3 hmax (by
            simp only [normOf]; omega)
        have hl' : s'.val.length = s.val.length := wr.1
        have hkey : seg s' q1.val q2.val = wk := by
          rw [hq2, hq1]; exact wrote_right s s' k1.val wn wk wr
        have hka' : seg s' k0.val k1.val = seg s k0.val k1.val :=
          seg_wrote s s' k1.val _ wr _ _ le_rfl
        have hlwk := wr.2.1
        simp only [List.length_append] at hlwk
        have hsame := same_key_spec s' k0 k1 q1 q2 hk (by omega) (by omega) (by omega)
        have hdec : decide (seg s' k0.val k1.val = seg s' q1.val q2.val) =
            !(KA != keyB ((seg o s0.val s1.val).map octet)
              ((seg o f.name_end.val f.value_end.val).map octet)) := by
          rw [hka', hkey, ← hka, ← hwk]
          simp only [bne, Bool.not_not, map_octet_beq]
          by_cases h : seg s k0.val k1.val = wk <;> simp [h]
        by_cases heq : KA = keyB ((seg o s0.val s1.val).map octet)
            ((seg o f.name_end.val f.value_end.val).map octet)
        · have hsame' : fictionet_engine_http2.fields.same_key s' (k0, k1) (q1, q2) = ok true := by
            rw [hsame, hdec, heq]; simp
          obtain ⟨b, s'', hr, hbv, hl''⟩ := ih s' f.value_end i1 (by omega) h3 hk (by omega)
            (by rw [hka']; exact hka) (by
              intro h hh
              rw [hl']
              rw [hi1v'] at hh
              exact hroom h (List.mem_cons_of_mem _ hh))
          refine ⟨b, s'', ?_, ?_, hl''.trans hl'⟩
          · simp [hok, hsame', hi1, hr]
          · rw [hbv, heq, hi1v']
            simp
        · have hsame' : fictionet_engine_http2.fields.same_key s' (k0, k1) (q1, q2) = ok false := by
            rw [hsame, hdec]; simp [heq]
          refine ⟨true, s', ?_, by simp [heq], hl'⟩
          simp [hok, hsame']
      · simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_eq_true, ↓reduceIte, List.nil_append, hi1, bind_ok] at hroom ⊢
        obtain ⟨b, s'', hr, hbv, hl''⟩ := ih s f.value_end i1 (by omega) h3 hk hmax hka (by
          rw [hi1v']; exact hroom)
        refine ⟨b, s'', hr, ?_, hl''⟩
        rw [hbv, hi1v']
    · have hge : l.val.length ≤ i.val := by
        have := (UScalar.lt_equiv i (Slice.len l)).not.mp hlt; simp at this; omega
      simp only [hlt, ↓reduceIte, List.drop_of_length_le hge, List.map_nil, decode]
      exact ⟨false, s, rfl, rfl, rfl⟩

/-- RFC 9113 section 8.3.1 (`classify`'s request arm): `authority_differs`
is true exactly when some Host value has another origin key than
":authority" under the scheme `octets[s0..s1]`; with no ":authority" (or
more than one) it is false, as the spec's `(one fs ":authority").any`. -/
theorem authority_differs_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (s0 s1 : Usize) (hs01 : s0.val ≤ s1.val) (hs1 : s1.val ≤ o.val.length) (s : Slice U8)
    (hmax : s.val.length + 2 ≤ Usize.max)
    (hroom : ∀ a, Http2Spec.Interface.one (fieldsOf o l) ":authority" = some a →
      keyRoom ((seg o s0.val s1.val).map octet) a ≤ s.val.length ∧
      ∀ h ∈ Http2Spec.Interface.values (fieldsOf o l) "host",
        keyRoom ((seg o s0.val s1.val).map octet) a +
          keyRoom ((seg o s0.val s1.val).map octet) h ≤ s.val.length) :
    ∃ (b : Bool) (s' : Slice U8),
      fictionet_engine_http2.fields.authority_differs o l (s0, s1) s = ok (b, s') ∧
      b = (Http2Spec.Interface.one (fieldsOf o l) ":authority").any (fun a =>
        (Http2Spec.Interface.values (fieldsOf o l) "host").any (fun h =>
          keyB ((seg o s0.val s1.val).map octet) a != keyB ((seg o s0.val s1.val).map octet) h)) ∧
      s'.val.length = s.val.length := by
  unfold fictionet_engine_http2.fields.authority_differs
  obtain ⟨r, hr, hfr⟩ := one_spec o l .Authority
  have hone := one_some o _ _ r hfr
  rw [show wordText .Authority = ":authority" from rfl] at hone
  simp only [hr, bind_ok]
  cases r with
  | Absent => exact ⟨false, s, rfl, by rw [hone]; rfl, rfl⟩
  | Many => exact ⟨false, s, rfl, by rw [hone]; rfl, rfl⟩
  | One a0 a1 =>
    obtain ⟨ha01, ha1, _⟩ := hfr
    simp only [foundValue] at hone
    obtain ⟨hra, hrh⟩ := hroom _ hone
    unfold keyRoom at hra
    obtain ⟨k1, k2, s', wn, wk, hok, hk1, hk2, wr, hwn, hwk⟩ :=
      origin_key_spec o s0 s1 a0 a1 s 0#usize hs01 hs1 ha01 ha1 hmax (by
        simp only [normOf, show (0#usize : Usize).val = 0 from rfl]; omega)
    have hl' : s'.val.length = s.val.length := wr.1
    have hkey : seg s' k1.val k2.val = wk := by
      rw [hk2, hk1]; exact wrote_right s s' _ wn wk wr
    have hlwn : wn.length = (Http2Spec.Interface.lower (Http2Spec.Interface.percentNormalize
        ((seg o a0.val a1.val).map octet))).length := by
      rw [← List.length_map (f := octet), hwn]; rfl
    have hlwk : wk.length = (keyB ((seg o s0.val s1.val).map octet)
        ((seg o a0.val a1.val).map octet)).length := by
      rw [← List.length_map (f := octet), hwk]
    have hdec : decode ((o.val.map octet).drop (0#usize : Usize).val)
        ((l.val.drop (0#usize : Usize).val).map fun x => (x.name.val, x.value.val)) =
        fieldsOf o l := by
      simp [Http2EngineClassify.fieldsOf]
    obtain ⟨b, s'', hloop, hb, hl''⟩ := authority_differs_loop_spec o l s0 s1 hs01 hs1 k1 k2
      (keyB ((seg o s0.val s1.val).map octet) ((seg o a0.val a1.val).map octet))
      _ s' 0#usize 0#usize le_rfl (by simp) (by omega) (by omega) (by rw [hkey, hwk]) (by
        rw [hdec]
        intro h hh
        have := hrh h hh
        unfold keyRoom at this ⊢
        rw [hl', hk2, hk1]
        simp only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_add]
        omega)
    refine ⟨b, s'', by simp [hok, hloop], ?_, hl''.trans hl'⟩
    rw [hb, hdec, hone]
    rfl

end Http2EngineKey
#print axioms Http2EngineKey.put_host_spec
#print axioms Http2EngineKey.origin_key_spec
#print axioms Http2EngineKey.authority_differs_spec
