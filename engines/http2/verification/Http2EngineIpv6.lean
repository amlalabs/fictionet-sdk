import Http2EnginePort

/-! # IPv6 words of a bracketed host, against `ipv6B`

RFC 3986 section 3.2.2 and `canonicalHost`: an IPv6 literal is read as its
eight 16-bit words, "::" standing for the missing ones and an IPv4 address
allowed as the last two. The spec reads it with `ipv6Words`, on octets
`ipv6B` (`Http2EngineOriginSpec`). The engine reads it in scratch with
`fields::ipv6_words`, through `hex_word`, `push_word`, `last_group`,
`hex_groups`, `ipv4_words`, `ipv6_side` and `double_colon`.

The engine keeps at most eight words (`Words`); a side with more is refused
where the spec reads it in full and refuses it at `ipv6B`'s length test.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineUri Http2EngineLength
open Http2EngineOriginSpec Http2EngineOrigin Http2EnginePort Http2EngineSplit

namespace Http2EngineIpv6

/-! ## `hex_word` against `hexB` -/

theorem hex_word_loop_spec (s : Slice U8) (e : Usize) (he : e.val ≤ s.val.length) :
    ∀ (n : Nat) (value : U32) (k : Usize), e.val - k.val ≤ n → k.val ≤ e.val →
      (value.val + 1) * 16 ^ (e.val - k.val) ≤ 65536 →
      ∃ r, fictionet_engine_http2.fields.hex_word_loop s e value k = ok r ∧
        r.map (·.val) = ((seg s k.val e.val).map octet).foldl hexStep (some value.val) := by
  intro n
  induction n with
  | zero =>
    intro value k hn hke _
    rw [fictionet_engine_http2.fields.hex_word_loop]
    have hlt : ¬ k < e := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨_, rfl, by rw [seg_nil s _ _ (by omega)]; rfl⟩
  | succ n ih =>
    intro value k hn hke hroom
    rw [fictionet_engine_http2.fields.hex_word_loop]
    by_cases hlt : k < e
    · have hltv : k.val < e.val := (UScalar.lt_equiv _ _).mp hlt
      have hs : s.val.length ≤ Usize.max := s.property
      rw [seg_cons s _ _ hltv he, List.map_cons, List.foldl_cons]
      simp only [hlt, ↓reduceIte, sindex_ok s k (by omega), bind_ok, hexdig_sem]
      by_cases hh : HttpSemantics.hexdig (s.val[k.val]'(by omega)) = true
      · obtain ⟨v, hv, hvs⟩ := hex_value_spec _ hh
        have hv16 := hexValue_lt _ _ hvs
        obtain ⟨m, hm⟩ : ∃ m, e.val - k.val = m + 1 := ⟨e.val - k.val - 1, by omega⟩
        rw [hm, Nat.pow_succ] at hroom
        have hP : 1 ≤ 16 ^ m := Nat.one_le_pow _ _ (by omega)
        have h1 : (value.val + 1) * 16 ≤ 65536 :=
          le_trans (Nat.mul_le_mul_left _ (by omega : 16 ≤ 16 ^ m * 16)) hroom
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.mul_spec (x := value) (y := 16#u32)
          (by simp [u32_max_val]; omega))
        obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := v)
          (by simp only [hiv]; simp [u32_max_val]; omega))
        obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; omega)
        have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
        have hv1' : v1.val = value.val * 16 + v.val := by rw [hv1v, hiv]; simp
        obtain ⟨r, hr, hrv⟩ := ih v1 k1 (by omega) (by omega) (by
          rw [hk1v', show e.val - (k.val + 1) = m by omega, hv1']
          calc (value.val * 16 + v.val + 1) * 16 ^ m
              ≤ ((value.val + 1) * 16) * 16 ^ m := Nat.mul_le_mul_right _ (by omega)
            _ = (value.val + 1) * (16 ^ m * 16) := by
              rw [Nat.mul_assoc, Nat.mul_comm 16 (16 ^ m)]
            _ ≤ 65536 := hroom)
        refine ⟨r, ?_, ?_⟩
        · simp only [hh, ↓reduceIte, hi, bind_ok, hv, hv1, hk1]
          exact hr
        · rw [hrv, hk1v']
          simp only [hexStep, hvs, Option.bind_some, Option.map_some, hv1']
          congr 2; omega
      · have hn : Http2Spec.Interface.hexValue (octet (s.val[k.val]'(by omega))) = none := by
          have := hexdig_octet (s.val[k.val]'(by omega))
          rw [Bool.not_eq_true] at hh; rw [hh] at this
          cases h : Http2Spec.Interface.hexValue (octet (s.val[k.val]'(by omega))) with
          | none => rfl
          | some _ => rw [h] at this; simp at this
        simp only [Bool.not_eq_true] at hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, rfl, ?_⟩
        simp only [hexStep, hn, Option.bind_some, Option.map_none]
        rw [foldl_hexStep_none]
    · have hge : e.val ≤ k.val := by have := (UScalar.lt_equiv k e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      exact ⟨_, rfl, by rw [seg_nil s _ _ hge]; rfl⟩

/-- RFC 3986 section 3.2.2 (h16): `hex_word` reads one to four hexadecimal
digits as `hexB` does. -/
theorem hex_word_spec (s : Slice U8) (a e : Usize) (hae : a.val ≤ e.val)
    (he : e.val ≤ s.val.length) :
    ∃ r, fictionet_engine_http2.fields.hex_word s a e = ok r ∧
      r.map (·.val) = hexB ((seg s a.val e.val).map octet) := by
  unfold fictionet_engine_http2.fields.hex_word
  obtain ⟨i, hi, hiv⟩ := usize_sub e a hae
  simp only [hi, bind_ok]
  have hlen : ((seg s a.val e.val).map octet).length = e.val - a.val := by
    rw [List.length_map, seg_length s _ _ he]
  by_cases hc : (decide (a = e) || decide (i > 4#usize)) = true
  · simp only [hc, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    unfold hexB
    have : (((seg s a.val e.val).map octet).isEmpty || decide (4 < ((seg s a.val e.val).map octet).length)) = true := by
      rcases hc with h | h
      · subst h; rw [seg_nil s _ _ le_rfl]; rfl
      · have := (UScalar.lt_equiv _ _).mp h; simp at this
        simp only [hlen, Bool.or_eq_true, decide_eq_true_eq]; right; omega
    simp only [this, ↓reduceIte]; rfl
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
    have hne : a.val < e.val := by
      have : a.val ≠ e.val := fun h => hc.1 (UScalar.eq_of_val_eq h); omega
    have h4 : e.val - a.val ≤ 4 := by
      have := (UScalar.lt_equiv _ _).not.mp hc.2; simp at this; omega
    obtain ⟨r, hr, hrv⟩ := hex_word_loop_spec s e he _ 0#u32 a le_rfl hae (by
      rw [show (0#u32 : U32).val = 0 from rfl, Nat.zero_add, Nat.one_mul]
      calc 16 ^ (e.val - a.val) ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) h4
        _ = 65536 := rfl)
    refine ⟨r, hr, ?_⟩
    rw [hrv]
    unfold hexB
    have : (((seg s a.val e.val).map octet).isEmpty || decide (4 < ((seg s a.val e.val).map octet).length)) = false := by
      rw [List.isEmpty_map, seg_ne_nil s _ _ hne he, hlen]; simp; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## The words read so far -/

/-- The words a `Words` holds, in order. -/
def wordsOf (w : fictionet_engine_http2.fields.Words) : List Nat :=
  (w.words.val.take w.count.val).map (·.val)

theorem wordsOf_length (w : fictionet_engine_http2.fields.Words) (h : w.count.val ≤ 8) :
    (wordsOf w).length = w.count.val := by
  have := w.words.property
  simp [wordsOf]; omega

theorem push_word_spec (w : fictionet_engine_http2.fields.Words) (x : U32) (hc : w.count.val ≤ 8) :
    ∃ r, fictionet_engine_http2.fields.push_word w x = ok r ∧
      match r with
      | none => w.count.val = 8
      | some w' => w'.count.val = w.count.val + 1 ∧ wordsOf w' = wordsOf w ++ [x.val] := by
  unfold fictionet_engine_http2.fields.push_word
  by_cases h8 : w.count = 8#usize
  · simp only [h8, ↓reduceIte]
    exact ⟨none, rfl, by simp⟩
  · have h8' : w.count.val < 8 := by
      have : w.count.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq (by rw [e]; rfl)); omega
    have hlen : w.words.val.length = 8 := by simp
    obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec w.words w.count x (by simp [hlen]; omega))
    obtain ⟨c, hc1, hcv⟩ := usize_add w.count 1#usize (by simp; scalar_tac)
    simp only [h8, ↓reduceIte, ha, bind_ok, hc1]
    have hcv' : c.val = w.count.val + 1 := by simpa using hcv
    refine ⟨_, rfl, hcv', ?_⟩
    simp only [wordsOf, hav, hcv']
    have hv : (w.words.set w.count x).val = w.words.val.set w.count.val x := by simp
    rw [hv, List.take_add_one, List.take_set_of_le (by omega)]
    simp [hlen, h8']

/-! ## `ipv6SideB` group by group -/

/-- `splitL` at one separator is `List.splitOn`. -/
theorem splitL_single {α : Type} [BEq α] [LawfulBEq α] (c : α) :
    ∀ (n : Nat) (l : List α), l.length < n → splitL [c] l = l.splitOn c := by
  intro n
  induction n with
  | zero => intro l h; omega
  | succ n ih =>
    intro l hl
    cases l with
    | nil => rw [splitL_nil]; rfl
    | cons x xs =>
      rw [splitL_cons, List.splitOn_cons_eq_ite_modifyHead, ih xs (by simp at hl; omega)]
      by_cases h : x = c
      · subst h; simp [List.isPrefixOf, ih xs (by simp at hl; omega)]
      · have h1 : (c == x) = false := by simpa using Ne.symm h
        have h2 : (x == c) = false := by simpa using h
        simp [List.isPrefixOf, h1, h2]

theorem splitL_one {α : Type} [BEq α] [LawfulBEq α] (c : α) (l : List α) :
    splitL [c] l = l.splitOn c := splitL_single c _ l (Nat.lt_succ_self _)

/-- A group of `ipv6SideB` before the last: hexadecimal, no ".". -/
def groupB (part : List UInt8) : Option (List Nat) :=
  if part.contains 46 then none else (hexB part).map List.singleton

/-- The last group of `ipv6SideB`: hexadecimal, or an IPv4 address where allowed. -/
def lastB (allow : Bool) (part : List UInt8) : Option (List Nat) :=
  if part.contains 46 then (if allow then ipv4B part else none) else (hexB part).map List.singleton

theorem mapM_congr_opt {α β : Type} (f g : α → Option β) :
    ∀ L : List α, (∀ x ∈ L, f x = g x) → L.mapM f = L.mapM g
  | [], _ => rfl
  | x :: L, h => by
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self,
      mapM_congr_opt f g L (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `ipv6SideB` of a nonempty side whose groups are `G` then `y`. -/
theorem ipv6SideB_split (allow : Bool) (z : List UInt8) (hz : z ≠ []) (G : List (List UInt8))
    (y : List UInt8) (h : splitL [58] z = G ++ [y]) :
    ipv6SideB allow z = (do let a ← G.mapM groupB; let b ← lastB allow y; return a.flatten ++ b) := by
  unfold ipv6SideB
  have hz' : z.isEmpty = false := by cases z; exact absurd rfl hz; rfl
  simp only [hz', Bool.false_eq_true, ↓reduceIte, h]
  rw [List.zipIdx_append, List.mapM_append]
  have hG : (G.zipIdx 0).mapM (fun x => match x with
      | (part, i) => if part.contains 46 = true then
          (if (allow && i + 1 == (G ++ [y]).length) = true then ipv4B part else none)
        else Option.map List.singleton (hexB part)) = G.mapM groupB := by
    rw [mapM_congr_opt _ (groupB ∘ Prod.fst) (G.zipIdx 0) ?_, ← List.mapM_map, List.zipIdx_map_fst]
    rintro ⟨p, i⟩ hm
    have := (List.mem_zipIdx hm).2.1
    have hne : (i + 1 == (G ++ [y]).length) = false := by simp; omega
    simp only [Function.comp, groupB, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hG]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Nat.zero_add,
    List.length_append, List.length_singleton, beq_self_eq_true, Bool.and_true, lastB]
  cases G.mapM groupB with
  | none => rfl
  | some a =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases hl : (if y.contains 46 = true then (if allow = true then ipv4B y else none)
      else Option.map List.singleton (hexB y)) <;> simp_all

end Http2EngineIpv6

#print axioms Http2EngineIpv6.hex_word_spec
#print axioms Http2EngineIpv6.push_word_spec
#print axioms Http2EngineIpv6.ipv6SideB_split
