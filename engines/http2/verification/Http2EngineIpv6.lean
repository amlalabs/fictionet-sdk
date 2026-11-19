import Http2EnginePort

/-! # IPv6 words of a bracketed host, against `ipv6B`

RFC 3986 section 3.2.2 and `canonicalHost`: an IPv6 literal is read as its
eight 16-bit words, "::" standing for the missing ones and an IPv4 address
allowed as the last two. The spec reads it with `ipv6Words`, on octets
`ipv6B` (`Http2EngineOriginSpec`). The engine reads it in scratch with
`fields::ipv6_words`, through `hex_word`, `push_word`, `last_group`,
`hex_groups`, `ipv4_words`, `ipv6_side` and `double_colon`.

The engine keeps at most eight words (`Words`); a side with more is refused
where the spec reads it in full and refuses it at `ipv6B`'s length test
(`CapIs`). The whole literal is exact: `ipv6_words_spec` states that
`ipv6_words` returns the eight words exactly when `ipv6B` does.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineUri Http2EngineLength Http2EngineSection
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
      | some w' => w.count.val < 8 ∧ w'.count.val = w.count.val + 1 ∧ wordsOf w' = wordsOf w ++ [x.val] := by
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
    refine ⟨_, rfl, h8', hcv', ?_⟩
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

/-! ## Searching scratch -/

/-- A separator search answers `contains`. -/
theorem contains_finds (o : Slice U8) (a b r : Nat) (sep : U8) (hb : b ≤ o.val.length)
    (hf : FindsAt o a b sep r) : ((seg o a b).map octet).contains (octet sep) = decide (r < b) := by
  have hf' := hf
  obtain ⟨har, hrb, hne, hsep⟩ := hf
  by_cases hlt : r < b
  · simp only [hlt, decide_true, List.contains_iff_mem, List.mem_map]
    refine ⟨o.val[r]'(by omega), ?_, by rw [hsep hlt (by omega)]⟩
    rw [seg_split o a r b har hrb, seg_cons o r b hlt hb]
    simp
  · have hrb' : r = b := by omega
    subst hrb'
    simp only [hlt, decide_false, Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map,
      not_exists, not_and]
    intro x hx he
    have := seg_no_sep o a r r sep hf' hb x hx
    have hx' : (octet x == octet sep) = true := by rw [he]; simp
    rw [octet_inj] at hx'
    simp at hx'
    subst hx'
    simp at this

/-- Where the last group of `s[start..e]` starts: after its last ":", or
at `start` when it has none. -/
def LastIs (s : Slice U8) (start e t : Nat) : Prop :=
  start ≤ t ∧ t ≤ e ∧ (∀ k (hk : k < s.val.length), t ≤ k → k < e → s.val[k] ≠ 58#u8) ∧
    (t = start ∨ ∃ (h : t - 1 < s.val.length), start < t ∧ s.val[t - 1] = 58#u8)

theorem last_group_loop_spec (s : Slice U8) (start e : Usize) (he : e.val ≤ s.val.length) :
    ∀ (n : Nat) (a : Usize), a.val - start.val ≤ n → start.val ≤ a.val → a.val ≤ e.val →
      (∀ k (hk : k < s.val.length), a.val ≤ k → k < e.val → s.val[k] ≠ 58#u8) →
      ∃ t : Usize, fictionet_engine_http2.fields.last_group_loop s start a = ok t ∧
        LastIs s start.val e.val t.val := by
  intro n
  induction n with
  | zero =>
    intro a hn hsa hae hno
    rw [fictionet_engine_http2.fields.last_group_loop]
    have hlt : ¬ start < a := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    have ha : a.val = start.val := by omega
    exact ⟨start, rfl, le_rfl, by omega, fun k hk h1 h2 => hno k hk (by omega) h2, Or.inl rfl⟩
  | succ n ih =>
    intro a hn hsa hae hno
    rw [fictionet_engine_http2.fields.last_group_loop]
    by_cases hlt : start < a
    · have hltv : start.val < a.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨i, hi, hiv⟩ := usize_sub a 1#usize (by simp; omega)
      have hiv' : i.val = a.val - 1 := by simpa using hiv
      simp only [hlt, ↓reduceIte, hi, bind_ok, sindex_ok s i (by omega)]
      by_cases h58 : s.val[i.val]'(by omega) = 58#u8
      · simp only [h58, ↓reduceIte]
        refine ⟨a, rfl, by omega, hae, hno, Or.inr ⟨by omega, hltv, ?_⟩⟩
        rw [← h58]; congr 1; omega
      · simp only [h58, ↓reduceIte]
        apply ih i (by omega) (by omega) (by omega)
        intro k hk h1 h2
        by_cases hk' : k = i.val
        · subst hk'; exact h58
        · exact hno k hk (by omega) h2
    · simp only [hlt, ↓reduceIte]
      have ha : a.val = start.val := by have := (UScalar.lt_equiv start a).not.mp hlt; omega
      exact ⟨start, rfl, le_rfl, by omega, fun k hk h1 h2 => hno k hk (by omega) h2, Or.inl rfl⟩

theorem last_group_spec (s : Slice U8) (start e : Usize) (hse : start.val ≤ e.val)
    (he : e.val ≤ s.val.length) :
    ∃ t : Usize, fictionet_engine_http2.fields.last_group s start e = ok t ∧
      LastIs s start.val e.val t.val :=
  last_group_loop_spec s start e he _ e le_rfl hse le_rfl (fun _ _ h1 h2 => absurd h2 (by omega))

/-- The groups of `s[start..e]` at ":", by its last group `t`: those before
`t` (each ended by ":") then the last. -/
theorem splitOn_last (s : Slice U8) (start e t : Nat) (he : e ≤ s.val.length)
    (hl : LastIs s start e t) :
    (seg s start e).splitOn 58#u8 =
      (if start < t then (seg s start (t - 1)).splitOn 58#u8 else []) ++ [seg s t e] := by
  obtain ⟨hst, hte, hno, hcase⟩ := hl
  have hnot : 58#u8 ∉ seg s t e := by
    intro hm
    rw [List.mem_iff_getElem] at hm
    obtain ⟨j, hj, hjv⟩ := hm
    have hjl : j < e - t := by rw [seg_length s _ _ he] at hj; exact hj
    have : (seg s t e)[j] = s.val[t + j]'(by omega) := by
      simp [seg, List.getElem_take, List.getElem_drop]
    rw [this] at hjv
    exact hno (t + j) (by omega) (by omega) (by omega) hjv
  rcases hcase with rfl | ⟨hlen, hlt, h58⟩
  · simp only [Nat.lt_irrefl, ↓reduceIte, List.nil_append]
    exact List.splitOn_eq_singleton hnot
  · simp only [hlt, ↓reduceIte]
    rw [seg_split s start (t - 1) e (by omega) (by omega), seg_cons s (t - 1) e (by omega) he, h58,
      show t - 1 + 1 = t by omega, List.splitOn_append_cons_self, List.splitOn_eq_singleton hnot]

/-! ## `hex_groups`: the groups before the last -/

/-- The engine's words against the spec's reading: the same words, or a
refusal where the spec refuses or reads more than eight words (which
`ipv6B` then refuses). -/
def CapIs (r : Option fictionet_engine_http2.fields.Words) (spec : Option (List Nat)) : Prop :=
  match r with
  | some w => w.count.val ≤ 8 ∧ spec = some (wordsOf w)
  | none => spec = none ∨ ∃ ws, spec = some ws ∧ 8 < ws.length

/-- The groups of `s[a..tail]`, each ended by ":" (`s[tail - 1]` is ":"). -/
def restG (s : Slice U8) (a tail : Nat) : List (List U8) :=
  if a < tail then (seg s a (tail - 1)).splitOn 58#u8 else []

/-- The spec's reading of the groups `G` after the words `pre`. -/
def groupsAfter (pre : List Nat) (G : List (List U8)) : Option (List Nat) :=
  (G.mapM (fun p => groupB (p.map octet))).map (fun a => pre ++ a.flatten)

theorem groupsAfter_cons (pre : List Nat) (p : List U8) (G : List (List U8)) :
    groupsAfter pre (p :: G) = (groupB (p.map octet)).bind (fun x => groupsAfter (pre ++ x) G) := by
  unfold groupsAfter
  rw [List.mapM_cons]
  cases groupB (p.map octet) with
  | none => rfl
  | some x =>
    cases G.mapM (fun p => groupB (p.map octet)) <;> simp

theorem capIs_long (pre : List Nat) (G : List (List U8)) (h : 8 < pre.length) :
    CapIs none (groupsAfter pre G) := by
  unfold CapIs groupsAfter
  cases G.mapM (fun p => groupB (p.map octet)) with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨_, rfl, by simp; omega⟩

theorem octet_46 : octet 46#u8 = 46 := rfl

theorem hex_groups_loop_spec (s : Slice U8) (tail : Usize) (ht : tail.val ≤ s.val.length) :
    ∀ (n : Nat) (w : fictionet_engine_http2.fields.Words) (a : Usize), tail.val - a.val ≤ n →
      a.val ≤ tail.val →
      (a.val < tail.val → ∃ h : tail.val - 1 < s.val.length, s.val[tail.val - 1] = 58#u8) →
      w.count.val ≤ 8 →
      ∃ r, fictionet_engine_http2.fields.hex_groups_loop s tail w a = ok r ∧
        CapIs r (groupsAfter (wordsOf w) (restG s a.val tail.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w a hn hat h58 hc
    rw [fictionet_engine_http2.fields.hex_groups_loop]
    by_cases hlt : a < tail
    · have hltv : a.val < tail.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨hl1, h58'⟩ := h58 hltv
      have hs : s.val.length ≤ Usize.max := s.property
      obtain ⟨stop, hstop, hfs⟩ := find_spec s a tail 58#u8 hat ht
      have hst : stop.val < tail.val := by
        obtain ⟨_, hle, hne, _⟩ := hfs
        by_contra hc'
        exact hne (tail.val - 1) hl1 (by omega) (by omega) h58'
      have hfs2 : FindsAt s a.val (tail.val - 1) 58#u8 stop.val := by
        obtain ⟨h1, _, hne, hsep⟩ := hfs
        exact ⟨h1, by omega, hne, fun hr hl => hsep (by omega) hl⟩
      have hrest : restG s a.val tail.val = seg s a.val stop.val :: restG s (stop.val + 1) tail.val := by
        unfold restG
        simp only [hltv, ↓reduceIte]
        rw [split_seg s a.val stop.val (tail.val - 1) 58#u8 (by omega) hfs2]
        by_cases hs1 : stop.val < tail.val - 1
        · simp only [hs1, ↓reduceIte, show stop.val + 1 < tail.val by omega]
        · have : stop.val = tail.val - 1 := by omega
          rw [this]; simp only [Nat.lt_irrefl, ↓reduceIte, show ¬ tail.val - 1 + 1 < tail.val by omega]
      have hast := hfs.1
      obtain ⟨i, hi, hfi⟩ := find_spec s a stop 46#u8 hfs.1 (by omega)
      have hcont := contains_finds s a.val stop.val i.val 46#u8 (by omega) hfi
      rw [octet_46] at hcont
      simp only [hlt, ↓reduceIte, hstop, bind_ok, hi]
      rw [hrest, groupsAfter_cons]
      by_cases hdot : i.val < stop.val
      · have hne : (i != stop) = true := by
          simp; intro h; rw [h] at hdot; omega
        simp only [hne, ↓reduceIte]
        refine ⟨none, rfl, Or.inl ?_⟩
        have hg : groupB ((seg s a.val stop.val).map octet) = none := by
          unfold groupB; rw [hcont]; simp only [hdot, decide_true, ↓reduceIte]
        rw [hg]; rfl
      · have hie : i = stop := UScalar.eq_of_val_eq (by have := hfi.2.1; omega)
        simp only [hie, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hgb : groupB ((seg s a.val stop.val).map octet) =
            (hexB ((seg s a.val stop.val).map octet)).map List.singleton := by
          unfold groupB; rw [hcont]; simp only [hdot, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hgb]
        obtain ⟨r, hr, hrv⟩ := hex_word_spec s a stop hfs.1 (by omega)
        simp only [hr, bind_ok]
        rw [← hrv]
        cases r with
        | none => exact ⟨none, rfl, Or.inl rfl⟩
        | some word =>
          obtain ⟨o1, ho1, ho1v⟩ := push_word_spec w word hc
          simp only [ho1, bind_ok, Option.map_some, Option.bind_some]
          cases o1 with
          | none =>
            refine ⟨none, rfl, capIs_long _ _ ?_⟩

            have h1 : (List.singleton word.val).length = 1 := rfl
            rw [List.length_append, wordsOf_length w hc, ho1v, h1]; omega
          | some more =>
            obtain ⟨hlt8, hmc, hmw⟩ := ho1v
            obtain ⟨a1, ha1, ha1v⟩ := usize_add stop 1#usize (by simp; omega)
            have ha1v' : a1.val = stop.val + 1 := by simpa using ha1v
            simp only [ha1, bind_ok]
            obtain ⟨r', hr', hcap⟩ := ih (tail.val - a1.val) (by omega) more a1 le_rfl (by omega)
              (fun _ => ⟨hl1, h58'⟩) (by omega)
            refine ⟨r', hr', ?_⟩
            rw [hmw, ha1v'] at hcap
            exact hcap
    · have hge : tail.val ≤ a.val := by have := (UScalar.lt_equiv a tail).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨_, rfl, hc, ?_⟩
      simp [groupsAfter, restG, show ¬ a.val < tail.val by omega]

/-! ## `ipv4_words` against `ipv4B` -/

theorem octet_injective : Function.Injective octet := by
  intro x y h
  have := octet_inj x y
  rw [h, beq_self_eq_true] at this
  exact of_decide_eq_true this.symm

/-- `splitL` at one separator on engine octets. -/
theorem splitL_octets (c : U8) (l : List U8) :
    splitL [octet c] (l.map octet) = (l.splitOn c).map (List.map octet) := by
  rw [show [octet c] = [c].map octet from rfl,
    splitL_map octet octet_injective [c] _ l (Nat.lt_succ_self _), splitL_one]

/-- The two words `ipv4B` makes of its four numbers. -/
def v4Words : List Nat → Option (List Nat)
  | [a, b, c, d] => if [a, b, c, d].all (· < 256) then some [256 * a + b, 256 * c + d] else none
  | _ => none

theorem ipv4B_eq (q : List UInt8) :
    ipv4B q = ((splitL [46] q).mapM Http2Spec.Interface.decimal).bind v4Words := by
  unfold ipv4B
  cases (splitL [46] q).mapM Http2Spec.Interface.decimal with
  | none => rfl
  | some vs =>
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> rfl

theorem v4Words_len (l : List Nat) (h : l.length ≠ 4) : v4Words l = none := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp_all [v4Words]

theorem v4Words_big (l : List Nat) (x : Nat) (hx : x ∈ l) (h : 256 ≤ x) : v4Words l = none := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> try rfl
  simp only [v4Words, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  split
  · exfalso; omega
  · rfl

/-- What the spec makes of the numbers `ps` already read and the parts `P`
still to read. -/
def v4After (ps : List Nat) (P : List (List U8)) : Option (List Nat) :=
  (P.mapM (fun p => Http2Spec.Interface.decimal (p.map octet))).bind (fun vs => v4Words (ps ++ vs))

theorem v4After_cons (ps : List Nat) (p : List U8) (P : List (List U8)) :
    v4After ps (p :: P) =
      (Http2Spec.Interface.decimal (p.map octet)).bind (fun v => v4After (ps ++ [v]) P) := by
  unfold v4After
  rw [List.mapM_cons]
  cases Http2Spec.Interface.decimal (p.map octet) with
  | none => rfl
  | some v => cases P.mapM (fun p => Http2Spec.Interface.decimal (p.map octet)) <;> simp

theorem v4After_nil (ps : List Nat) : v4After ps [] = v4Words ps := by
  simp [v4After]

theorem v4After_long (ps : List Nat) (P : List (List U8)) (h : 4 < ps.length) :
    v4After ps P = none := by
  unfold v4After
  cases P.mapM (fun p => Http2Spec.Interface.decimal (p.map octet)) with
  | none => rfl
  | some vs => exact v4Words_len _ (by simp; omega)

theorem v4After_big (ps : List Nat) (P : List (List U8)) (x : Nat) (hx : x ∈ ps) (h : 256 ≤ x) :
    v4After ps P = none := by
  unfold v4After
  cases P.mapM (fun p => Http2Spec.Interface.decimal (p.map octet)) with
  | none => rfl
  | some vs => exact v4Words_big _ x (List.mem_append_left _ hx) h

/-- The parts of `s[a..e]` at ".", none once `a` is past `e`. -/
def restP (s : Slice U8) (a e : Nat) : List (List U8) :=
  if a ≤ e then (seg s a e).splitOn 46#u8 else []

theorem restP_cons (s : Slice U8) (a e r : Nat) (he : e ≤ s.val.length)
    (hf : FindsAt s a e 46#u8 r) :
    restP s a e = seg s a r :: restP s (r + 1) e := by
  have hae : a ≤ e := le_trans hf.1 hf.2.1
  have hre : r ≤ e := hf.2.1
  unfold restP
  simp only [hae, ↓reduceIte]
  rw [split_seg s a r e 46#u8 he hf]
  by_cases hr : r < e
  · simp [hr, show r + 1 ≤ e by omega]
  · have : r = e := by omega
    subst this
    simp

theorem take_set_succ (l : List U32) (k : Nat) (x : U32) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (by omega)]
  simp [hk]

theorem ipv4_words_loop_spec (s : Slice U8) (e : Usize) (into : fictionet_engine_http2.fields.Words)
    (he : e.val ≤ s.val.length) (he1 : e.val < Usize.max) (hc : into.count.val ≤ 8) :
    ∀ (n : Nat) (parts : Array U32 4#usize) (count at0 : Usize), e.val + 1 - at0.val ≤ n →
      at0.val ≤ e.val + 1 → count.val ≤ 4 →
      (∀ x ∈ parts.val.take count.val, x.val < 256) →
      ∃ r, fictionet_engine_http2.fields.ipv4_words_loop s e into parts count at0 = ok r ∧
        CapIs r ((v4After ((parts.val.take count.val).map (·.val)) (restP s at0.val e.val)).map
          (wordsOf into ++ ·)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro parts count at0 hn hat hc4 hps
    rw [fictionet_engine_http2.fields.ipv4_words_loop]
    have hpl : parts.val.length = 4 := by simp
    by_cases hle : at0 ≤ e
    · have hlev : at0.val ≤ e.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨stop, hstop, hfs⟩ := find_spec s at0 e 46#u8 hlev he
      have hse : stop.val ≤ e.val := hfs.2.1
      have has : at0.val ≤ stop.val := hfs.1
      simp only [hle, ↓reduceIte, hstop, bind_ok, digits_spec s at0 stop (by omega)]
      rw [restP_cons s at0.val e.val stop.val he hfs, v4After_cons]
      by_cases hempty : stop = at0
      · have hv : stop.val = at0.val := by rw [hempty]
        simp only [hempty, decide_true, Bool.true_or, ↓reduceIte]
        refine ⟨none, rfl, Or.inl ?_⟩
        rw [seg_nil s _ _ (by omega)]
        rfl
      · have hlt : at0.val < stop.val := by
          have : stop.val ≠ at0.val := fun h => hempty (UScalar.eq_of_val_eq h)
          omega
        by_cases hd : (seg s at0.val stop.val).all isDigit = true
        · rw [decimal_seg s _ _ hlt (by omega) hd]
          simp only [hempty, hd, decide_false, Bool.false_or, Option.bind_some]
          by_cases h4 : count = 4#usize
          · have h4v : count.val = 4 := by rw [h4]; rfl
            simp only [h4, decide_true]
            refine ⟨none, rfl, Or.inl ?_⟩
            rw [v4After_long _ _ (by simp)]
            rfl
          · simp only [h4, decide_false]
            have h4v : count.val < 4 := by
              have : count.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
              omega
            obtain ⟨r, hr, hri, hrv⟩ := decimal_below_val s at0 stop 256#u64 (by omega) (by omega)
              (by simp) hd
            simp only [hr, bind_ok]
            rw [show (256#u64 : U64).val = 256 from rfl] at hri
            cases r with
            | none =>
              refine ⟨none, rfl, Or.inl ?_⟩
              simp only [Option.isSome_none] at hri
              rw [v4After_big _ _ (num 0 (seg s at0.val stop.val)) (by simp)
                (by have := of_decide_eq_false hri.symm; omega)]
              rfl
            | some v =>
              have hvv := hrv v rfl
              have h256 : v.val < 256 := by
                simp only [Option.isSome_some] at hri
                have := of_decide_eq_true hri.symm; omega
              have hcast : (UScalar.cast .U32 v).val = v.val :=
                UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [UScalarTy.numBits]; omega)
              obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec parts count (UScalar.cast .U32 v)
                (by simp; omega))
              obtain ⟨c1, hc1, hc1v⟩ := usize_add count 1#usize (by simp; scalar_tac)
              obtain ⟨a1, ha1, ha1v⟩ := usize_add stop 1#usize (by simp; omega)
              have hc1v' : c1.val = count.val + 1 := by simpa using hc1v
              have ha1v' : a1.val = stop.val + 1 := by simpa using ha1v
              simp only [lift, bind_ok, ha, hc1, ha1]
              have htake : a.val.take c1.val = parts.val.take count.val ++ [UScalar.cast .U32 v] := by
                rw [hav, hc1v']
                have : (parts.set count (UScalar.cast .U32 v)).val =
                    parts.val.set count.val (UScalar.cast .U32 v) := by simp
                rw [this, take_set_succ _ _ _ (by omega)]
              obtain ⟨r', hr', hcap⟩ := ih (e.val + 1 - a1.val) (by omega) a c1 a1 le_rfl (by omega)
                (by omega) (by
                  rw [htake]
                  intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact hps x hx
                  · simp only [List.mem_singleton] at hx; rw [hx, hcast]; exact h256)
              refine ⟨r', hr', ?_⟩
              rw [htake, ha1v'] at hcap
              simpa [hcast, hvv] using hcap
        · have hd' : (seg s at0.val stop.val).all isDigit = false := by simpa using hd
          simp only [hd', Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true,
            Bool.true_or, ↓reduceIte]
          refine ⟨none, rfl, Or.inl ?_⟩
          rw [decimal_octets, hd']
          simp
    · have hgt : e.val + 1 = at0.val := by
        have := (UScalar.le_equiv at0 e).not.mp hle; omega
      have hrest : restP s at0.val e.val = [] := by
        unfold restP; simp only [show ¬ at0.val ≤ e.val by omega, ↓reduceIte]
      rw [hrest, v4After_nil]
      obtain ⟨i, hi, hiv⟩ := usize_add into.count 2#usize (by simp; scalar_tac)
      have hiv' : i.val = into.count.val + 2 := by simpa using hiv
      simp only [hle, ↓reduceIte, hi, bind_ok]
      have hlen : ((parts.val.take count.val).map (·.val)).length = count.val := by
        simp; omega
      by_cases h4 : count = 4#usize
      · have h4v : count.val = 4 := by rw [h4]; rfl
        obtain ⟨x0, hx0, hx0v⟩ := ok_of_spec (Array.index_usize_spec parts 0#usize (by simp))
        obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (Array.index_usize_spec parts 1#usize (by simp))
        obtain ⟨x2, hx2, hx2v⟩ := ok_of_spec (Array.index_usize_spec parts 2#usize (by simp))
        obtain ⟨x3, hx3, hx3v⟩ := ok_of_spec (Array.index_usize_spec parts 3#usize (by simp))
        rcases hp : parts.val with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, l⟩⟩⟩⟩⟩ <;>
          rw [hp] at hpl <;> simp at hpl
        simp only [hp] at hx0v hx1v hx2v hx3v
        simp only [List.getElem_cons_zero, List.getElem_cons_succ,
          show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl,
          show (2#usize : Usize).val = 2 from rfl, show (3#usize : Usize).val = 3 from rfl]
          at hx0v hx1v hx2v hx3v
        rw [hp, h4v] at hps
        have h0 := hps p0 (by simp)
        have h1 := hps p1 (by simp)
        have h2 := hps p2 (by simp)
        have h3 := hps p3 (by simp)
        have hspec : v4Words ((List.take count.val [p0, p1, p2, p3]).map (·.val)) =
            some [256 * p0.val + p1.val, 256 * p2.val + p3.val] := by
          rw [h4v]
          have hall : [p0.val, p1.val, p2.val, p3.val].all (· < 256) = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq]
            omega
          simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, v4Words,
            hall, ↓reduceIte]
        rw [hspec]
        by_cases h8 : i > 8#usize
        · have h8v : 8 < i.val := (UScalar.lt_equiv _ _).mp h8
          simp only [h4, bne_self_eq_false, h8, decide_true, Bool.or_true, ↓reduceIte]
          refine ⟨none, rfl, Or.inr ⟨_, rfl, ?_⟩⟩
          rw [List.length_append, wordsOf_length into hc]
          simp; omega
        · have h8v : i.val ≤ 8 := by have := (UScalar.lt_equiv 8#usize i).not.mp h8; simp at this; omega
          simp only [h4, bne_self_eq_false, h8, decide_false, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte]
          have hcl : into.words.val.length = 8 := by simp
          obtain ⟨i2, hi2, hi2v⟩ := scalar_mul x0 256#u32 (by
            rw [hx0v]; simp only [show (256#u32 : U32).val = 256 from rfl]; scalar_tac)
          obtain ⟨i4, hi4, hi4v⟩ := scalar_add i2 x1 (by
            rw [hi2v, hx0v, hx1v]; simp only [show (256#u32 : U32).val = 256 from rfl]; scalar_tac)
          obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec into.words into.count i4
            (by simp; omega))
          obtain ⟨i6, hi6, hi6v⟩ := scalar_mul x2 256#u32 (by
            rw [hx2v]; simp only [show (256#u32 : U32).val = 256 from rfl]; scalar_tac)
          obtain ⟨i8, hi8, hi8v⟩ := scalar_add i6 x3 (by
            rw [hi6v, hx2v, hx3v]; simp only [show (256#u32 : U32).val = 256 from rfl]; scalar_tac)
          obtain ⟨i9, hi9, hi9v⟩ := usize_add into.count 1#usize (by simp; scalar_tac)
          have hi9v' : i9.val = into.count.val + 1 := by simpa using hi9v
          obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Array.update_spec a i9 i8 (by simp; omega))
          simp only [hx0, hi2, hx1, hi4, ha, hx2, hi6, hx3, hi8, hi9, ha1, bind_ok]
          refine ⟨_, rfl, by omega, ?_⟩
          have hw : a1.val.take i.val = into.words.val.take into.count.val ++ [i4, i8] := by
            rw [ha1v, hav, hiv']
            have e1 : (into.words.set into.count i4).val = into.words.val.set into.count.val i4 := by
              simp
            have e2 : ((into.words.set into.count i4).set i9 i8).val =
                (into.words.val.set into.count.val i4).set i9.val i8 := by simp
            rw [e2, hi9v', show into.count.val + 2 = into.count.val + 1 + 1 by omega,
              take_set_succ _ _ _ (by simp; omega), take_set_succ _ _ _ (by omega)]
            simp
          have e4 : i4.val = 256 * p0.val + p1.val := by
            rw [hi4v, hi2v, hx0v, hx1v]; simp only [show (256#u32 : U32).val = 256 from rfl]; omega
          have e8 : i8.val = 256 * p2.val + p3.val := by
            rw [hi8v, hi6v, hx2v, hx3v]; simp only [show (256#u32 : U32).val = 256 from rfl]; omega
          simp [wordsOf, hw, e4, e8]
      · have h4v : count.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        have hne : (count != 4#usize) = true := by simpa using h4
        simp only [hne, Bool.true_or, ↓reduceIte]
        refine ⟨none, rfl, Or.inl ?_⟩
        rw [v4Words_len _ (by rw [hlen]; exact h4v)]
        rfl

theorem ipv4B_restP (s : Slice U8) (a e : Nat) (hae : a ≤ e) :
    ipv4B ((seg s a e).map octet) = v4After [] (restP s a e) := by
  rw [ipv4B_eq, show (46 : UInt8) = octet 46#u8 from rfl, splitL_octets]
  unfold v4After restP
  simp only [hae, ↓reduceIte, List.mapM_map, List.nil_append, Function.comp_def]

/-- RFC 3986 section 3.2.2 (an IPv4address ending an IPv6 literal):
`ipv4_words` appends the two words `ipv4B` reads, or refuses where the spec
refuses or would read past eight words. -/
theorem ipv4_words_spec (s : Slice U8) (a e : Usize) (into : fictionet_engine_http2.fields.Words)
    (hae : a.val ≤ e.val) (he : e.val ≤ s.val.length) (he1 : e.val < Usize.max)
    (hc : into.count.val ≤ 8) :
    ∃ r, fictionet_engine_http2.fields.ipv4_words s a e into = ok r ∧
      CapIs r ((ipv4B ((seg s a.val e.val).map octet)).map (wordsOf into ++ ·)) := by
  unfold fictionet_engine_http2.fields.ipv4_words
  rw [ipv4B_restP s a.val e.val hae]
  obtain ⟨r, hr, hcap⟩ := ipv4_words_loop_spec s e into he he1 hc _ _ 0#usize a le_rfl (by omega)
    (by simp) (by simp)
  refine ⟨r, hr, ?_⟩
  simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.map_nil] at hcap
  exact hcap

/-! ## `ipv6_side` against `ipv6SideB` -/

theorem wordsOf_empty : wordsOf { words := Array.repeat 8#usize 0#u32, count := 0#usize } = [] := by
  simp [wordsOf]

theorem hex_groups_spec (s : Slice U8) (a t : Usize) (w : fictionet_engine_http2.fields.Words)
    (hat : a.val ≤ t.val) (ht : t.val ≤ s.val.length)
    (h58 : a.val < t.val → ∃ h : t.val - 1 < s.val.length, s.val[t.val - 1] = 58#u8)
    (hc : w.count.val ≤ 8) :
    ∃ r, fictionet_engine_http2.fields.hex_groups s a t w = ok r ∧
      CapIs r (groupsAfter (wordsOf w) (restG s a.val t.val)) := by
  unfold fictionet_engine_http2.fields.hex_groups
  exact hex_groups_loop_spec s t ht _ w a le_rfl hat h58 hc

/-- A side split at ":" is its groups before the last one, then the last. -/
theorem side_split (s : Slice U8) (a e t : Nat) (he : e ≤ s.val.length) (hl : LastIs s a e t) :
    splitL [58] ((seg s a e).map octet) =
      (restG s a t).map (List.map octet) ++ [(seg s t e).map octet] := by
  rw [show (58 : UInt8) = octet 58#u8 from rfl, splitL_octets, splitOn_last s a e t he hl]
  simp [restG]

/-- RFC 3986 section 3.2.2: one side of an IPv6 literal (all of it when it
has no "::"), its groups as words, an IPv4address last where `allow`. -/
theorem ipv6_side_spec (s : Slice U8) (a e : Usize) (allow : Bool) (hae : a.val ≤ e.val)
    (he : e.val ≤ s.val.length) (he1 : e.val < Usize.max) :
    ∃ r, fictionet_engine_http2.fields.ipv6_side s a e allow = ok r ∧
      CapIs r (ipv6SideB allow ((seg s a.val e.val).map octet)) := by
  unfold fictionet_engine_http2.fields.ipv6_side
  by_cases hae' : a = e
  · simp only [hae', ↓reduceIte]
    refine ⟨_, rfl, by simp, ?_⟩
    rw [wordsOf_empty, seg_nil s _ _ le_rfl]
    rfl
  · have hlt : a.val < e.val := by
      have : a.val ≠ e.val := fun h => hae' (UScalar.eq_of_val_eq h)
      omega
    simp only [hae', ↓reduceIte]
    obtain ⟨t, ht, hl⟩ := last_group_spec s a e hae he
    have hl' := hl
    obtain ⟨hat, hte, _, hcase⟩ := hl
    obtain ⟨r1, hr1, hcap1⟩ := hex_groups_spec s a t
      { words := Array.repeat 8#usize 0#u32, count := 0#usize } hat (by omega)
      (fun h => by
        rcases hcase with h' | ⟨hb, _, h58⟩
        · omega
        · exact ⟨hb, h58⟩)
      (Nat.zero_le _)
    rw [wordsOf_empty] at hcap1
    have hz : (seg s a.val e.val).map octet ≠ [] := by
      have := seg_ne_nil s _ _ hlt he
      intro h; rw [List.map_eq_nil_iff] at h; rw [h] at this; simp at this
    rw [ipv6SideB_split allow _ hz _ _ (side_split s a.val e.val t.val he hl'), List.mapM_map]
    unfold groupsAfter at hcap1
    simp only [ht, bind_ok, hr1]
    simp only [Function.comp_def]
    cases r1 with
    | none =>
      refine ⟨none, rfl, ?_⟩
      rcases hcap1 with h | ⟨ws, h, hlong⟩
      · left
        cases hm : (restG s a.val t.val).mapM (fun p => groupB (p.map octet)) with
        | none => rfl
        | some x => rw [hm] at h; simp at h
      · cases hm : (restG s a.val t.val).mapM (fun p => groupB (p.map octet)) with
        | none => left; rfl
        | some x =>
          rw [hm] at h
          simp only [Option.map_some, Option.some.injEq, List.nil_append] at h
          subst h
          cases hb : lastB allow ((seg s t.val e.val).map octet) with
          | none => left; simp
          | some b => right; exact ⟨x.flatten ++ b, by simp, by rw [List.length_append]; omega⟩
    | some words =>
      obtain ⟨hwc, hws⟩ := hcap1
      cases hm : (restG s a.val t.val).mapM (fun p => groupB (p.map octet)) with
      | none => rw [hm] at hws; simp at hws
      | some x =>
        rw [hm] at hws
        simp only [Option.map_some, Option.some.injEq, List.nil_append] at hws
        simp only [Option.bind_eq_bind, Option.bind_some]
        obtain ⟨i, hi, hfi⟩ := find_spec s t e 46#u8 hte he
        have hcont := contains_finds s t.val e.val i.val 46#u8 he hfi
        rw [octet_46] at hcont
        simp only [hi, bind_ok]
        by_cases hdot : i.val < e.val
        · have hne : (i != e) = true := by
            simp; intro h; rw [h] at hdot; omega
          simp only [hne, ↓reduceIte]
          have hlb : lastB allow ((seg s t.val e.val).map octet) =
              if allow then ipv4B ((seg s t.val e.val).map octet) else none := by
            unfold lastB; rw [hcont]; simp [hdot]
          rw [hlb]
          cases allow with
          | false => exact ⟨none, rfl, Or.inl (by simp)⟩
          | true =>
            obtain ⟨r, hr, hcap⟩ := ipv4_words_spec s t e words hte he he1 hwc
            refine ⟨r, hr, ?_⟩
            rw [hws]
            simp only [↓reduceIte]
            cases hv : ipv4B ((seg s t.val e.val).map octet) with
            | none => rw [hv] at hcap; simpa using hcap
            | some v => rw [hv] at hcap; simpa using hcap
        · have hie : i = e := UScalar.eq_of_val_eq (by have := hfi.2.1; omega)
          simp only [hie, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hlb : lastB allow ((seg s t.val e.val).map octet) =
              (hexB ((seg s t.val e.val).map octet)).map List.singleton := by
            unfold lastB; rw [hcont]; simp [hdot]
          rw [hlb]
          obtain ⟨r, hr, hrv⟩ := hex_word_spec s t e hte he
          simp only [hr, bind_ok]
          rw [← hrv]
          cases r with
          | none => exact ⟨none, rfl, Or.inl (by simp)⟩
          | some word =>
            obtain ⟨o1, ho1, ho1v⟩ := push_word_spec words word hwc
            refine ⟨o1, ho1, ?_⟩
            cases o1 with
            | none =>
              right
              refine ⟨x.flatten ++ [word.val], by simp [List.singleton], ?_⟩
              rw [List.length_append, hws, wordsOf_length words hwc, ho1v]
              simp
            | some w' =>
              obtain ⟨_, hc', hw'⟩ := ho1v
              refine ⟨by omega, ?_⟩
              rw [hw', ← hws]
              simp [List.singleton]

/-! ## `double_colon` against `splitL [58, 58]` -/

/-- A "::" starts at `k`. -/
def Colons (s : Slice U8) (k : Nat) : Prop :=
  ∃ (h : k + 1 < s.val.length), s.val[k] = 58#u8 ∧ s.val[k + 1] = 58#u8

/-- No "::" of `s[..e]` starts in `[a, b)`. -/
def NoDc (s : Slice U8) (a b e : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → k + 1 < e → ¬ Colons s k

/-- What `double_colon` returns: the first "::" of `s[a..e]` at `r`, or
`r = e` when there is none. -/
def DcIs (s : Slice U8) (a e r : Nat) : Prop :=
  a ≤ r ∧ r ≤ e ∧ NoDc s a r e ∧ (r < e → r + 1 < e ∧ Colons s r)

theorem double_colon_loop_spec (s : Slice U8) (e : Usize) (start : Nat)
    (he : e.val ≤ s.val.length) (he1 : e.val < Usize.max) :
    ∀ (n : Nat) (at0 : Usize), e.val - at0.val ≤ n → start ≤ at0.val → at0.val ≤ e.val →
      NoDc s start at0.val e.val →
      ∃ r, fictionet_engine_http2.fields.double_colon_loop s e at0 = ok r ∧
        DcIs s start e.val r.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro at0 hn hsa hae hno
    rw [fictionet_engine_http2.fields.double_colon_loop]
    obtain ⟨i, hi, hiv⟩ := usize_add at0 1#usize (by simp; omega)
    have hiv' : i.val = at0.val + 1 := by simpa using hiv
    simp only [hi, bind_ok]
    by_cases hlt : i < e
    · have hltv : at0.val + 1 < e.val := by have := (UScalar.lt_equiv _ _).mp hlt; omega
      simp only [hlt, ↓reduceIte, sindex_ok s at0 (by omega), sindex_ok s i (by omega), bind_ok]
      by_cases hh : s.val[at0.val]'(by omega) = 58#u8 ∧ s.val[i.val]'(by omega) = 58#u8
      · have hc : (decide (s.val[at0.val]'(by omega) = 58#u8) &&
            decide (s.val[i.val]'(by omega) = 58#u8)) = true := by simp [hh.1, hh.2]
        simp only [hc, ↓reduceIte]
        refine ⟨at0, rfl, hsa, hae, hno, fun _ => ⟨hltv, by omega, hh.1, ?_⟩⟩
        have := hh.2
        simp only [hiv'] at this
        exact this
      · have hc : (decide (s.val[at0.val]'(by omega) = 58#u8) &&
            decide (s.val[i.val]'(by omega) = 58#u8)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_contra hx
          simp only [not_or, Decidable.not_not] at hx
          exact hh hx
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        apply ih (e.val - i.val) (by omega) i le_rfl (by omega) (by omega)
        intro k hk1 hk2 hk3 hcol
        by_cases hk : k = at0.val
        · subst hk
          obtain ⟨_, h1, h2⟩ := hcol
          apply hh
          refine ⟨h1, ?_⟩
          simp only [hiv']
          exact h2
        · exact hno k hk1 (by omega) hk3 hcol
    · have hge : e.val ≤ at0.val + 1 := by have := (UScalar.lt_equiv i e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨e, rfl, by omega, le_rfl, ?_, fun h => absurd h (by omega)⟩
      intro k hk1 hk2 hk3 hcol
      exact hno k hk1 (by omega) hk3 hcol

theorem double_colon_spec (s : Slice U8) (a e : Usize) (hae : a.val ≤ e.val)
    (he : e.val ≤ s.val.length) (he1 : e.val < Usize.max) :
    ∃ r, fictionet_engine_http2.fields.double_colon s a e = ok r ∧ DcIs s a.val e.val r.val := by
  unfold fictionet_engine_http2.fields.double_colon
  exact double_colon_loop_spec s e a.val he he1 _ a le_rfl le_rfl hae
    (fun k h1 h2 _ _ => absurd h2 (by omega))

/-- "::" as engine octets. -/
def dcSep : List U8 := [58#u8, 58#u8]

theorem dc_miss (s : Slice U8) (a e : Nat) (he : e ≤ s.val.length) (ha : a < e)
    (hno : a + 1 < e → ¬ Colons s a) :
    splitL dcSep (seg s a e) =
      (splitL dcSep (seg s (a + 1) e)).modifyHead ((s.val[a]'(by omega)) :: ·) := by
  rw [seg_cons s a e ha he]
  apply splitL_miss
  by_cases h1 : a + 1 < e
  · rw [seg_cons s (a + 1) e h1 he]
    simp only [dcSep, List.isPrefixOf, Bool.and_eq_false_iff]
    by_contra hx
    simp only [not_or, Bool.not_eq_false, beq_iff_eq] at hx
    exact hno h1 ⟨by omega, hx.1.symm, hx.2.1.symm⟩
  · rw [seg_nil s (a + 1) e (by omega)]
    simp [dcSep, List.isPrefixOf]

/-- With no "::" in `s[a..e]`, `splitL` gives one part. -/
theorem splitL_noDc (s : Slice U8) (e : Nat) (he : e ≤ s.val.length) :
    ∀ (n a : Nat), e - a ≤ n → a ≤ e → NoDc s a e e →
      splitL dcSep (seg s a e) = [seg s a e] := by
  intro n
  induction n with
  | zero =>
    intro a hn hae _
    rw [seg_nil s a e (by omega), splitL_nil]
  | succ n ih =>
    intro a hn hae hno
    by_cases ha : a < e
    · rw [dc_miss s a e he ha (fun h1 => hno a le_rfl ha h1),
        ih a.succ (by omega) (by omega) (fun k h1 h2 h3 => hno k (by omega) h2 h3),
        seg_cons s a e ha he]
      rfl
    · rw [seg_nil s a e (by omega), splitL_nil]

/-- At the first "::" of `s[a..e]`, at `r`, `splitL` cuts off `s[a..r]`. -/
theorem splitL_dc (s : Slice U8) (e r : Nat) (he : e ≤ s.val.length) (hr : r + 1 < e)
    (hc : Colons s r) :
    ∀ (n a : Nat), r - a ≤ n → a ≤ r → NoDc s a r e →
      splitL dcSep (seg s a e) = seg s a r :: splitL dcSep (seg s (r + 2) e) := by
  intro n
  induction n with
  | zero =>
    intro a hn har _
    have : a = r := by omega
    subst this
    obtain ⟨_, h1, h2⟩ := hc
    have hseg : seg s a e = dcSep ++ seg s (a + 2) e := by
      rw [seg_cons s a e (by omega) he, seg_cons s (a + 1) e hr he, h1, h2]
      rfl
    rw [hseg, splitL_hit _ _ (by simp [dcSep]) (by simp [dcSep, List.isPrefixOf]),
      seg_nil s a a le_rfl]
    simp [dcSep]
  | succ n ih =>
    intro a hn har hno
    by_cases ha : a < r
    · rw [dc_miss s a e he (by omega) (fun h1 => hno a le_rfl ha h1),
        ih (a + 1) (by omega) (by omega) (fun k h1 h2 h3 => hno k (by omega) h2 h3),
        seg_cons s a r ha (by omega)]
      rfl
    · exact ih a (by omega) har hno

theorem splitL_dc_octets (l : List U8) :
    splitL [58, 58] (l.map octet) = (splitL dcSep l).map (List.map octet) :=
  splitL_map octet octet_injective dcSep _ l (Nat.lt_succ_self _)

/-! ## `ipv6_words` against `ipv6B` -/

theorem arr8_length (a : Array U32 8#usize) : a.val.length = 8 := by simp

theorem ite_yes {c : Prop} [Decidable c] {α : Type} {x y : α} (h : c) :
    (if c then x else y) = x := by simp [h]

theorem ite_no {c : Prop} [Decidable c] {α : Type} {x y : α} (h : ¬ c) :
    (if c then x else y) = y := by simp [h]

/-- `ipv6_words`'s first fill loop copies the left words to the front. -/
theorem fill_left_spec (a : Array U32 8#usize) (c : Usize) (hc : c.val ≤ 8) :
    ∀ (n : Nat) (out : Array U32 8#usize) (k : Usize), c.val - k.val ≤ n → k.val ≤ c.val →
      ∃ out', fictionet_engine_http2.fields.ipv6_words_loop0 a c out k = ok out' ∧
        ∀ j (hj : j < 8), out'.val[j]'(by rw [arr8_length]; exact hj) =
          if k.val ≤ j ∧ j < c.val then a.val[j]'(by rw [arr8_length]; exact hj)
          else out.val[j]'(by rw [arr8_length]; exact hj) := by
  intro n
  induction n with
  | zero =>
    intro out k hn hkc
    rw [fictionet_engine_http2.fields.ipv6_words_loop0]
    have hlt : ¬ k < c := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨out, rfl, fun j hj => ?_⟩
    rw [ite_no (by omega)]
  | succ n ih =>
    intro out k hn hkc
    rw [fictionet_engine_http2.fields.ipv6_words_loop0]
    by_cases hlt : k < c
    · have hltv : k.val < c.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec a k (by simp; omega))
      obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (Array.update_spec out k x (by simp; omega))
      obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; scalar_tac)
      have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
      simp only [hlt, ↓reduceIte, hx, ho1, hk1, bind_ok]
      obtain ⟨out', hout, hj'⟩ := ih o1 k1 (by omega) (by omega)
      refine ⟨out', hout, fun j hj => ?_⟩
      rw [hj' j hj, hk1v', ho1v]
      simp only [Array.set_val_eq, List.getElem_set]
      by_cases hjk : j = k.val
      · subst hjk
        simp [hxv, show ¬ c.val ≤ k.val by omega]
      · have : k.val ≠ j := fun h => hjk h.symm
        simp only [this, ↓reduceIte]
        by_cases hr : k.val + 1 ≤ j ∧ j < c.val
        · rw [ite_yes hr, ite_yes ⟨by omega, hr.2⟩]
        · rw [ite_no hr, ite_no (by omega)]
    · simp only [hlt, ↓reduceIte]
      refine ⟨out, rfl, fun j hj => ?_⟩
      rw [ite_no (by have := (UScalar.lt_equiv k c).not.mp hlt; omega)]

/-- `ipv6_words`'s second fill loop copies the right words to the back. -/
theorem fill_right_spec (a : Array U32 8#usize) (c : Usize) (hc : c.val ≤ 8) :
    ∀ (n : Nat) (out : Array U32 8#usize) (k : Usize), c.val - k.val ≤ n → k.val ≤ c.val →
      ∃ out', fictionet_engine_http2.fields.ipv6_words_loop1 a c out k = ok out' ∧
        ∀ j (hj : j < 8), out'.val[j]'(by rw [arr8_length]; exact hj) =
          if 8 - c.val + k.val ≤ j then a.val[j - (8 - c.val)]'(by rw [arr8_length]; omega)
          else out.val[j]'(by rw [arr8_length]; exact hj) := by
  intro n
  induction n with
  | zero =>
    intro out k hn hkc
    rw [fictionet_engine_http2.fields.ipv6_words_loop1]
    have hlt : ¬ k < c := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨out, rfl, fun j hj => ?_⟩
    rw [ite_no (by omega)]
  | succ n ih =>
    intro out k hn hkc
    rw [fictionet_engine_http2.fields.ipv6_words_loop1]
    by_cases hlt : k < c
    · have hltv : k.val < c.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec a k (by simp; omega))
      obtain ⟨i2, hi2, hi2v⟩ := usize_sub 8#usize c (by simpa using hc)
      have hi2v' : i2.val = 8 - c.val := by simpa using hi2v
      obtain ⟨i3, hi3, hi3v⟩ := usize_add i2 k (by scalar_tac)
      have hi3v' : i3.val = 8 - c.val + k.val := by rw [hi3v, hi2v']
      obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (Array.update_spec out i3 x (by simp; omega))
      obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; scalar_tac)
      have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
      simp only [hlt, ↓reduceIte, hx, hi2, hi3, ho1, hk1, bind_ok]
      obtain ⟨out', hout, hj'⟩ := ih o1 k1 (by omega) (by omega)
      refine ⟨out', hout, fun j hj => ?_⟩
      rw [hj' j hj, hk1v', ho1v]
      simp only [Array.set_val_eq, List.getElem_set, hi3v']
      by_cases hjk : j = 8 - c.val + k.val
      · subst hjk
        simp only [show ¬ 8 - c.val + (k.val + 1) ≤ 8 - c.val + k.val by omega, ↓reduceIte,
          le_refl, hxv]
        congr 1; omega
      · have : 8 - c.val + k.val ≠ j := fun h => hjk h.symm
        simp only [this, ↓reduceIte]
        by_cases hr : 8 - c.val + (k.val + 1) ≤ j
        · rw [ite_yes hr, ite_yes (by omega)]
        · rw [ite_no hr, ite_no (by omega)]
    · simp only [hlt, ↓reduceIte]
      refine ⟨out, rfl, fun j hj => ?_⟩
      rw [ite_no (by have := (UScalar.lt_equiv k c).not.mp hlt; omega)]

/-- The words of a `Words`, by index. -/
theorem wordsOf_getElem (w : fictionet_engine_http2.fields.Words) (hc : w.count.val ≤ 8) (j : Nat)
    (hj : j < (wordsOf w).length) :
    (wordsOf w)[j] = (w.words.val[j]'(by rw [wordsOf_length w hc] at hj; rw [arr8_length]; omega)).val := by
  simp [wordsOf]

/-- RFC 3986 section 3.2.2: the eight words of an IPv6 literal, "::"
standing for the missing ones, as `ipv6B` reads them. -/
theorem ipv6_words_spec (s : Slice U8) (a e : Usize) (hae : a.val ≤ e.val)
    (he : e.val ≤ s.val.length) (he2 : e.val + 2 ≤ Usize.max) :
    ∃ r, fictionet_engine_http2.fields.ipv6_words s a e = ok r ∧
      r.map (fun w => w.val.map (·.val)) = ipv6B ((seg s a.val e.val).map octet) := by
  unfold fictionet_engine_http2.fields.ipv6_words
  obtain ⟨at0, hat, h1, h2, hno, hhit⟩ := double_colon_spec s a e hae he (by omega)
  simp only [hat, bind_ok]
  unfold ipv6B
  rw [splitL_dc_octets]
  by_cases hend : at0 = e
  · have hv : at0.val = e.val := by rw [hend]
    simp only [hend, ↓reduceIte]
    have hno' : NoDc s a.val e.val e.val := by have h := hno; rw [hv] at h; exact h
    rw [splitL_noDc s e.val he _ a.val le_rfl hae hno']
    simp only [List.map_cons, List.map_nil]
    obtain ⟨r, hr, hcap⟩ := ipv6_side_spec s a e true hae he (by omega)
    simp only [hr, bind_ok]
    cases r with
    | none =>
      refine ⟨none, rfl, ?_⟩
      rcases hcap with h | ⟨ws, h, hl⟩
      · simp [h]
      · simp only [h, Option.bind_eq_bind, Option.bind_some, Option.map_none]
        rw [ite_no (by simp; omega)]
    | some w =>
      obtain ⟨hwc, hws⟩ := hcap
      simp only [hws, Option.bind_eq_bind, Option.bind_some, wordsOf_length w hwc, beq_iff_eq]
      by_cases h8 : w.count = 8#usize
      · have h8v : w.count.val = 8 := by rw [h8]; rfl
        simp only [h8, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        simp [wordsOf, h8v]
      · have h8v : w.count.val ≠ 8 := fun h => h8 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp only [h8, ↓reduceIte, h8v]
        exact ⟨none, rfl, rfl⟩
  · have hlt : at0.val < e.val := by
      have : at0.val ≠ e.val := fun h => hend (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨hr1, hcol⟩ := hhit hlt
    simp only [hend, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := usize_add at0 2#usize (by simp; omega)
    have hiv' : i.val = at0.val + 2 := by simpa using hiv
    obtain ⟨i1, hi1, hi1a, hi1e, hno2, hhit2⟩ := double_colon_spec s i e (by omega) he (by omega)
    rw [splitL_dc s e.val at0.val he hr1 hcol _ a.val le_rfl h1 hno]
    simp only [hi, bind_ok, hi1]
    by_cases hend2 : i1 = e
    · have hv2 : i1.val = e.val := by rw [hend2]
      simp only [hend2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hno2' : NoDc s i.val e.val e.val := by have h := hno2; rw [hv2] at h; exact h
      rw [← hiv', splitL_noDc s e.val he _ i.val le_rfl (by omega) hno2']
      simp only [List.map_cons, List.map_nil]
      obtain ⟨r, hr, hcap⟩ := ipv6_side_spec s a at0 false h1 (by omega) (by omega)
      simp only [hr, bind_ok]
      cases r with
      | none =>
        refine ⟨none, rfl, ?_⟩
        rcases hcap with h | ⟨ws, h, hl⟩
        · simp [h]
        · simp only [h, Option.bind_eq_bind, Option.bind_some, Option.map_none]
          cases ipv6SideB true ((seg s i.val e.val).map octet) with
          | none => rfl
          | some rr =>
            simp only [Option.bind_some]
            rw [ite_no (by omega)]
      | some w =>
        obtain ⟨hwc, hws⟩ := hcap
        obtain ⟨r2, hr2, hcap2⟩ := ipv6_side_spec s i e true (by omega) he (by omega)
        simp only [hws, Option.bind_eq_bind, Option.bind_some, hr2, bind_ok]
        cases r2 with
        | none =>
          refine ⟨none, rfl, ?_⟩
          rcases hcap2 with h | ⟨ws, h, hl⟩
          · simp [h]
          · simp only [h, Option.bind_some, Option.map_none]
            rw [ite_no (by rw [wordsOf_length w hwc]; omega)]
        | some w1 =>
          obtain ⟨hwc1, hws1⟩ := hcap2
          simp only [hws1, Option.bind_some, wordsOf_length w hwc, wordsOf_length w1 hwc1]
          obtain ⟨i2, hi2, hi2v⟩ := usize_add w.count w1.count (by scalar_tac)
          simp only [hi2, bind_ok]
          by_cases hge : i2 ≥ 8#usize
          · have hgev : 8 ≤ i2.val := (UScalar.le_equiv _ _).mp hge
            simp only [hge, ↓reduceIte]
            refine ⟨none, rfl, ?_⟩
            rw [ite_no (by omega)]
            rfl
          · have hgev : i2.val < 8 := by
              have := (UScalar.le_equiv 8#usize i2).not.mp hge; simp at this; omega
            have hsum : w.count.val + w1.count.val < 8 := by omega
            have hlw := wordsOf_length w hwc
            have hlw1 := wordsOf_length w1 hwc1
            simp only [hge, ↓reduceIte]
            obtain ⟨o1, ho1, ho1v⟩ := fill_left_spec w.words w.count hwc _ (Array.repeat 8#usize 0#u32)
              0#usize le_rfl (by simp)
            obtain ⟨o2, ho2, ho2v⟩ := fill_right_spec w1.words w1.count hwc1 _ o1 0#usize le_rfl
              (by simp)
            simp only [ho1, ho2, bind_ok]
            refine ⟨_, rfl, ?_⟩
            rw [ite_yes (by omega)]
            simp only [Option.map_some, Option.some.injEq]
            apply List.ext_getElem
            · simp [wordsOf_length w hwc, wordsOf_length w1 hwc1]; omega
            · intro j hj1 hj2
              have hj : j < 8 := by simpa using hj1
              rw [List.getElem_map, ho2v j hj, ho1v j hj]
              simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, Nat.zero_le,
                true_and]
              by_cases hr : 8 - w1.count.val ≤ j
              · rw [ite_yes hr, List.getElem_append_right (by
                    simp only [List.length_append, List.length_replicate, hlw]; omega),
                  wordsOf_getElem w1 hwc1]
                congr 2
                simp only [List.length_append, List.length_replicate, hlw]
                omega
              · rw [ite_no hr, List.getElem_append_left (by
                    simp only [List.length_append, List.length_replicate, hlw]; omega)]
                by_cases hl : j < w.count.val
                · rw [ite_yes hl, List.getElem_append_left (by simp only [hlw]; omega),
                    wordsOf_getElem w hwc]
                · rw [ite_no hl, List.getElem_append_right (by simp only [hlw]; omega)]
                  simp only [List.getElem_replicate,
                    show (Array.repeat 8#usize 0#u32).val = List.replicate 8 0#u32 from rfl]
                  rfl
    · have hne : (i1 != e) = true := by simpa using hend2
      simp only [hne, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      have hlt2 : i1.val < e.val := by
        have : i1.val ≠ e.val := fun h => hend2 (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨hr2, hcol2⟩ := hhit2 hlt2
      rw [← hiv', splitL_dc s e.val i1.val he hr2 hcol2 _ i.val le_rfl hi1a hno2]
      have := splitL_ne_nil dcSep (seg s (i1.val + 2) e.val)
      cases hX : splitL dcSep (seg s (i1.val + 2) e.val) with
      | nil => exact absurd hX this
      | cons x xs => simp

end Http2EngineIpv6

#print axioms Http2EngineIpv6.hex_word_spec
#print axioms Http2EngineIpv6.push_word_spec
#print axioms Http2EngineIpv6.ipv6SideB_split
#print axioms Http2EngineIpv6.last_group_spec
#print axioms Http2EngineIpv6.splitOn_last
#print axioms Http2EngineIpv6.hex_groups_loop_spec
#print axioms Http2EngineIpv6.ipv4_words_spec
#print axioms Http2EngineIpv6.ipv6_side_spec
#print axioms Http2EngineIpv6.double_colon_spec
#print axioms Http2EngineIpv6.ipv6_words_spec
