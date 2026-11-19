import Http2EngineOrigin
import Http2EngineLength

/-! # The port of an origin key, and hexadecimal words in scratch

RFC 3986 section 6.2.3, the port half of `originKey` (`keyB` in
`Http2EngineOriginSpec`): an empty port or the scheme's default port is
dropped, another decimal port is kept as `toString` of its number, and a
port that is not a number leaves the key as the whole normalized authority.

- `toString_num`: `ascii (toString n)` of a digit string's number is the
  string less its leading zeros, or "0" when nothing is left.
- `port_kind_spec`: `fields::port_kind` against `keyB`'s `defaultPort`
  and `decimal p` (`PortIs`).
- `put_hex_spec`: `fields::put_hex` writes `ascii (hexText v)` (RFC 4291
  section 2.2), as `keyB`'s IPv6 words need; `hexText_length`: a 16-bit
  word takes one to four digits.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineUri Http2EngineLength
open Http2EngineOriginSpec Http2EngineOrigin

namespace Http2EnginePort

/-! ## Decimal strings -/

theorem ascii_toString (n : Nat) :
    Http2Spec.Interface.ascii (toString n) = (Nat.toDigits 10 n).flatMap String.utf8EncodeChar := by
  rw [Nat.toString_eq_ofList_toDigits, ascii_ofList]

/-- The UTF-8 of one decimal digit is its ASCII code. -/
theorem enc_digitChar (d : Nat) (h : d < 10) :
    String.utf8EncodeChar (Nat.digitChar d) = [UInt8.ofNat (48 + d)] := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem enc_digit (d : Nat) (h : d < 10) :
    (Nat.toDigits 10 d).flatMap String.utf8EncodeChar = [UInt8.ofNat (48 + d)] := by
  rw [Nat.toDigits_of_lt_base h, List.flatMap_singleton, enc_digitChar d h]

theorem num_snoc (q : List U8) (x : U8) (acc : Nat) :
    num acc (q ++ [x]) = num acc q * 10 + x.val - 48 := by
  simp only [num, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem octet_digit (x : U8) (h : isDigit x = true) : UInt8.ofNat (48 + (x.val - 48)) = octet x := by
  have := digit_of x h
  simp only [octet]; congr 1; omega

/-- A digit string with no leading zero is `toString` of its number. -/
theorem toString_num_pos (p : List U8) (hd : p.all isDigit = true) (hn : NoLead p) (hne : p ≠ []) :
    Http2Spec.Interface.ascii (toString (num 0 p)) = p.map octet := by
  rw [ascii_toString]
  induction p using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton q x ih =>
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hd
    have hx := digit_of x hd.2
    rw [num_snoc, List.map_append, List.map_singleton]
    have hsum : num 0 q * 10 + x.val - 48 = 10 * num 0 q + (x.val - 48) := by omega
    rw [hsum]
    by_cases hq : q = []
    · subst hq
      simp only [num_nil, Nat.mul_zero, Nat.zero_add, List.map_nil, List.nil_append]
      rw [enc_digit _ (by omega), octet_digit x hd.2]
    · have hnq : NoLead q := by
        intro y hy; apply hn y
        cases q with
        | nil => exact absurd rfl hq
        | cons a l => simpa using hy
      have hpos : 0 < num 0 q := by
        cases q with
        | nil => exact absurd rfl hq
        | cons a l =>
          have := num_ge a l hd.1 (hnq a rfl)
          have : 1 ≤ 10 ^ l.length := Nat.one_le_pow _ _ (by omega)
          omega
      rw [← Nat.toDigits_append_toDigits (by omega) hpos (by omega), List.flatMap_append,
        ih hd.1 hnq hq, enc_digit _ (by omega), octet_digit x hd.2]

/-- RFC 3986 section 6.2.3 (`originKey`'s `toString` of the port): the
significant digits, or "0" when there are none. -/
theorem toString_num (q : List U8) (hd : q.all isDigit = true) (hn : NoLead q) :
    Http2Spec.Interface.ascii (toString (num 0 q)) = if q = [] then [48] else q.map octet := by
  split
  · rename_i h; subst h; rw [num_nil, ascii_toString, enc_digit 0 (by omega)]; rfl
  · exact toString_num_pos q hd hn ‹_›

/-! ## `port_kind`: RFC 3986 section 6.2.3 -/

/-- `keyB`'s `defaultPort` of the port octets `p`, with `http` and `https`
standing for `lower scheme == ascii "http"` and `... "https"`. -/
def defaultPort (http https : Bool) (p : List UInt8) : Bool :=
  p.isEmpty || (http && Http2Spec.Interface.decimal p == some 80) ||
    (https && Http2Spec.Interface.decimal p == some 443)

/-- What `port_kind` says about the port `s[port..e]`: `Default` exactly
when `keyB` drops it; `Number f` for another decimal port, whose number is
that of its significant digits `s[f..e]`; `Other` when it is no number. -/
def PortIs (s : Slice U8) (port e : Nat) (http https : Bool) :
    fictionet_engine_http2.fields.Port → Prop
  | .Default => defaultPort http https ((seg s port e).map octet) = true
  | .Number f => defaultPort http https ((seg s port e).map octet) = false ∧ port ≤ f.val ∧
      f.val ≤ e ∧ Http2Spec.Interface.decimal ((seg s port e).map octet) = some (num 0 (seg s f.val e)) ∧
      (seg s f.val e).all isDigit = true ∧ NoLead (seg s f.val e)
  | .Other => defaultPort http https ((seg s port e).map octet) = false ∧
      Http2Spec.Interface.decimal ((seg s port e).map octet) = none

theorem u32_max_val : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

theorem port_kind_loop_spec (s : Slice U8) (e : Usize) (he : e.val ≤ s.val.length) :
    ∀ (n : Nat) (value : U32) (k : Usize), e.val - k.val ≤ n → k.val ≤ e.val →
      (seg s k.val e.val).all isDigit = true →
      (value.val + 1) * 10 ^ (e.val - k.val) ≤ 1000 →
      ∃ r : U32, fictionet_engine_http2.fields.port_kind_loop s e value k = ok r ∧
        r.val = num value.val (seg s k.val e.val) := by
  intro n
  induction n with
  | zero =>
    intro value k hn hke _ _
    rw [fictionet_engine_http2.fields.port_kind_loop]
    have hlt : ¬ k < e := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨value, rfl, by rw [seg_nil s _ _ (by omega)]; rfl⟩
  | succ n ih =>
    intro value k hn hke hd hroom
    rw [fictionet_engine_http2.fields.port_kind_loop]
    by_cases hlt : k < e
    · have hltv : k.val < e.val := (UScalar.lt_equiv _ _).mp hlt
      have hs : s.val.length ≤ Usize.max := s.property
      have hcons := seg_cons s _ _ hltv he
      rw [hcons] at hd ⊢
      simp only [List.all_cons, Bool.and_eq_true] at hd
      have hx := digit_of _ hd.1
      obtain ⟨m, hm⟩ : ∃ m, e.val - k.val = m + 1 := ⟨e.val - k.val - 1, by omega⟩
      rw [hm, Nat.pow_succ] at hroom
      have hP : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by omega)
      have h1 : (value.val + 1) * 10 ≤ 1000 :=
        le_trans (Nat.mul_le_mul_left _ (by omega : 10 ≤ 10 ^ m * 10)) hroom
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.mul_spec (x := value) (y := 10#u32)
        (by simp [u32_max_val]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := s.val[k.val]'(by omega))
        (y := 48#u8) (by simp; omega))
      have hi3 : (UScalar.cast .U32 i2).val = s.val[k.val].val - 48 := by
        rw [UScalar.cast_val_eq]; simp [hi2v.1]; omega
      obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := UScalar.cast .U32 i2)
        (by simp only [hi3, hiv]; simp [u32_max_val]; omega))
      obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; omega)
      have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
      have hv1' : v1.val = value.val * 10 + (s.val[k.val].val - 48) := by
        rw [hv1v, hiv, hi3]; simp
      obtain ⟨r, hr, hrv⟩ := ih v1 k1 (by omega) (by omega) (by rw [hk1v']; exact hd.2) (by
        rw [hk1v', show e.val - (k.val + 1) = m by omega, hv1']
        calc (value.val * 10 + (s.val[k.val].val - 48) + 1) * 10 ^ m
            ≤ ((value.val + 1) * 10) * 10 ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = (value.val + 1) * (10 ^ m * 10) := by
            rw [Nat.mul_assoc, Nat.mul_comm 10 (10 ^ m)]
          _ ≤ 1000 := hroom)
      refine ⟨r, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, hi, bind_ok, sindex_ok s k (by omega), hi2, lift, hv1, hk1]
        exact hr
      · rw [hrv, hk1v', hv1', num_cons]
        congr 1; omega
    · have hge : e.val ≤ k.val := by have := (UScalar.lt_equiv k e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      exact ⟨value, rfl, by rw [seg_nil s _ _ hge]; rfl⟩

theorem num_big (l : List U8) (hd : l.all isDigit = true) (hn : NoLead l) (h4 : 4 ≤ l.length) :
    1000 ≤ num 0 l := by
  cases l with
  | nil => simp at h4
  | cons y ys =>
    have := num_ge y ys hd (hn y rfl)
    have : 10 ^ 3 ≤ 10 ^ ys.length := Nat.pow_le_pow_right (by omega) (by simp at h4; omega)
    omega

/-- RFC 3986 section 6.2.3: `port_kind` decides `keyB`'s port case. -/
theorem port_kind_spec (s : Slice U8) (port e : Usize) (http https : Bool)
    (hpe : port.val ≤ e.val) (he : e.val ≤ s.val.length) :
    ∃ k, fictionet_engine_http2.fields.port_kind s port e http https = ok k ∧
      PortIs s port.val e.val http https k := by
  unfold fictionet_engine_http2.fields.port_kind
  by_cases hpe' : port = e
  · subst hpe'
    refine ⟨.Default, by simp, ?_⟩
    simp only [PortIs, defaultPort]
    rw [seg_nil s _ _ le_rfl]; rfl
  · have hlt : port.val < e.val := by
      have : port.val ≠ e.val := fun h => hpe' (UScalar.eq_of_val_eq h); omega
    have hne := seg_ne_nil s _ _ hlt he
    simp only [hpe', ↓reduceIte, digits_spec s port e he, bind_ok]
    by_cases hd : (seg s port.val e.val).all isDigit = true
    · obtain ⟨f, hf, hpf, hfe, hnum, hlead, hdig⟩ := significant_spec s port e hpe he
      have hdf := hdig hd
      have hdec := decimal_seg s _ _ hlt he hd
      rw [hnum] at hdec
      obtain ⟨i, hi, hiv⟩ := usize_sub e f hfe
      simp only [hd, ↓reduceIte, hf, bind_ok, hi]
      by_cases h3 : i ≤ 3#usize
      · have h3v : e.val - f.val ≤ 3 := by
          have := (UScalar.le_equiv _ _).mp h3; simp at this; omega
        obtain ⟨r, hr, hrv⟩ := port_kind_loop_spec s e he _ 0#u32 f le_rfl hfe hdf (by
          rw [show (0#u32 : U32).val = 0 from rfl, Nat.zero_add, Nat.one_mul]
          calc 10 ^ (e.val - f.val) ≤ 10 ^ 3 := Nat.pow_le_pow_right (by omega) h3v
            _ = 1000 := rfl)
        simp only [h3, ↓reduceIte, hr, bind_ok]
        have hrv' : r.val = num 0 (seg s f.val e.val) := by simpa using hrv
        have h80 : decide (r = 80#u32) =
            (Http2Spec.Interface.decimal ((seg s port.val e.val).map octet) == some 80) := by
          rw [hdec, ← hrv']
          by_cases h : r = 80#u32
          · subst h; simp
          · have : r.val ≠ 80 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
            simp [h, this]
        have h443 : decide (r = 443#u32) =
            (Http2Spec.Interface.decimal ((seg s port.val e.val).map octet) == some 443) := by
          rw [hdec, ← hrv']
          by_cases h : r = 443#u32
          · subst h; simp
          · have : r.val ≠ 443 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
            simp [h, this]
        have hdef : defaultPort http https ((seg s port.val e.val).map octet) =
            ((http && decide (r = 80#u32)) || (https && decide (r = 443#u32))) := by
          simp only [defaultPort, List.isEmpty_map, hne, Bool.false_or, h80, h443]
        by_cases hc : ((http && decide (r = 80#u32)) || (https && decide (r = 443#u32))) = true
        · simp only [hc, ↓reduceIte]
          exact ⟨_, rfl, by simp only [PortIs]; rw [hdef]; exact hc⟩
        · simp only [Bool.not_eq_true] at hc
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, by rw [hdef]; exact hc, hpf, hfe, hdec, hdf, hlead⟩
      · have h4 : 4 ≤ (seg s f.val e.val).length := by
          have := (UScalar.le_equiv i 3#usize).not.mp h3; simp at this
          rw [seg_length s _ _ he]; omega
        have hbig := num_big _ hdf hlead h4
        simp only [h3, ↓reduceIte]
        refine ⟨_, rfl, ?_, hpf, hfe, hdec, hdf, hlead⟩
        simp only [defaultPort, List.isEmpty_map, hne, hdec, Bool.false_or]
        have h80 : (some (num 0 (seg s f.val e.val)) == some 80) = false := by simp; omega
        have h443 : (some (num 0 (seg s f.val e.val)) == some 443) = false := by simp; omega
        simp [h80, h443]
    · simp only [Bool.not_eq_true] at hd
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hdec : Http2Spec.Interface.decimal ((seg s port.val e.val).map octet) = none := by
        rw [decimal_octets, hd]; simp
      refine ⟨_, rfl, ?_, hdec⟩
      simp [defaultPort, hne, hdec]

/-! ## `put_hex`: `hexText` of a number into scratch -/

/-- The hexadecimal digits of `v` from place `16 ^ j` down to the units. -/
def hexFrom : Nat → Nat → List Nat
  | 0, v => [v % 16]
  | j + 1, v => hexFrom j (v / 16) ++ [v % 16]

theorem hexFrom_top : ∀ (j v : Nat),
    hexFrom (j + 1) v = (v / 16 ^ (j + 1) % 16) :: hexFrom j v
  | 0, v => by simp [hexFrom]
  | j + 1, v => by
    rw [hexFrom, hexFrom_top j (v / 16), hexFrom, Nat.div_div_eq_div_mul,
      Nat.pow_succ 16 (j + 1), Nat.mul_comm 16 (16 ^ (j + 1))]
    rfl

theorem hexFrom_length : ∀ (j v : Nat), (hexFrom j v).length = j + 1
  | 0, _ => rfl
  | j + 1, v => by rw [hexFrom, List.length_append, hexFrom_length j]; rfl

theorem hexFrom_lt : ∀ (j v : Nat), ∀ d ∈ hexFrom j v, d < 16
  | 0, v => by simp [hexFrom]; omega
  | j + 1, v => by
    intro d hd
    simp only [hexFrom, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hexFrom_lt j _ d hd
    · omega

/-- The digits read back in base 16 are the number. -/
theorem hexFrom_value : ∀ (j v : Nat), v < 16 ^ (j + 1) →
    (hexFrom j v).foldl (fun n d => 16 * n + d) 0 = v
  | 0, v, h => by simp [hexFrom]; omega
  | j + 1, v, h => by
    rw [hexFrom, List.foldl_append, hexFrom_value j (v / 16) (by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact h)]
    simp only [List.foldl_cons, List.foldl_nil]
    omega

/-- `Nat.toDigits 16 v` has the digits of `v` from its highest place `16 ^ j`. -/
theorem toDigits_hexFrom : ∀ (j v : Nat), (16 ^ j ≤ v ∨ j = 0) → v < 16 ^ (j + 1) →
    Nat.toDigits 16 v = (hexFrom j v).map Nat.digitChar
  | 0, v, _, h => by
    simp only [Nat.zero_add, Nat.pow_one] at h
    simp [hexFrom, Nat.toDigits_of_lt_base h, Nat.mod_eq_of_lt h]
  | j + 1, v, hlo, hhi => by
    have hlo' : 16 ^ (j + 1) ≤ v := by rcases hlo with h | h; exact h; omega
    have h16 : 16 ≤ v := le_trans (by
      rw [Nat.pow_succ]; have : 1 ≤ 16 ^ j := Nat.one_le_pow _ _ (by omega); omega) hlo'
    rw [Nat.toDigits_of_base_le (by omega) h16, hexFrom, List.map_append]
    rw [toDigits_hexFrom j (v / 16) (Or.inl ?_) ?_]
    · rfl
    · rw [Nat.le_div_iff_mul_le (by omega), ← Nat.pow_succ]; exact hlo'
    · rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]; exact hhi

/-- Every number has a highest hexadecimal place. -/
theorem hex_place : ∀ v : Nat, ∃ j, (16 ^ j ≤ v ∨ j = 0) ∧ v < 16 ^ (j + 1) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h : v < 16
    · exact ⟨0, Or.inr rfl, by simpa using h⟩
    · obtain ⟨j, hlo, hhi⟩ := ih (v / 16) (by omega)
      refine ⟨j + 1, Or.inl ?_, ?_⟩
      · rcases hlo with hlo | rfl
        · rw [Nat.pow_succ]
          have := (Nat.le_div_iff_mul_le (by omega : 0 < 16)).mp hlo
          exact this
        · simp; omega
      · rw [Nat.pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by omega)).mp hhi

/-- The octet `hexText` writes for a digit below 16: "0" to "9", "a" to "f". -/
def hexOctet (d : Nat) : UInt8 := UInt8.ofNat (if d < 10 then 48 + d else 87 + d)

/-- The octets `put_hex` writes for the digits `ds`. -/
def hexOctets (ds : List Nat) : List UInt8 := ds.map hexOctet

theorem enc_hexChar (d : Nat) (h : d < 16) :
    String.utf8EncodeChar (Nat.digitChar d) = [hexOctet d] := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem enc_hexs : ∀ ds : List Nat, (∀ d ∈ ds, d < 16) →
    ds.flatMap (fun d => String.utf8EncodeChar (Nat.digitChar d)) = hexOctets ds
  | [], _ => rfl
  | d :: ds, h => by
    rw [List.flatMap_cons, enc_hexChar d (h d List.mem_cons_self),
      enc_hexs ds (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem ascii_hexFrom (j v : Nat) (hlo : 16 ^ j ≤ v ∨ j = 0) (hhi : v < 16 ^ (j + 1)) :
    Http2Spec.Interface.ascii (Http2Spec.Interface.hexText v) = hexOctets (hexFrom j v) := by
  rw [Http2Spec.Interface.hexText, ascii_ofList, toDigits_hexFrom j v hlo hhi, List.flatMap_map]
  exact enc_hexs _ (hexFrom_lt j v)

/-- A 16-bit word takes one to four hexadecimal digits. -/
theorem hexText_length (v : Nat) (h : v < 65536) :
    1 ≤ (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText v)).length ∧
      (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText v)).length ≤ 4 := by
  obtain ⟨j, hlo, hhi⟩ := hex_place v
  rw [ascii_hexFrom j v hlo hhi, hexOctets, List.length_map, hexFrom_length]
  refine ⟨by omega, ?_⟩
  rcases hlo with hlo | hlo
  · by_contra hc
    have : 16 ^ 4 ≤ 16 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · omega

theorem u64_max_v : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]

theorem hex_char_spec (d : U8) (h : d.val < 16) :
    ∃ c, fictionet_engine_http2.fields.hex_char d = ok c ∧ octet c = hexOctet d.val := by
  unfold fictionet_engine_http2.fields.hex_char
  have h8 : U8.max = 255 := by simp [U8.max, U8.numBits]
  by_cases hd : d < 10#u8
  · have hv : d.val < 10 := by simpa [UScalar.lt_equiv] using hd
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := d) (y := 48#u8) (by simp [h8]; omega))
    refine ⟨c, by simp only [hd, ↓reduceIte, hc], ?_⟩
    apply UInt8.toNat_inj.mp
    rw [octet_toNat, hcv]
    simp [hexOctet, hv]; omega
  · have hv : ¬ d.val < 10 := by simpa [UScalar.lt_equiv] using hd
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := d) (y := 87#u8) (by simp [h8]; omega))
    refine ⟨c, by simp only [hd, ↓reduceIte, hc], ?_⟩
    apply UInt8.toNat_inj.mp
    rw [octet_toNat, hcv]
    simp [hexOctet, hv]; omega

theorem put_hex_loop0_spec (value : U64) (hv : value.val < 2 ^ 32) :
    ∀ (n : Nat) (place : U64) (j : Nat), value.val + 1 - place.val ≤ n → place.val = 16 ^ j →
      (16 ^ j ≤ value.val ∨ j = 0) →
      ∃ (r : U64) (J : Nat), fictionet_engine_http2.fields.put_hex_loop0 value place = ok r ∧
        r.val = 16 ^ J ∧ (16 ^ J ≤ value.val ∨ J = 0) ∧ value.val < 16 ^ (J + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro place j hn hp hlo
    rw [fictionet_engine_http2.fields.put_hex_loop0]
    have hpv : place.val ≤ value.val ∨ j = 0 := by rw [hp]; exact hlo
    have hp1 : 1 ≤ place.val := by rw [hp]; exact Nat.one_le_pow _ _ (by omega)
    have hple : place.val ≤ value.val + 1 := by rcases hpv with h | h <;> [omega; (subst h; simp at hp; omega)]
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.mul_spec (x := place) (y := 16#u64)
      (by simp [u64_max_v]; omega))
    have hiv' : i.val = place.val * 16 := by simpa using hiv
    simp only [hi, bind_ok]
    by_cases hle : i ≤ value
    · have hlev : place.val * 16 ≤ value.val := by rw [← hiv']; exact (UScalar.le_equiv _ _).mp hle
      simp only [hle, ↓reduceIte]
      exact ih (value.val + 1 - i.val) (by omega) i (j + 1) le_rfl
        (by rw [hiv', hp, Nat.pow_succ]) (Or.inl (by rw [Nat.pow_succ, ← hp]; exact hlev))
    · have hgt : value.val < place.val * 16 := by
        have := (UScalar.le_equiv i value).not.mp hle; omega
      simp only [hle, ↓reduceIte]
      exact ⟨place, j, rfl, hp, hlo, by rw [Nat.pow_succ, ← hp]; exact hgt⟩

/-- One turn of `put_hex`'s second loop: the digit at `place`. -/
theorem put_hex_head (value place : U64) (out : Usize) (s : Slice U8) (hp : 0 < place.val)
    (hroom : out.val < s.val.length) :
    ∃ (b : U8) (n1 : Usize) (s1 : Slice U8) (place1 : U64),
      fictionet_engine_http2.fields.put_hex_loop1 s value place out =
        fictionet_engine_http2.fields.put_hex_loop1 s1 value place1 n1 ∧
      octet b = hexOctet (value.val / place.val % 16) ∧ place1.val = place.val / 16 ∧
      n1.val = out.val + 1 ∧ Wrote s s1 out.val [b] := by
  rw [fictionet_engine_http2.fields.put_hex_loop1]
  have hgt : place > 0#u64 := by rw [gt_iff_lt, UScalar.lt_equiv]; simpa using hp
  obtain ⟨i, hi, hiv⟩ := UScalar.div_spec value (y := place) (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.rem_spec i (y := 16#u64) (by simp))
  have hi1' : i1.val = value.val / place.val % 16 := by rw [hi1v, hiv]; simp
  have hlt : i1.val < 16 := by rw [hi1']; omega
  have hc : (UScalar.cast .U8 i1).val = i1.val := by
    rw [UScalar.cast_val_eq]; simp; omega
  obtain ⟨i3, hi3, hi3v⟩ := hex_char_spec (UScalar.cast .U8 i1) (by rw [hc]; exact hlt)
  obtain ⟨n1, s1, hp1, hn1, w1⟩ := put_spec s out i3 hroom
  obtain ⟨p1, hp1', hp1v⟩ := UScalar.div_spec place (y := 16#u64) (by simp)
  refine ⟨i3, n1, s1, p1, ?_, ?_, by rw [hp1v]; simp, by simpa using hn1, w1⟩
  · simp only [hgt, ↓reduceIte, hi, bind_ok, hi1, lift, hi3, hp1, hp1']
    rfl
  · rw [hi3v, hc, hi1']

theorem put_hex_loop1_spec (value : U64) :
    ∀ (j : Nat) (place : U64) (out : Usize) (s : Slice U8), place.val = 16 ^ j →
      out.val + (j + 1) ≤ s.val.length →
      ∃ w, Puts (fictionet_engine_http2.fields.put_hex_loop1 s value place out) s out.val w ∧
        w.map octet = hexOctets (hexFrom j value.val) := by
  intro j
  induction j with
  | zero =>
    intro place out s hp hroom
    obtain ⟨b, n1, s1, p1, he, hb, hp1, hn1, w1⟩ :=
      put_hex_head value place out s (by rw [hp]; simp) (by omega)
    rw [he, fictionet_engine_http2.fields.put_hex_loop1]
    have hz : ¬ p1 > 0#u64 := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp [hp1, hp]
    simp only [hz, ↓reduceIte]
    refine ⟨[b], ⟨n1, s1, rfl, by simpa using hn1, w1⟩, ?_⟩
    simp [hb, hp, hexOctets, hexFrom]
  | succ j ih =>
    intro place out s hp hroom
    obtain ⟨b, n1, s1, p1, he, hb, hp1, hn1, w1⟩ :=
      put_hex_head value place out s (by rw [hp]; exact Nat.pow_pos (by omega))
        (by omega)
    have hp1' : p1.val = 16 ^ j := by rw [hp1, hp, Nat.pow_succ]; simp
    obtain ⟨w, ⟨n2, s2, hr, hn2, w2⟩, hw⟩ := ih p1 n1 s1 hp1' (by rw [w1.1, hn1]; omega)
    rw [he]
    refine ⟨b :: w, ⟨n2, s2, hr, by rw [hn2, hn1]; simp; omega,
      wrote_cons s s1 s2 _ _ _ w1 (by rw [← hn1]; exact w2)⟩, ?_⟩
    rw [List.map_cons, hw, hb, hexFrom_top, ← hp]
    rfl

/-- RFC 4291 section 2.2 and `canonicalHost`: `put_hex` writes
`ascii (hexText v)`. -/
theorem put_hex_spec (s : Slice U8) (a : Usize) (v : U32)
    (hroom : a.val + (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText v.val)).length ≤
      s.val.length) :
    ∃ w, Puts (fictionet_engine_http2.fields.put_hex s a v) s a.val w ∧
      w.map octet = Http2Spec.Interface.ascii (Http2Spec.Interface.hexText v.val) := by
  unfold fictionet_engine_http2.fields.put_hex
  have hc : (UScalar.cast .U64 v).val = v.val := by
    rw [UScalar.cast_val_eq]; have := v.hBounds; simp at this ⊢; omega
  have hv : (UScalar.cast .U64 v).val < 2 ^ 32 := by
    rw [hc]; have := v.hBounds; simpa using this
  obtain ⟨r, J, hr, hrv, hlo, hhi⟩ := put_hex_loop0_spec _ hv _ 1#u64 0 le_rfl (by simp)
    (Or.inr rfl)
  rw [hc] at hlo hhi
  have hasc := ascii_hexFrom J v.val hlo hhi
  have hlen : (Http2Spec.Interface.ascii (Http2Spec.Interface.hexText v.val)).length = J + 1 := by
    rw [hasc, hexOctets, List.length_map, hexFrom_length]
  obtain ⟨w, hw, hwm⟩ := put_hex_loop1_spec _ J r a s hrv (by omega)
  simp only [lift, hr, bind_ok]
  refine ⟨w, hw, ?_⟩
  rw [hwm, hasc, hc]

end Http2EnginePort

#print axioms Http2EnginePort.toString_num
#print axioms Http2EnginePort.port_kind_spec
#print axioms Http2EnginePort.put_hex_spec
