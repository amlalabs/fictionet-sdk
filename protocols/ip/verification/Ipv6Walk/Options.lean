import Ipv6Walk.Octets
import Ipv6Walk.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)


/-! ## The options of an options header -/

theorem usize_max (p : Slice U8) : p.length < 2 ^ UScalarTy.Usize.numBits := by
  have := p.property; simp [Slice.length] at *; scalar_tac

/-- A slice is shorter than 2^64 octets. -/
theorem len_lt_u64 (p : Slice U8) : p.length < 2 ^ 64 := by
  have hn : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact lt_of_lt_of_le (usize_max p) (Nat.pow_le_pow_right (by norm_num) hn)

/-- Where `walkOptions` stops at one option of type `t`, `len` octets of
data `d`, at `pos`, other than Pad1; `none` when it goes on past it. -/
def optStop (cfg : Ipv6Config) (hbh : Bool) (base pos t len : Nat) (d : Bytes) : Option Ipv6Error :=
  if t = 1 then none
  else if t = 5 ∧ hbh = true then (if len ≠ 2 then some (.optionOverrun (pos + 1)) else none)
  else if t = 194 then
    if hbh = false then some (.optionUnrecognized pos 3)
    else if len ≠ 4 then some (.optionOverrun (pos + 1))
    else if base ≠ 0 then some (.jumboMalformed pos)
    else if be32 d 0 ≤ 65535 then some (.jumboMalformed (pos + 2))
    else none
  else if cfg.recognizesOption t = true ∨ optionAction t = 0 then none
  else some (.optionUnrecognized pos (optionAction t))

theorem walkOptions_tlv (hbh : Bool) (hs base pos : Nat) (t len : UInt8) (data : Bytes)
    (h0 : t.toNat ≠ 0) (hl : len.toNat ≤ data.length) :
    (walkOptions cfg hbh hs base pos (t :: len :: data)).stop =
      match optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) with
      | some e => some e
      | none => (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).stop := by
  rw [walkOptions]
  simp only [h0, ↓reduceIte, show ¬ len.toNat > data.length by omega]
  unfold optStop
  by_cases t1 : t.toNat = 1
  · simp [t1]
  by_cases t5 : t.toNat = 5 ∧ hbh = true
  · simp only [↓reduceIte, t5, and_self]
    obtain ⟨t5, hb⟩ := t5
    subst hb
    by_cases l2 : len.toNat = 2 <;> simp [l2]
  simp only [t1, ↓reduceIte]
  have t5' : ¬ (t.toNat = 5 ∧ hbh = true) := t5
  simp only [↓reduceIte, t5']
  by_cases t194 : t.toNat = 194
  · simp only [t194, ↓reduceIte]
    cases hbh <;> simp
    by_cases l4 : len.toNat = 4 <;> simp [l4]
    by_cases b0 : base = 0 <;> simp [b0]
    by_cases j : be32 (List.take 4 data) 0 ≤ 65535 <;> simp [j]
  · simp only [t194, ↓reduceIte]
    by_cases ro : cfg.recognizesOption t.toNat = true <;>
      by_cases a0 : optionAction t.toNat = 0 <;> simp [ro, a0]


theorem walkOptions_nil (hbh : Bool) (hs base pos : Nat) :
    (walkOptions cfg hbh hs base pos []).stop = none := by
  unfold walkOptions; rfl

theorem walkOptions_pad1 (hbh : Bool) (hs base pos : Nat) (t : UInt8) (rest : Bytes) (h0 : t.toNat = 0) :
    (walkOptions cfg hbh hs base pos (t :: rest)).stop = (walkOptions cfg hbh hs base (pos + 1) rest).stop := by
  conv_lhs => rw [walkOptions.eq_def]
  simp [h0]

theorem walkOptions_short (hbh : Bool) (hs base pos : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) :
    (walkOptions cfg hbh hs base pos [t]).stop = some (.optionOverrun pos) := by
  rw [walkOptions]; simp [h0]

theorem walkOptions_long (hbh : Bool) (hs base pos : Nat) (t len : UInt8) (data : Bytes)
    (h0 : t.toNat ≠ 0) (hl : data.length < len.toNat) :
    (walkOptions cfg hbh hs base pos (t :: len :: data)).stop = some (.optionOverrun (pos + 1)) := by
  rw [walkOptions]; simp [h0, hl]

/-- Every stop error of `walkOptions` from `pos` has an offset at least `pos`,
so `optionErrorBefore q` is `false` whenever `q ≤ pos`. -/
theorem walkOptions_optionErrorBefore_false (hbh : Bool) (hs base : Nat) :
    ∀ n (pos q : Nat) (l : Bytes), l.length ≤ n → q ≤ pos →
      optionErrorBefore q (walkOptions cfg hbh hs base pos l).stop = false := by
  intro n
  induction n with
  | zero =>
    intro pos q l hl _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [walkOptions_nil, optionErrorBefore]
  | succ n ih =>
    intro pos q l hl hq
    match l with
    | [] => simp [walkOptions_nil, optionErrorBefore]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkOptions_pad1 _ _ _ _ _ _ h0]
        exact ih (pos + 1) q rest (by simp at hl; omega) (by omega)
      match rest with
      | [] =>
        rw [walkOptions_short _ _ _ _ _ h0]
        simp [optionErrorBefore]; omega
      | len :: data =>
        by_cases hl2 : data.length < len.toNat
        · rw [walkOptions_long _ _ _ _ _ _ _ h0 hl2]
          simp [optionErrorBefore]; omega
        rw [walkOptions_tlv _ _ _ _ _ _ _ h0 (by omega)]
        cases hs1 : optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) with
        | none =>
          exact ih (pos + 2 + len.toNat) q (data.drop len.toNat) (by simp at hl ⊢; omega) (by omega)
        | some e =>
          unfold optStop at hs1
          split_ifs at hs1 <;> simp at hs1 <;> subst hs1 <;> simp [optionErrorBefore] <;> omega

/-- Every stop offset reported by `optionLimitStop` from `pos` is at least `pos`. -/
theorem optionLimitStop_ge (most : Nat) :
    ∀ n (pos count padding r : Nat) (l : Bytes), l.length ≤ n →
      optionLimitStop most pos count padding l = some r → pos ≤ r := by
  intro n
  induction n with
  | zero =>
    intro pos count padding r l hl h
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [optionLimitStop] at h; cases h
  | succ n ih =>
    intro pos count padding r l hl h
    match l with
    | [] => rw [optionLimitStop.eq_def] at h; cases h
    | t :: rest =>
      rw [optionLimitStop.eq_def] at h
      by_cases h0 : t.toNat = 0
      · simp only [h0, ↓reduceIte] at h
        split at h
        · cases h; omega
        · have := ih (pos + 1) count (padding + 1) r rest (by simp at hl; omega) h; omega
      · simp only [h0, ↓reduceIte] at h
        match rest with
        | [] => cases h
        | len :: data =>
          by_cases hl2 : len.toNat > data.length
          · simp only [hl2, ↓reduceIte] at h; cases h
          · simp only [hl2, ↓reduceIte] at h
            by_cases hp : t.toNat = 1 <;> simp only [hp, ↓reduceIte] at h
            · split at h
              · cases h; omega
              · have := ih (pos + 2 + len.toNat) count (padding + 2 + len.toNat) r (data.drop len.toNat)
                  (by simp at hl ⊢; omega) h
                omega
            · split at h
              · cases h; omega
              · have := ih (pos + 2 + len.toNat) (count + 1) 0 r (data.drop len.toNat)
                  (by simp at hl ⊢; omega) h
                omega

/-- Every error returned by `optStop` has its offset strictly below `pos + 2 + len`. -/
theorem optStop_optionErrorBefore_true (cfg : Ipv6Config) (hbh : Bool) (base pos t len q : Nat)
    (d : Bytes) (e : Ipv6Error)
    (h : optStop cfg hbh base pos t len d = some e) (hq : pos + 2 + len ≤ q) :
    optionErrorBefore q (some e) = true := by
  unfold optStop at h
  split_ifs at h <;> simp at h <;> subst h <;> simp [optionErrorBefore] <;> omega

/-- `zeros_loop`: whether every octet from `at'` to `tE` is zero. -/
theorem zeros_loop_spec (p : Slice U8) (tE : Usize) (hto : tE.val ≤ p.length) :
    ∀ n (at' : Usize), tE.val - at'.val ≤ n →
      ipv6.zeros_loop p tE at' ⦃ b =>
        b = true ↔ ∀ k, at'.val ≤ k → k < tE.val → byteAt (wire p.val) k = 0 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hn
    rw [ipv6.zeros_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, true_iff]
    intro k hk1 hk2; omega
  | succ n ih =>
    intro at' hn
    rw [ipv6.zeros_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < tE.val := by scalar_tac
      step with idx_spec p at' (by omega) as ⟨x, hx⟩
      split
      · rename_i hne
        have hnz : byteAt (wire p.val) at'.val ≠ 0 := by
          rw [← hx]
          intro h0
          exact (bne_iff_ne).mp hne (UScalar.eq_of_val_eq (by rw [h0]; rfl))
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hall
        exact hnz (hall at'.val (le_refl _) hlt')
      · rename_i heq
        have hz : byteAt (wire p.val) at'.val = 0 := by
          have hx0 : x = 0#u8 := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq)
          rw [← hx, hx0]; rfl
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih a1 (by scalar_tac))
        intro b hb
        rw [hb, ha1]
        constructor
        · intro hall k hk1 hk2
          by_cases hke : k = at'.val
          · subst hke; exact hz
          · exact hall k (by omega) hk2
        · intro hall k hk1 hk2
          exact hall k (by omega) hk2
    · rename_i hge
      simp only [WP.spec_ok, true_iff]
      intro k hk1 hk2; scalar_tac

/-- `ipv6::zeros` checks whether every octet from `a` to `t` is zero. -/
theorem zeros_spec (p : Slice U8) (a t : Usize) (ht : t.val ≤ p.length) :
    ipv6.zeros p a t ⦃ b => (b = true ↔ ∀ k, a.val ≤ k → k < t.val → byteAt (wire p.val) k = 0) ⦄ := by
  unfold ipv6.zeros
  exact zeros_loop_spec p t ht (t.val - a.val) a le_rfl

private theorem seg_any_ne_zero_iff (b : Bytes) (a t : Nat) (ht : t ≤ b.length) :
    (∀ k, a ≤ k → k < t → byteAt b k = 0) ↔ (seg b a t).any (· != 0) = false := by
  rw [List.any_eq_false]
  constructor
  · intro hall x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hseg_len : (seg b a t).length = t - a := seg_length b a t ht
    have hbi : byteAt (seg b a t) i = byteAt b (a + i) := by
      rw [byteAt_seg]; simp [show a + i < t by omega]
    have hget : ((seg b a t)[i]'hi).toNat = byteAt (seg b a t) i := byteAt_get _ i hi
    have h0 : ((seg b a t)[i]'hi).toNat = 0 := by
      rw [hget, hbi]; exact hall (a + i) (by omega) (by omega)
    have hx0 : (seg b a t)[i]'hi = 0 := UInt8.eq_of_toBitVec_eq (by
      apply BitVec.eq_of_toNat_eq; simpa using h0)
    simp [hx0]
  · intro hall k hk1 hk2
    have hseg_len : (seg b a t).length = t - a := seg_length b a t ht
    have hi : k - a < (seg b a t).length := by omega
    have hmem := List.getElem_mem hi
    have h0 := hall _ hmem
    have hx0 : (seg b a t)[k - a]'hi = 0 := by simpa using h0
    have hget : ((seg b a t)[k - a]'hi).toNat = byteAt (seg b a t) (k - a) := byteAt_get _ _ hi
    have hbi : byteAt (seg b a t) (k - a) = byteAt b k := by
      rw [byteAt_seg, show a + (k - a) = k by omega]; simp [hk2]
    rw [← hbi, ← hget, hx0]; rfl

/-- The RFC spec error for a Rust error, or `none` for `OptionLimit` (which is
tracked by `optionLimitStop` / `ipv6OptionLimitAt`, not `Ipv6Error`). -/
def spec6 : ipv6.Error → Option Ipv6Error
  | .Truncated => some .truncated
  | .BadVersion => some .badVersion
  | .ExtOverrun q => some (.extOverrun q.val)
  | .FragmentCut q => some (.fragmentCut q.val)
  | .OptionOverrun q => some (.optionOverrun q.val)
  | .OptionUnrecognized q a => some (.optionUnrecognized q.val a.val)
  | .OptionLimit _ => none
  | .HopByHopMisplaced q => some (.hopByHopMisplaced q.val)
  | .RoutingUnrecognized q => some (.routingUnrecognized q.val)
  | .FragmentMisaligned => some .fragmentMisaligned
  | .FragmentTooLong q => some (.fragmentTooLong q.val)
  | .FirstFragmentIncomplete => some .firstFragmentIncomplete
  | .IpsecMalformed q _ => some (.ipsecMalformed q.val)
  | .JumboMalformed q => some (.jumboMalformed q.val)

/-- Options never stop a walk as a malformed AH or ESP. -/
theorem walkOptions_stop_ne_ipsec (cfg : Ipv6Config) (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) (at_ : Nat) :
    (walkOptions cfg isHbh hdrPos basePl pos b).stop ≠ some (.ipsecMalformed at_) := by
  fun_induction walkOptions cfg isHbh hdrPos basePl pos b <;> first | (simp_all; done) | grind

/-- Options leave no malformed AH or ESP among the errors a node may pass over. -/
theorem walkOptions_soft_ne_ipsec (cfg : Ipv6Config) (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) (at_ : Nat) :
    Ipv6Error.ipsecMalformed at_ ∉ (walkOptions cfg isHbh hdrPos basePl pos b).soft := by
  fun_induction walkOptions cfg isHbh hdrPos basePl pos b <;> simp_all <;> grind

namespace Ipv6WalkInternal

/-- The options check's answer against both `walkOptions`'s stop `w` and
`optionLimitStop`'s first limit violation `lim`. -/
def OptRel (r : core.result.Result Unit ipv6.Error) (w : Option Ipv6Error) (lim : Option Nat) : Prop :=
  match r with
  | .Ok _ => w = none ∧ lim = none
  | .Err (.OptionLimit q) => lim = some q.val ∧ optionErrorBefore q.val w = false
  | .Err e => w = spec6 e ∧
      match lim with
      | none => True
      | some rejected => optionErrorBefore rejected w = true


include hrep in
/-- One option, other than Pad1 and PadN, of `data` octets of data at `at'`:
the check stops where `walkOptions` stops. -/
theorem option_spec (p : Slice U8) (at' data base : Usize) (hbh : Bool)
    (hd : at'.val + 2 + data.val ≤ p.length)
    (hnp : byteAt (wire p.val) at'.val ≠ 1) :
    ipv6.option inst p at' data hbh base ⦃ r => match r with
      | .Ok _ => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = none
      | .Err (.OptionLimit _) => False
      | .Err e => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = spec6 e ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.option
  step with idx_spec p at' (by omega) as ⟨kind, hk⟩
  rw [← hk] at hnp ⊢
  have kl := bits_lt kind
  rw [ProtoIp.ipv6_ROUTER_ALERT_eq, ProtoIp.ipv6_JUMBO_eq]
  unfold optStop
  simp only [hnp, ↓reduceIte]
  split
  · rename_i e5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e5
    obtain ⟨e5, hh⟩ := e5
    have k5 : kind.val = 5 := by rw [e5]; rfl
    simp only [k5, hh, and_self, ↓reduceIte]
    split
    · rename_i hne
      have : data.val ≠ 2 := fun e => (bne_iff_ne).mp hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      simp [spec6, this, hi]
    · rename_i heq
      have : data.val = 2 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq); rw [this]; rfl
      simp [this]
  rename_i n5
  have n5' : ¬ (kind.val = 5 ∧ hbh = true) := by
    rintro ⟨e, h⟩; apply n5; simp [h]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [n5', ↓reduceIte]
  split
  · rename_i e194
    have k194 : kind.val = 194 := by rw [e194]; rfl
    simp only [k194, ↓reduceIte]
    unfold ipv6.jumbo_option
    cases hbh with
    | false => simp [spec6]
    | true =>
      simp only [↓reduceIte]
      split
      · rename_i hne
        have : data.val ≠ 4 := fun e => (bne_iff_ne).mp hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        step as ⟨i, hi⟩
        simp [spec6, this, hi]
      rename_i heq
      have d4 : data.val = 4 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq); rw [this]; rfl
      simp only [d4, ne_eq, not_true_eq_false, ↓reduceIte]
      split
      · rename_i hbne
        have : base.val ≠ 0 := fun e => (bne_iff_ne).mp hbne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [spec6, this]
      rename_i hbeq
      have b0 : base.val = 0 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hbeq); rw [this]; rfl
      simp only [b0, not_true_eq_false, ↓reduceIte]
      step as ⟨i, hi⟩
      step with be32_spec p i (by have := usize_max p; scalar_tac) as ⟨w, hw⟩
      step as ⟨wz, hwz⟩
      have bs : be32 (seg (wire p.val) (at'.val + 2) (at'.val + 2 + 4)) 0 = w.val := by
        rw [be32_seg _ _ _ (by omega), hw, hi]
      rw [ProtoIp.ipv6_PAYLOAD_MAX_eq]
      have wzv : wz.val = w.val := by rw [hwz, U32.cast_Usize_val_eq]
      split
      · rename_i hle
        have : w.val ≤ 65535 := by have := hle; rw [← wzv]; scalar_tac
        simp [spec6, bs, this, hi]
      · rename_i hgt
        have : ¬ w.val ≤ 65535 := by have := hgt; rw [← wzv]; scalar_tac
        simp [bs, this]
  rename_i n194
  have n194' : kind.val ≠ 194 := fun e => n194 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [n194', ↓reduceIte]
  rw [hrep.1 kind, bind_ok]
  step as ⟨a, ha, _⟩
  have av : a.val = optionAction kind.val := by
    rw [ha, Nat.shiftRight_eq_div_pow]; rfl
  have hiff : (cfg.recognizesOption kind.val || decide (a = 0#u8)) = true ↔
      (cfg.recognizesOption kind.val = true ∨ optionAction kind.val = 0) := by
    rw [Bool.or_eq_true, decide_eq_true_eq, u8_eq_iff, av]
    rfl
  split
  · rename_i hor
    have h := hiff.mp (by simpa using hor)
    simp [h]
  · rename_i hnor
    have hnor' : ¬ (cfg.recognizesOption kind.val = true ∨ optionAction kind.val = 0) :=
      fun h => hnor (by simpa using hiff.mpr h)
    have hr : cfg.recognizesOption kind.val = false := by
      by_contra hc
      exact hnor' (Or.inl (by simpa using hc))
    have ha0 : a.val ≠ 0 := by
      rw [av]; exact fun e => hnor' (Or.inr e)
    simp [hr, ← av, ha0, spec6]

include hrep in
/-- The options of an options header, from `at'` to `tE`, with accumulated
consecutive padding `padding ≤ 7` and non-padding count `count ≤ 8`: the check
matches both `walkOptions` and `optionLimitStop 8`. -/
theorem options_loop_spec (p : Slice U8) (tE base : Usize) (hbh : Bool) (hs : Nat)
    (hto : tE.val ≤ p.length) :
    ∀ n (at' padding count : Usize),
      tE.val - at'.val ≤ n → at'.val ≤ tE.val → padding.val ≤ 7 → count.val ≤ 8 →
      ipv6.options_loop inst p tE base hbh at' padding count ⦃ r =>
        OptRel r
          (walkOptions cfg hbh hs base.val at'.val (seg (wire p.val) at'.val tE.val)).stop
          (optionLimitStop 8 at'.val count.val padding.val (seg (wire p.val) at'.val tE.val)) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  intro n
  induction n with
  | zero =>
    intro at' padding count hn hle _ _
    rw [ipv6.options_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, OptRel]
    rw [seg_nil _ _ _ (by omega), walkOptions_nil, optionLimitStop]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro at' padding count hn hle hpad hcnt
    rw [ipv6.options_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) hlt']
      have t0 := byteAt_get (wire p.val) at'.val (by rw [hb]; omega)
      generalize (wire p.val)[at'.val]'(by rw [hb]; omega) = t at t0
      step with idx_spec p at' (by omega) as ⟨kind, hk⟩
      split
      · rename_i e0
        have k0 : t.toNat = 0 := by rw [t0, ← hk, e0]; rfl
        rw [walkOptions_pad1 _ _ _ _ _ _ k0]
        rw [optionLimitStop.eq_def]; simp only [k0, ↓reduceIte]
        step as ⟨padding1, hpad1⟩
        rw [ProtoIp.ipv6_PADDING_MOST_eq]
        split
        · rename_i hgt7
          have hge7 : 7 ≤ padding.val := by scalar_tac
          simp only [hge7, ↓reduceIte, WP.spec_ok, OptRel]
          exact ⟨trivial, walkOptions_optionErrorBefore_false hbh hs base.val
            (tE.val - (at'.val + 1)) (at'.val + 1) at'.val _
            (by rw [seg_length _ _ _ (by omega)]) (by omega)⟩
        · rename_i hle7
          have hlt7 : ¬ 7 ≤ padding.val := by scalar_tac
          simp only [hlt7, ↓reduceIte]
          step as ⟨a1, ha1⟩
          have := ih a1 padding1 count (by scalar_tac) (by scalar_tac) (by scalar_tac) hcnt
          rw [ha1, hpad1] at this
          exact this
      rename_i n0
      have k0 : t.toNat ≠ 0 := by
        rw [t0, ← hk]; intro e; exact n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      split
      · rename_i hshort
        have e1 : tE.val = at'.val + 1 := by scalar_tac
        rw [seg_nil _ (at'.val + 1) _ (by omega), walkOptions_short _ _ _ _ _ k0, optionLimitStop]
        simp [k0, OptRel, spec6]
      rename_i hlong
      have h2 : at'.val + 1 < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) h2]
      have l0 := byteAt_get (wire p.val) (at'.val + 1) (by rw [hb]; omega)
      generalize (wire p.val)[at'.val + 1]'(by rw [hb]; omega) = len at l0
      step as ⟨i1, hi1⟩
      step with idx_spec p i1 (by scalar_tac) as ⟨lb, hlb⟩
      step as ⟨data, hdata⟩
      have dv : data.val = len.toNat := by
        rw [hdata, U8.cast_Usize_val_eq, hlb, hi1, l0]
      step as ⟨i3, hi3⟩
      have dl : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length = tE.val - at'.val - 2 := by
        rw [seg_length _ _ _ (by rw [hb]; omega)]; omega
      split
      · rename_i hover
        have hgt_l : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length < len.toNat := by
          rw [dl, ← dv]; scalar_tac
        rw [walkOptions_long _ _ _ _ _ _ _ k0 hgt_l, optionLimitStop]
        simp [k0, hgt_l, OptRel, spec6, hi1]
      rename_i hfit
      have fit : len.toNat ≤ (seg (wire p.val) (at'.val + 1 + 1) tE.val).length := by
        rw [dl, ← dv]; scalar_tac
      rw [walkOptions_tlv _ _ _ _ _ _ _ k0 fit, seg_take _ _ _ _ (by rw [← dv]; scalar_tac),
        seg_drop]
      rw [optionLimitStop]; simp only [k0, ↓reduceIte, show ¬ len.toNat > (seg (wire p.val) (at'.val + 1 + 1) tE.val).length by omega]
      rw [seg_take _ _ _ _ (by rw [← dv]; scalar_tac), seg_drop]
      rw [show at'.val + 1 + 1 = at'.val + 2 by omega]
      rw [ProtoIp.ipv6_PAD_N_eq]
      split
      · rename_i epadn
        have k1 : t.toNat = 1 := by rw [t0, ← hk, epadn]; rfl
        simp only [k1, ↓reduceIte, optStop, true_and]
        have hdata_lt : data.val < 256 := by rw [dv]; exact len.toNat_lt
        step as ⟨i4, hi4⟩
        step as ⟨padding1, hpad1⟩
        rw [ProtoIp.ipv6_PADDING_MOST_eq]
        split
        · rename_i hgt7
          have hcond : 8 < count.val ∨ 7 < padding.val + 2 + len.toNat ∨
              (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)).any (· != 0) = true :=
            Or.inr (Or.inl (by scalar_tac))
          simp only [hcond, ↓reduceIte, WP.spec_ok, OptRel]
          exact ⟨trivial, walkOptions_optionErrorBefore_false hbh hs base.val
            (tE.val - (at'.val + 2 + len.toNat)) (at'.val + 2 + len.toNat) at'.val _
            (by rw [seg_length _ _ _ (by omega)]) (by omega)⟩
        · rename_i hle7
          have hpad1_le : padding1.val ≤ 7 := by scalar_tac
          step as ⟨i5, hi5⟩
          step as ⟨i6, hi6⟩
          step with zeros_spec p i5 i6 (by scalar_tac) as ⟨bz, hbz⟩
          rw [hi6, hi5, dv] at hbz
          have hseg_iff := seg_any_ne_zero_iff (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat) (by omega)
          split
          · rename_i hbt
            have hny : ¬ (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)).any (· != 0) = true := by
              rw [hseg_iff.mp (hbz.mp hbt)]; decide
            have hcond : ¬ (8 < count.val ∨ 7 < padding.val + 2 + len.toNat ∨
                (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)).any (· != 0) = true) := by
              push Not; exact ⟨by omega, by scalar_tac, hny⟩
            simp only [hcond, ↓reduceIte]
            step as ⟨a1, ha1⟩
            have := ih a1 padding1 count (by scalar_tac) (by scalar_tac) hpad1_le hcnt
            have ea : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
            have ep : padding1.val = padding.val + 2 + len.toNat := by rw [hpad1, hi4, dv]; omega
            rw [ea, ep] at this
            exact this
          · rename_i hbf
            have hny : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)).any (· != 0) = true := by
              cases ha : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)).any (· != 0)
              · exact absurd (hbz.mpr (hseg_iff.mpr ha)) hbf
              · rfl
            have hcond : 8 < count.val ∨ 7 < padding.val + 2 + len.toNat ∨
                (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)).any (· != 0) = true :=
              Or.inr (Or.inr hny)
            simp only [hcond, ↓reduceIte, WP.spec_ok, OptRel]
            exact ⟨trivial, walkOptions_optionErrorBefore_false hbh hs base.val
              (tE.val - (at'.val + 2 + len.toNat)) (at'.val + 2 + len.toNat) at'.val _
              (by rw [seg_length _ _ _ (by omega)]) (by omega)⟩
      · rename_i npadn
        have k1 : t.toNat ≠ 1 := by
          rw [t0, ← hk]; intro e; exact npadn (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [k1, ↓reduceIte, false_and, or_false]
        step as ⟨count1, hcnt1⟩
        rw [ProtoIp.ipv6_OPTIONS_MOST_eq]
        split
        · rename_i hgt8
          have hcond : 8 < count.val + 1 ∨ 7 < 0 := Or.inl (by scalar_tac)
          simp only [hcond, ↓reduceIte, WP.spec_ok, OptRel]
          refine ⟨trivial, ?_⟩
          cases hs1 : optStop cfg hbh base.val at'.val t.toNat len.toNat
              (seg (wire p.val) (at'.val + 2) (at'.val + 2 + len.toNat)) with
          | none =>
            exact walkOptions_optionErrorBefore_false hbh hs base.val
              (tE.val - (at'.val + 2 + len.toNat)) (at'.val + 2 + len.toNat) at'.val _
              (by rw [seg_length _ _ _ (by omega)]) (by omega)
          | some e =>
            unfold optStop at hs1
            split_ifs at hs1 <;> simp at hs1 <;> subst hs1 <;> simp [optionErrorBefore]
        · rename_i hle8
          have hcnt1_le : count1.val ≤ 8 := by scalar_tac
          have hcond : ¬ (8 < count.val + 1 ∨ 7 < 0) := by omega
          simp only [hcond, ↓reduceIte]
          have hd : at'.val + 2 + data.val ≤ p.length := by scalar_tac
          have hnp : byteAt (wire p.val) at'.val ≠ 1 := by rw [← t0]; exact k1
          apply WP.spec_bind (option_spec hrep p at' data base hbh hd hnp)
          intro r hr
          rw [← t0, dv] at hr
          cases r with
          | Ok u =>
            simp only at hr
            rw [hr]
            simp only
            step as ⟨i4, hi4⟩
            step as ⟨a1, ha1⟩
            have := ih a1 0#usize count1 (by scalar_tac) (by scalar_tac) (by simp) hcnt1_le
            have ea : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
            rw [ea, hcnt1, show (0#usize : Usize).val = 0 from rfl] at this
            exact this
          | Err e =>
            cases e with
            | OptionLimit _ => exact hr.elim
            | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
            | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
            | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
            | IpsecMalformed _ _ | JumboMalformed _ =>
              simp only [spec6] at hr
              rw [hr]
              simp only [WP.spec_ok, OptRel, spec6]
              cases hlim : optionLimitStop 8 (at'.val + 2 + len.toNat) (count.val + 1) 0
                  (seg (wire p.val) (at'.val + 2 + len.toNat) tE.val) with
              | none => exact ⟨trivial, trivial⟩
              | some rej =>
                have hge := optionLimitStop_ge 8 (tE.val - (at'.val + 2 + len.toNat))
                  (at'.val + 2 + len.toNat) (count.val + 1) 0 rej _
                  (by rw [seg_length _ _ _ (by omega)]) hlim
                exact ⟨trivial, optStop_optionErrorBefore_true cfg hbh base.val at'.val t.toNat len.toNat
                  rej _ _ hr hge⟩
    · rename_i hge
      simp only [WP.spec_ok, OptRel]
      rw [seg_nil _ _ _ (by scalar_tac), walkOptions_nil, optionLimitStop]
      exact ⟨rfl, rfl⟩

include hrep in
/-- `ipv6::options`, the single spec every walk proof uses. -/
theorem options_spec (p : Slice U8) (at' tE base : Usize) (carrier : ipv6.Carrier) (hbh : Bool)
    (hc : carrier = ipv6.Carrier.HopByHop ↔ hbh = true) (hs : Nat)
    (hto : tE.val ≤ p.length) (hle : at'.val ≤ tE.val) :
    ipv6.options inst p at' tE carrier base ⦃ r =>
      OptRel r
        (walkOptions cfg hbh hs base.val at'.val (seg (wire p.val) at'.val tE.val)).stop
        (optionLimitStop 8 at'.val 0 0 (seg (wire p.val) at'.val tE.val)) ⦄ := by
  unfold ipv6.options
  have h := options_loop_spec hrep p tE base hbh hs hto (tE.val - at'.val) at' 0#usize 0#usize
    (le_refl _) hle (by simp) (by simp)
  rw [show (0#usize : Usize).val = 0 from rfl] at h
  cases carrier with
  | HopByHop =>
    have hb : hbh = true := hc.mp rfl
    subst hb; simpa only [bind_ok] using h
  | Destination =>
    have hb : hbh = false := by
      cases hbh with
      | false => rfl
      | true => cases hc.mpr rfl
    subst hb; simpa only [bind_ok] using h

end Ipv6WalkInternal

end Ipv6Walk
