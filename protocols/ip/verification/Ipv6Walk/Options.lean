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

namespace Ipv6WalkInternal

/-- The spec's error for a Rust error, the pointers as numbers. -/
def spec6 : ipv6.Error → Ipv6Error
  | .Truncated => .truncated
  | .BadVersion => .badVersion
  | .ExtOverrun q => .extOverrun q.val
  | .FragmentCut q => .fragmentCut q.val
  | .OptionOverrun q => .optionOverrun q.val
  | .OptionUnrecognized q a => .optionUnrecognized q.val a.val
  | .HopByHopMisplaced q => .hopByHopMisplaced q.val
  | .RoutingUnrecognized q => .routingUnrecognized q.val
  | .FragmentMisaligned => .fragmentMisaligned
  | .FragmentTooLong q => .fragmentTooLong q.val
  | .FirstFragmentIncomplete => .firstFragmentIncomplete
  | .IpsecMalformed q => .ipsecMalformed q.val
  | .JumboMalformed q => .jumboMalformed q.val

/-- The options check's answer is the spec walk's stop. -/
def OptRel (r : core.result.Result Unit ipv6.Error) (w : Option Ipv6Error) : Prop :=
  match r with
  | .Ok _ => w = none
  | .Err e => w = some (spec6 e)


include hrep in
/-- One option, other than Pad1, of `data` octets of data at `at'`: the check
stops where `walkOptions` stops. -/
theorem option_spec (p : Slice U8) (at' data base : Usize) (hbh : Bool)
    (hd : at'.val + 2 + data.val ≤ p.length) :
    ipv6.option inst p at' data hbh base ⦃ r => match r with
      | .Ok _ => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = none
      | .Err e => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = some (spec6 e) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.option
  step with idx_spec p at' (by omega) as ⟨kind, hk⟩
  rw [← hk]
  have kl := bits_lt kind
  rw [ProtoIp.ipv6_PAD_N_eq, ProtoIp.ipv6_ROUTER_ALERT_eq, ProtoIp.ipv6_JUMBO_eq]
  unfold optStop
  split
  · rename_i e1
    have : kind.val = 1 := by rw [e1]; rfl
    simp [this]
  rename_i n1
  have n1' : kind.val ≠ 1 := fun e => n1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [n1', ↓reduceIte]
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
/-- The options of an options header, from `at'` tE `tE`: the check refuses
exactly where `walkOptions` stops, with its error. -/
theorem options_loop_spec (p : Slice U8) (tE base : Usize) (hbh : Bool) (hs : Nat)
    (hto : tE.val ≤ p.length) :
    ∀ n (at' : Usize), tE.val - at'.val ≤ n → at'.val ≤ tE.val →
      ipv6.options_loop inst p tE base hbh at' ⦃ r =>
        OptRel r (walkOptions cfg hbh hs base.val at'.val (seg (wire p.val) at'.val tE.val)).stop ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    rw [ipv6.options_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, OptRel]
    rw [seg_nil _ _ _ (by omega), walkOptions_nil]
  | succ n ih =>
    intro at' hn hle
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
        step as ⟨a1, ha1⟩
        have := ih a1 (by scalar_tac) (by scalar_tac)
        rw [ha1] at this
        exact this
      rename_i n0
      have k0 : t.toNat ≠ 0 := by
        rw [t0, ← hk]; intro e; exact n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      split
      · rename_i hshort
        have e1 : tE.val = at'.val + 1 := by scalar_tac
        rw [seg_nil _ (at'.val + 1) _ (by omega), walkOptions_short _ _ _ _ _ k0]
        simp [OptRel, spec6]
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
        have : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length < len.toNat := by
          rw [dl, ← dv]; scalar_tac
        rw [walkOptions_long _ _ _ _ _ _ _ k0 this]
        simp [OptRel, spec6, hi1]
      rename_i hfit
      have fit : len.toNat ≤ (seg (wire p.val) (at'.val + 1 + 1) tE.val).length := by
        rw [dl, ← dv]; scalar_tac
      rw [walkOptions_tlv _ _ _ _ _ _ _ k0 fit, seg_take _ _ _ _ (by rw [← dv]; scalar_tac),
        seg_drop]
      have hd : at'.val + 2 + data.val ≤ p.length := by scalar_tac
      apply WP.spec_bind (option_spec hrep p at' data base hbh hd)
      intro r hr
      rw [← t0, dv] at hr
      cases r with
      | Ok u =>
        simp only at hr
        rw [hr]
        simp only
        step as ⟨i4, hi4⟩
        step as ⟨a1, ha1⟩
        have := ih a1 (by scalar_tac) (by scalar_tac)
        have e : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
        rw [e] at this
        rw [show at'.val + 1 + 1 + len.toNat = at'.val + 2 + len.toNat by omega]
        exact this
      | Err e =>
        simp only at hr
        rw [hr]
        simp [OptRel]
    · rename_i hge
      simp only [WP.spec_ok, OptRel]
      rw [seg_nil _ _ _ (by scalar_tac), walkOptions_nil]

include hrep in
/-- The options of a Hop-by-Hop (`hbh`) or Destination Options header, from
`start` to `stop`: refused exactly where `walkOptions` stops, with its error. -/
theorem options_spec (p : Slice U8) (start stop base : Usize) (carrier : ipv6.Carrier) (hbh : Bool)
    (is : hbh = true ↔ carrier = .HopByHop) (hs : Nat) (inside : stop.val ≤ p.length)
    (ordered : start.val ≤ stop.val) :
    ipv6.options inst p start stop carrier base ⦃ r =>
      OptRel r (walkOptions cfg hbh hs base.val start.val (seg (wire p.val) start.val stop.val)).stop ⦄ := by
  have walked := options_loop_spec hrep p stop base hbh hs inside _ start le_rfl ordered
  unfold ipv6.options
  cases carrier with
  | HopByHop => rw [is.mpr rfl] at walked ⊢; simpa only [bind_ok] using walked
  | Destination =>
    have no : hbh = false := Bool.eq_false_iff.mpr fun yes => nomatch is.mp yes
    rw [no] at walked ⊢; simpa only [bind_ok] using walked

end Ipv6WalkInternal

end Ipv6Walk
