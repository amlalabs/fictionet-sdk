import FictionetProtoIp
import Ip.Facts.ProtoSpec

/-! # The contents of the IPv4 options against RFC 791 3.1

`ip::check_v4_option_contents`, the check the IPv4 header reader runs once a
header's options are framed (`Receive`) and the emitter runs before it sends
them (`Send`), stated against the spec's framing (`frameIpv4Options`) and the
rules each option breaks (`ipv4OptionErrors`): over a framed area it refuses
(`Option`) exactly when its walk over the framed options stops (`loop_spec`,
`walkOk`), which on receipt is exactly when some option breaks a rule
(`walk_receive`, `contents_spec`); and it always ends (`loop_total`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4Options

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


/-- The spec's `sending` flag for a direction. -/
def snd : ip.Direction → Bool
  | .Receive => false
  | .Deliver => false
  | .Send => true

/-- Whether a direction is delivery to this host, which also refuses a source
route that is not complete. -/
def dlv : ip.Direction → Bool
  | .Deliver => true
  | _ => false

/-- The octets of one timestamp entry for the flag octet `fl`; zero for a flag
RFC 791 does not define. -/
def entryOf (fl : Nat) : Nat :=
  if fl % 16 = 0 then 4 else if fl % 16 = 1 ∨ fl % 16 = 3 then 8 else 0

/-- The rules of one Internet Timestamp, on numbers; `s` drops the two that
bind only the node that stamps next. -/
def tsBad (s : Bool) (len ptr fl : Nat) : Bool := decide (
  len < 4 ∨ ptr < 5 ∨ ¬ (fl % 16 = 0 ∨ fl % 16 = 1 ∨ fl % 16 = 3) ∨
  (s = false ∧ len < ptr ∧ fl / 16 = 15) ∨
  (ptr ≤ len ∧ ((ptr - 5) % (if fl % 16 = 0 then 4 else 8) ≠ 0 ∨
    (s = false ∧ ptr + (if fl % 16 = 0 then 4 else 8) - 1 > len))))

/-- The rules of a route option, on numbers. -/
def routeBad (len ptr : Nat) : Bool := decide (
  len < 3 ∨ (len - 3) % 4 ≠ 0 ∨ ptr < 4 ∨ (ptr ≤ len ∧ (ptr % 4 ≠ 0 ∨ ptr + 3 > len)))

/-- A Security option a sender may not send: one of another length than 11
(which the spec reads as `.other 130`), or whose level is none of the
sixteen. -/
instance (s : BitVec 16) : Decidable (Ipv4SecurityLevel s) := by
  unfold Ipv4SecurityLevel; infer_instance

def secBad (s : Bool) (len hi lo : Nat) : Bool :=
  decide (s = true ∧ (len ≠ 11 ∨ ¬ Ipv4SecurityLevel (BitVec.ofNat 16 (hi * 256 + lo))))

/-- The rules of one option, on numbers. -/
def optBad (s : Bool) (k len ptr fl : Nat) : Bool :=
  if k = 68 then tsBad s len ptr fl
  else if k = 131 ∨ k = 137 ∨ k = 7 then routeBad len ptr
  else if k = 148 then decide (len ≠ 4)
  else if k = 130 then secBad s len ptr fl
  else false

/-- A source route whose pointer is not past its length, on numbers: on
delivery to this host, one that is not complete (RFC 1122 3.2.1.8 (c)). -/
def openBad (dl : Bool) (k len ptr : Nat) : Bool :=
  dl && decide ((k = 131 ∨ k = 137) ∧ ptr ≤ len)

/-- The rules of one option in a direction, on numbers. -/
def optBadD (s dl : Bool) (k len ptr fl : Nat) : Bool :=
  optBad s k len ptr fl || openBad dl k len ptr

theorem and15 (x : U8) : (x &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 4

theorem u8_eq_lit (x : U8) (n : Nat) (y : U8) (hy : y.val = n) : (x = y) ↔ x.val = n := by
  constructor
  · rintro rfl; exact hy
  · intro h; exact UScalar.eq_of_val_eq (by rw [h, hy])

theorem lit (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

theorem lit16 (n : BitVec 16) : (UScalar.mk n : U16).val = n.toNat := rfl

theorem entry_spec (flags : U8) :
    ip.timestamp_entry flags ⦃ e => e.val = entryOf flags.val ⦄ := by
  unfold ip.timestamp_entry
  have a := and15 flags
  simp only [lift, bind_ok]
  split
  · rename_i heq
    have f : flags.val % 16 = 0 := by rw [← a, heq]; rfl
    rw [WP.spec_ok]; simp [entryOf, f]
  · rename_i heq
    have f : flags.val % 16 = 1 := by rw [← a, heq]; rfl
    rw [WP.spec_ok]; simp [entryOf, f]
  · rename_i heq
    have f : flags.val % 16 = 3 := by rw [← a, heq]; rfl
    rw [WP.spec_ok]; simp [entryOf, f]
  · rename_i n0 n1 n3
    have f0 : flags.val % 16 ≠ 0 := fun h => n0 (UScalar.eq_of_val_eq (by rw [a, h]; rfl))
    have f1 : flags.val % 16 ≠ 1 := fun h => n1 (UScalar.eq_of_val_eq (by rw [a, h]; rfl))
    have f3 : flags.val % 16 ≠ 3 := fun h => n3 (UScalar.eq_of_val_eq (by rw [a, h]; rfl))
    rw [WP.spec_ok]; simp [entryOf, f0, f1, f3]

theorem ts_spec (size pointer flags : U8) (d : ip.Direction) :
    ip.timestamp_breaks size pointer flags d ⦃ b => b = tsBad (snd d) size.val pointer.val flags.val ⦄ := by
  unfold ip.timestamp_breaks
  have hs := size.hBounds
  have hp := pointer.hBounds
  have cp := U8.cast_U16_val_eq pointer
  have cs := U8.cast_U16_val_eq size
  split
  · have : size.val < 4 := by scalar_tac
    rw [WP.spec_ok]; simp [tsBad, this]
  split
  · have : pointer.val < 5 := by scalar_tac
    rw [WP.spec_ok]; simp [tsBad, this]
  have h4 : 4 ≤ size.val := by scalar_tac
  have h5 : 5 ≤ pointer.val := by scalar_tac
  apply WP.spec_bind (entry_spec flags)
  intro e he
  split
  · rename_i e0
    have z : entryOf flags.val = 0 := by rw [← he, e0]; rfl
    have nf : ¬ (flags.val % 16 = 0 ∨ flags.val % 16 = 1 ∨ flags.val % 16 = 3) := by
      unfold entryOf at z; split_ifs at z; omega
    rw [WP.spec_ok]; simp [tsBad, nf]
  rename_i ne0
  have hfl : flags.val % 16 = 0 ∨ flags.val % 16 = 1 ∨ flags.val % 16 = 3 := by
    by_contra nf
    have z : entryOf flags.val = 0 := by unfold entryOf; split_ifs <;> omega
    exact ne0 (UScalar.eq_of_val_eq (by rw [he, z]; rfl))
  have hent : e.val = if flags.val % 16 = 0 then 4 else 8 := by
    rw [he]; unfold entryOf; split_ifs <;> omega
  have hmax : e.val ≤ 8 := by rw [hent]; split <;> omega
  split
  · rename_i gt
    have lt : size.val < pointer.val := by scalar_tac
    cases d
    case Send =>
      simp only [bind_ok, ↓reduceIte, WP.spec_ok]
      simp [tsBad, snd]; omega
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1⟩
      have : i1.val = flags.val / 16 := by rw [hi1]; simp [Nat.shiftRight_eq_div_pow]
      simp only [tsBad, snd, u8_eq_lit i1 15 15#u8 rfl, this, decide_eq_decide]
      constructor
      · intro h; right; right; right; left; exact ⟨by trivial, lt, h⟩
      · intro h; omega
  · rename_i le
    have hle : pointer.val ≤ size.val := by scalar_tac
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    split
    · rename_i hm
      have hm' : i2.val % e.val = 0 := by rw [← hb]; exact hm
      rw [hi2, cp] at hm'
      cases d
      case Send =>
        simp only [bind_ok, ↓reduceIte, WP.spec_ok]
        rw [hent] at hm'
        simp [tsBad, snd]; omega
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        have hmx : pointer.val + e.val ≤ U16.max := by scalar_tac
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        simp only [tsBad, snd, decide_eq_decide, gt_iff_lt, UScalar.lt_equiv]
        rw [hi5, hi4, cp, cs, ← hent]
        constructor
        · intro h; right; right; right; right; exact ⟨hle, Or.inr ⟨by trivial, by omega⟩⟩
        · intro h; omega
    · rename_i hm
      rw [WP.spec_ok]
      have hm' : ¬ i2.val % e.val = 0 := by rw [← hb]; exact hm
      rw [hi2, cp, hent] at hm'
      simp only [tsBad]
      symm
      simp only [decide_eq_true_eq]
      right; right; right; right; exact ⟨hle, Or.inl hm'⟩

theorem route_spec (size pointer : U8) :
    ip.route_breaks size pointer ⦃ b => b = routeBad size.val pointer.val ⦄ := by
  unfold ip.route_breaks
  split
  · have : size.val < 3 := by scalar_tac
    rw [WP.spec_ok]; simp [routeBad, this]
  have h3 : 3 ≤ size.val := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  split
  · rename_i hm
    have hm' : i.val % 4 = 0 := by rw [← hb]; exact hm
    rw [hi] at hm'
    split
    · have : pointer.val < 4 := by scalar_tac
      rw [WP.spec_ok]; simp [routeBad, this]
    have h4 : 4 ≤ pointer.val := by scalar_tac
    split
    · have : size.val < pointer.val := by scalar_tac
      rw [WP.spec_ok]; simp [routeBad]; omega
    have hle : pointer.val ≤ size.val := by scalar_tac
    step as ⟨b1, hb1⟩
    split
    · rename_i hp
      have hp' : pointer.val % 4 = 0 := by rw [← hb1]; exact hp
      rw [WP.spec_ok]
      simp only [routeBad, gt_iff_lt, UScalar.lt_equiv, decide_eq_decide, hi]
      omega
    · rename_i hp
      have hp' : ¬ pointer.val % 4 = 0 := by rw [← hb1]; exact hp
      rw [WP.spec_ok]; simp [routeBad]; omega
  · rename_i hm
    have hm' : ¬ i.val % 4 = 0 := by rw [← hb]; exact hm
    rw [hi] at hm'
    rw [WP.spec_ok]; simp [routeBad]; omega

/-- The sixteen levels, on the field's value. -/
theorem level_spec (level : U16) :
    ip.security_level level ⦃ b => b = decide (Ipv4SecurityLevel (BitVec.ofNat 16 level.val)) ⦄ := by
  have hl := level.hBounds
  have v : (BitVec.ofNat 16 level.val).toNat = level.val := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; scalar_tac
  have ne : ∀ c : U16, ¬ level = c → level.val ≠ c.val := fun c h e => h (UScalar.eq_of_val_eq e)
  unfold ip.security_level
  split <;> rw [WP.spec_ok] <;>
    simp only [Ipv4SecurityLevel, v] <;> (try decide)
  rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have := ne _ h0; have := ne _ h1; have := ne _ h2; have := ne _ h3
  have := ne _ h4; have := ne _ h5; have := ne _ h6; have := ne _ h7
  have := ne _ h8; have := ne _ h9; have := ne _ h10; have := ne _ h11
  have := ne _ h12; have := ne _ h13; have := ne _ h14; have := ne _ h15
  clear hl
  have hl' : level.val < 65536 := by scalar_tac
  simp only [lit16, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.mod_eq_of_lt hl'] at *
  symm
  rw [decide_eq_false_iff_not]
  omega

/-- The Security field from its two octets, high first, as `security_breaks`
builds it. -/
theorem field_val (hi lo : U8) :
    (UScalar.cast .U16 hi <<< 8#i32) = ok ⟨(UScalar.cast .U16 hi).bv.shiftLeft 8⟩ ∧
    ((⟨(UScalar.cast .U16 hi).bv.shiftLeft 8⟩ : U16) ||| UScalar.cast .U16 lo).val =
      hi.val * 256 + lo.val := by
  refine ⟨rfl, ?_⟩
  have ha' : hi.bv.toNat < 256 := Nat.lt_of_lt_of_le hi.bv.isLt (by norm_num)
  have hb' : lo.bv.toNat < 256 := Nat.lt_of_lt_of_le lo.bv.isLt (by norm_num)
  show ((hi.bv.setWidth 16 <<< 8) ||| lo.bv.setWidth 16).toNat = hi.bv.toNat * 256 + lo.bv.toNat
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : hi.bv.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : lo.bv.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : hi.bv.toNat <<< 8 < 2 ^ 16),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.bv.toNat < 2 ^ 8), Nat.shiftLeft_eq]

theorem sec_spec (size hi lo : U8) (d : ip.Direction) :
    ip.security_breaks size hi lo d ⦃ b => b = secBad (snd d) size.val hi.val lo.val ⦄ := by
  unfold ip.security_breaks
  cases d
  case Receive => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; simp [secBad, snd]
  case Deliver => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; simp [secBad, snd]
  case Send =>
    simp only [bind_ok, ↓reduceIte]
    split
    · rename_i h
      have : size.val ≠ 11 := by
        intro e; apply (bne_iff_ne).mp h; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
      rw [WP.spec_ok]; simp [secBad, snd, this]
    · rename_i h
      have e11 : size.val = 11 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr h)
        rw [this]; rfl
      obtain ⟨sh, fv⟩ := field_val hi lo
      simp only [lift, bind_ok]
      rw [sh, bind_ok]
      apply WP.spec_bind (level_spec _)
      intro b hb
      rw [WP.spec_ok, hb, fv]
      simp [secBad, snd, e11]

theorem srcroute_spec (size pointer : U8) (d : ip.Direction) :
    ip.source_route_breaks size pointer d ⦃ b =>
      b = (routeBad size.val pointer.val || (dlv d && decide (pointer.val ≤ size.val))) ⦄ := by
  unfold ip.source_route_breaks
  apply WP.spec_bind (route_spec size pointer)
  intro b hb
  split
  · rename_i h; rw [WP.spec_ok, ← hb, h]; rfl
  · rename_i h
    have : b = false := by simpa using h
    rw [← hb, this]
    cases d <;> simp [dlv, UScalar.le_equiv, bind_ok, WP.spec_ok]

theorem option_spec (kind size pointer flags : U8) (d : ip.Direction) :
    ip.option_breaks kind size pointer flags d ⦃ b =>
      b = optBadD (snd d) (dlv d) kind.val size.val pointer.val flags.val ⦄ := by
  unfold ip.option_breaks
  split
  · simpa [optBadD, openBad, optBad, lit] using ts_spec size pointer flags d
  · simpa [optBadD, openBad, optBad, lit] using route_spec size pointer
  · simpa [optBadD, openBad, optBad, lit] using srcroute_spec size pointer d
  · simpa [optBadD, openBad, optBad, lit] using srcroute_spec size pointer d
  · rw [WP.spec_ok]
    simp only [optBadD, openBad, optBad, lit]
    by_cases h : size.val = 4
    · have : size = 4#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [this]
    · have : size ≠ 4#u8 := fun e => h (by rw [e]; rfl)
      simp [this, h]
  · simpa [optBadD, openBad, optBad, lit] using sec_spec size pointer flags d
  · rename_i n68 n7 n131 n137 n148 n130
    have a : kind.val ≠ 68 := fun h => n68 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have b : kind.val ≠ 7 := fun h => n7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have c : kind.val ≠ 131 := fun h => n131 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have d' : kind.val ≠ 137 := fun h => n137 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have e : kind.val ≠ 148 := fun h => n148 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have f : kind.val ≠ 130 := fun h => n130 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [WP.spec_ok]; simp [optBadD, openBad, optBad, a, b, c, d', e, f]

/-- A Security option the spec reads as one a sender may not send. -/
def SecBadOpt : RawOption → Prop
  | .tlv t len d => t = 130 ∧ (len ≠ 11 ∨ ¬ Ipv4SecurityLevel (BitVec.ofNat 16 (be16 d 0)))
  | .single _ => False

instance (r : RawOption) : Decidable (SecBadOpt r) := by
  cases r <;> unfold SecBadOpt <;> infer_instance

theorem optBad_iff (s : Bool) (pos k len ptr fl : Nat) (d : Bytes)
    (hp : 3 ≤ len → byteAt d 0 = ptr) (hf : 4 ≤ len → byteAt d 1 = fl) :
    optBad s k len ptr fl =
      decide (ipv4OptionErrors pos (.tlv k len d) s ≠ [] ∨ (s = true ∧ SecBadOpt (.tlv k len d))) := by
  unfold ipv4OptionErrors optBad
  by_cases k68 : k = 68
  · subst k68
    simp only [↓reduceIte, SecBadOpt]
    by_cases l4 : len < 4
    · simp [tsBad, l4]
    · rw [hp (by omega), hf (by omega)]
      simp only [tsBad, l4, ↓reduceIte]
      cases s <;> split_ifs <;> simp_all
  · simp only [k68, ↓reduceIte]
    by_cases kr : k = 131 ∨ k = 137 ∨ k = 7
    · have n130 : k ≠ 130 := by omega
      simp only [kr, ↓reduceIte]
      by_cases l3 : len < 3
      · simp [routeBad, l3]
      · rw [hp (by omega)]
        simp only [routeBad, l3, ↓reduceIte]
        rcases kr with rfl | rfl | rfl <;> split_ifs <;> simp_all [SecBadOpt]
    · simp only [kr, ↓reduceIte]
      by_cases k148 : k = 148
      · subst k148
        by_cases l : len = 4 <;> simp [l, SecBadOpt]
      · simp only [k148, false_and, ↓reduceIte]
        by_cases k130 : k = 130
        · subst k130
          by_cases l11 : len = 11
          · have b : be16 d 0 = ptr * 256 + fl := by
              have two : beNat d 0 2 = byteAt d 0 * 256 + byteAt d (0 + 1) := by
                simp [beNat, List.range_succ]
              unfold be16
              rw [two, hp (by omega), hf (by omega)]
            simp [secBad, SecBadOpt, b, l11]
          · simp [secBad, SecBadOpt, l11]
        · simp [k130, SecBadOpt]

/-- The octet at `i` of the header, zero past its sixty. -/
def oct (header : Std.Array U8 60#usize) (i : Nat) : Nat := if i < 60 then header.val[i]!.val else 0

@[step] theorem octet_spec (header : Std.Array U8 60#usize) (i : Usize) :
    ip.octet header i ⦃ x => x.val = oct header i.val ⦄ := by
  unfold ip.octet oct
  split
  · rename_i h
    have h' : i.val < 60 := by scalar_tac
    have hl : i.val < header.val.length := by simp; omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
      getElem!_pos header.val i.val hl, WP.spec_ok, h', ↓reduceIte]
  · rename_i h
    have h' : ¬ i.val < 60 := by scalar_tac
    rw [WP.spec_ok]; simp [h']

/-- What the step over one option gives: the end of the options at End of
Option List, the next octet after No Operation, `Option` when a multi-octet
option does not frame (no length octet within the header, a length below
two, or one past the header) or breaks a rule, else the octet after it. -/
theorem next_spec (header : Std.Array U8 60#usize) (pos L : Usize) (d : ip.Direction) (hpos : pos.val < L.val)
    (hL : L.val ≤ 60) :
    ip.next_v4_option header pos L d ⦃ r =>
      (oct header pos.val = 0 ∧ r = .Ok L) ∨
      (oct header pos.val = 1 ∧ ∃ q : Usize, r = .Ok q ∧ q.val = pos.val + 1) ∨
      (2 ≤ oct header pos.val ∧ (L.val ≤ pos.val + 1 ∨ oct header (pos.val + 1) < 2 ∨
        L.val < pos.val + oct header (pos.val + 1)) ∧ r = .Err .Option) ∨
      (2 ≤ oct header pos.val ∧ pos.val + 1 < L.val ∧ 2 ≤ oct header (pos.val + 1) ∧
        pos.val + oct header (pos.val + 1) ≤ L.val ∧
        optBadD (snd d) (dlv d) (oct header pos.val) (oct header (pos.val + 1))
          (oct header (pos.val + 2)) (oct header (pos.val + 3)) = true ∧ r = .Err .Option) ∨
      (2 ≤ oct header pos.val ∧ pos.val + 1 < L.val ∧ 2 ≤ oct header (pos.val + 1) ∧
        pos.val + oct header (pos.val + 1) ≤ L.val ∧
        optBadD (snd d) (dlv d) (oct header pos.val) (oct header (pos.val + 1))
          (oct header (pos.val + 2)) (oct header (pos.val + 3)) = false ∧
        ∃ q : Usize, r = .Ok q ∧ q.val = pos.val + oct header (pos.val + 1)) ⦄ := by
  unfold ip.next_v4_option
  step as ⟨kind, hk⟩
  split
  · rename_i h0
    have : kind.val = 0 := by rw [h0]; rfl
    rw [WP.spec_ok]; left; exact ⟨by omega, rfl⟩
  split
  · rename_i h0 h1
    have : kind.val = 1 := by rw [h1]; rfl
    step as ⟨q, hq⟩
    right; left; exact ⟨by omega, q, rfl, hq⟩
  rename_i h0 h1
  have k2 : 2 ≤ kind.val := by
    have a : kind.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have b : kind.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  step as ⟨i, hi⟩
  split
  · have : L.val ≤ pos.val + 1 := by scalar_tac
    rw [WP.spec_ok]; right; right; left; exact ⟨by omega, Or.inl this, rfl⟩
  have hi1 : pos.val + 1 < L.val := by scalar_tac
  step as ⟨size, hsize⟩
  step as ⟨i1, hi1'⟩
  step as ⟨pointer, hpointer⟩
  step as ⟨i2, hi2⟩
  step as ⟨flags, hflags⟩
  rw [hi] at hsize; rw [hi1'] at hpointer; rw [hi2] at hflags
  split
  · have : size.val < 2 := by scalar_tac
    rw [WP.spec_ok]; right; right; left; exact ⟨by omega, Or.inr (Or.inl (by omega)), rfl⟩
  have s2 : 2 ≤ size.val := by scalar_tac
  simp only [lift, bind_ok]
  step as ⟨e, he⟩
  rw [core.convert.num.FromUsizeU8.from_val_eq] at he
  split
  · have : L.val < e.val := by scalar_tac
    rw [WP.spec_ok]; right; right; left
    exact ⟨by omega, Or.inr (Or.inr (by omega)), rfl⟩
  have hel : e.val ≤ L.val := by scalar_tac
  apply WP.spec_bind (option_spec kind size pointer flags d)
  intro b hb
  rw [hk, hsize, hpointer, hflags] at hb
  split
  · rename_i hbt
    rw [WP.spec_ok]; right; right; right; left
    exact ⟨by omega, hi1, by omega, by omega, by rw [← hb]; exact hbt, rfl⟩
  · rename_i hbf
    rw [WP.spec_ok]
    right; right; right; right
    refine ⟨by omega, hi1, by omega, by omega, by rw [← hb]; simpa using hbf, e, rfl, ?_⟩
    rw [he, hsize]


/-- The header's first `L` octets, as the spec reads them. -/
abbrev hb (header : Std.Array U8 60#usize) (L : Nat) : Bytes := (wire header.val).take L

theorem hb_length (header : Std.Array U8 60#usize) (L : Nat) (hL : L ≤ 60) :
    (hb header L).length = L := by simp [hb]; omega

theorem hb_get (header : Std.Array U8 60#usize) (L i : Nat) (hL : L ≤ 60) (hi : i < L) :
    ((hb header L)[i]'(by rw [hb_length header L hL]; exact hi)).toNat = oct header i := by
  have h60 : i < 60 := by omega
  have hl : i < header.val.length := by simp; omega
  simp [hb, oct, h60]

theorem hb_drop (header : Std.Array U8 60#usize) (L i : Nat) (hL : L ≤ 60) (hi : i < L) :
    (hb header L).drop i = (hb header L)[i]'(by rw [hb_length header L hL]; exact hi) ::
      (hb header L).drop (i + 1) :=
  List.drop_eq_getElem_cons _

theorem hb_drop_nil (header : Std.Array U8 60#usize) (L i : Nat) (hL : L ≤ 60) (hi : L ≤ i) :
    (hb header L).drop i = [] := by
  apply List.drop_eq_nil_of_le; rw [hb_length header L hL]; exact hi

/-- The items of a framing all break no rule. -/
def AllOk (f : OptionFraming) : Prop := ∀ p o, (p, o) ∈ f.items → ipv4OptionErrors p o = []

theorem frame0 (pos : Nat) (t : UInt8) (rest : Bytes) (h : t.toNat = 0) :
    frameIpv4Options pos (t :: rest) =
      { items := [(pos, .single 0)], padStart := pos + 1, padding := rest, error := none } := by
  rw [frameIpv4Options.eq_def]; simp [h]

theorem frame1 (pos : Nat) (t : UInt8) (rest : Bytes) (h : t.toNat = 1) :
    frameIpv4Options pos (t :: rest) =
      { frameIpv4Options (pos + 1) rest with
        items := (pos, .single 1) :: (frameIpv4Options (pos + 1) rest).items } := by
  rw [frameIpv4Options.eq_def]; simp [h]

theorem frame_short (pos : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1) :
    (frameIpv4Options pos [t]).error ≠ none := by
  rw [frameIpv4Options]; simp [h0, h1]

theorem frame_bad (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1)
    (bad : len.toNat < 2 ∨ len.toNat - 2 > data.length) :
    (frameIpv4Options pos (t :: len :: data)).error ≠ none := by
  rw [frameIpv4Options]
  have : len.toNat ≤ 1 ∨ data.length < len.toNat - 2 := by omega
  simp [h0, h1, this]

theorem frame_tlv (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1)
    (good : ¬ (len.toNat < 2 ∨ len.toNat - 2 > data.length)) :
    frameIpv4Options pos (t :: len :: data) =
      { frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2)) with
        items := (pos, .tlv t.toNat len.toNat (data.take (len.toNat - 2))) ::
          (frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2))).items } := by
  rw [frameIpv4Options]; simp only [h0, h1, good, ↓reduceIte]

/-- A multi-octet option the framing accepts has its length octet in the header. -/
theorem decomp (header : Std.Array U8 60#usize) (L pos : Nat) (hL : L ≤ 60) (t : UInt8)
    (tn0 : t.toNat ≠ 0) (tn1 : t.toNat ≠ 1)
    (herr : (frameIpv4Options pos (t :: (hb header L).drop (pos + 1))).error = none) :
    pos + 1 < L ∧ ∃ u : UInt8, (hb header L).drop (pos + 1) = u :: (hb header L).drop (pos + 2) ∧
      u.toNat = oct header (pos + 1) ∧ ¬ (u.toNat < 2 ∨ u.toNat - 2 > ((hb header L).drop (pos + 2)).length) := by
  by_cases h1L : pos + 1 < L
  · refine ⟨h1L, ?_⟩
    have hd1 := hb_drop header L (pos + 1) hL h1L
    have hu := hb_get header L (pos + 1) hL h1L
    generalize (hb header L)[pos + 1]'(by rw [hb_length header L hL]; exact h1L) = u at hd1 hu
    refine ⟨u, hd1, hu, fun bad => ?_⟩
    rw [hd1] at herr
    exact frame_bad pos t u _ tn0 tn1 bad herr
  · rw [hb_drop_nil header L (pos + 1) hL (by omega)] at herr
    exact absurd herr (frame_short pos t tn0 tn1)

theorem byteAt_hb (header : Std.Array U8 60#usize) (L j n i : Nat) (hL : L ≤ 60) (hi : i < n)
    (hji : j + i < L) : byteAt (((hb header L).drop j).take n) i = oct header (j + i) := by
  have := hb_get header L (j + i) hL hji
  unfold byteAt
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
    List.getElem?_eq_getElem (by rw [hb_length header L hL]; exact hji)]
  simpa using this


end Ipv4Options
