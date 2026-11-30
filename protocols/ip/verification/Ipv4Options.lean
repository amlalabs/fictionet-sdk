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

/-! ## The walk over the framed options

`walkOk` reads the framed options in order the way the check does: before
sending, an option whose kind appeared before, or the second source route,
stops it (`onceBad`, on the bits `once_bit` gives), and so does an option that
breaks a rule of its definition (`optErr`). -/

/-- The bit `once_bit` gives a kind and a length. -/
def bitNum (k len : Nat) : Nat :=
  if k = 130 then (if len = 11 then 1 else 0)
  else if k = 131 then 2 else if k = 137 then 4 else if k = 7 then 8
  else if k = 136 then (if len = 4 then 16 else 0)
  else if k = 68 then 32 else 0

/-- The bit of a framed option. -/
def bitOf : RawOption → Nat
  | .single _ => 0
  | .tlv t len _ => bitNum t len

/-- `check_once` refuses: before sending, the bit was seen, or both source
routes are there. -/
def onceBad (s : Bool) (seen b : Nat) : Bool :=
  s && (seen &&& b != 0 || (seen ||| b) &&& 6 == 6)

/-- An option breaks a rule of its definition, or, before sending, is a
Security option that may not be sent. -/
def optErr (s : Bool) (p : Nat) (r : RawOption) : Bool :=
  decide (ipv4OptionErrors p r s ≠ [] ∨ (s = true ∧ SecBadOpt r))

/-- A framed Loose or Strict Source Route whose pointer is not past its
length: a source route that is not complete (RFC 791 3.1: "If the pointer is
greater than the length, the source route is empty"). -/
def openRoute : RawOption → Bool
  | .tlv t len d => decide ((t = 131 ∨ t = 137) ∧ byteAt d 0 ≤ len)
  | .single _ => false

/-- The check's walk over framed options, from the once bits `seen`; `dl`, on
delivery, also stops at a source route that is not complete. -/
def walkOk (s dl : Bool) : Nat → List (Nat × RawOption) → Bool
  | _, [] => true
  | seen, (p, r) :: rest =>
    if onceBad s seen (bitOf r) then false
    else if optErr s p r || (dl && openRoute r) then false
    else walkOk s dl (if s then seen ||| bitOf r else seen) rest

/-- The rules of one framed option in a direction, on numbers, are those of
the framed option: its errors, before sending a Security option that may not
be sent, and on delivery a source route that is not complete. -/
theorem optBadD_iff (s dl : Bool) (pos k len ptr fl : Nat) (d : Bytes)
    (hp : 3 ≤ len → byteAt d 0 = ptr) (hf : 4 ≤ len → byteAt d 1 = fl) :
    optBadD s dl k len ptr fl = (optErr s pos (.tlv k len d) || (dl && openRoute (.tlv k len d))) := by
  unfold optBadD
  rw [optBad_iff s pos k len ptr fl d hp hf]
  simp only [optErr]
  by_cases h3 : 3 ≤ len
  · simp [openBad, openRoute, hp h3]
  · by_cases hk : k = 131 ∨ k = 137
    · have : ipv4OptionErrors pos (.tlv k len d) s ≠ [] := by
        unfold ipv4OptionErrors
        rcases hk with rfl | rfl <;> simp [show len < 3 by omega]
      simp [this]
    · simp only [not_or] at hk
      simp [openBad, openRoute, hk.1, hk.2]

theorem once_spec (k len : U8) : ip.once_bit k len ⦃ b => b.val = bitNum k.val len.val ⦄ := by
  unfold ip.once_bit
  split
  · split
    · rename_i hl
      have : len.val = 11 := by rw [hl]; rfl
      rw [WP.spec_ok]; simp [bitNum, lit, this]
    · rename_i hl
      have : len.val ≠ 11 := fun e => hl (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [WP.spec_ok]; simp [bitNum, lit, this]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · split
    · rename_i hl
      have : len.val = 4 := by rw [hl]; rfl
      rw [WP.spec_ok]; simp [bitNum, lit, this]
    · rename_i hl
      have : len.val ≠ 4 := fun e => hl (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [WP.spec_ok]; simp [bitNum, lit, this]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · rename_i n130 n131 n137 n7 n136 n68
    have a : k.val ≠ 130 := fun h => n130 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have b : k.val ≠ 131 := fun h => n131 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have c : k.val ≠ 137 := fun h => n137 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have d : k.val ≠ 7 := fun h => n7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have e : k.val ≠ 136 := fun h => n136 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have f : k.val ≠ 68 := fun h => n68 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [WP.spec_ok]; simp [bitNum, a, b, c, d, e, f]

theorem check_once_spec (d : ip.Direction) (seen bit : U8) :
    ip.check_once d seen bit ⦃ r =>
      (onceBad (snd d) seen.val bit.val = true ∧ r = .Err .Option) ∨
      (onceBad (snd d) seen.val bit.val = false ∧ ∃ x : U8, r = .Ok x ∧
        x.val = if snd d then seen.val ||| bit.val else seen.val) ⦄ := by
  unfold ip.check_once
  cases d
  case Receive =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    right; exact ⟨by simp [onceBad, snd], seen, rfl, by simp [snd]⟩
  case Deliver =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    right; exact ⟨by simp [onceBad, snd], seen, rfl, by simp [snd]⟩
  case Send =>
    simp only [bind_ok, ↓reduceIte, lift]
    have va := UScalar.val_and seen bit
    have vo := UScalar.val_or seen bit
    split
    · rename_i h
      have : seen.val &&& bit.val ≠ 0 := by
        intro z; apply (bne_iff_ne).mp h; apply UScalar.eq_of_val_eq; rw [va, z]; rfl
      rw [WP.spec_ok]; left; refine ⟨?_, rfl⟩; simp [onceBad, snd, this]
    · rename_i h
      have z : seen.val &&& bit.val = 0 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr h)
        rw [← va, this]; rfl
      have v6 := UScalar.val_and (seen ||| bit) 6#u8
      split
      · rename_i h6
        have : (seen.val ||| bit.val) &&& 6 = 6 := by
          rw [← vo]; have := congrArg UScalar.val h6; rw [v6] at this; simpa using this
        rw [WP.spec_ok]; left; refine ⟨?_, rfl⟩; simp [onceBad, snd, this]
      · rename_i h6
        have : (seen.val ||| bit.val) &&& 6 ≠ 6 := by
          intro e; apply h6; apply UScalar.eq_of_val_eq; rw [v6, vo, show (6#u8 : U8).val = 6 from rfl, e]
        rw [WP.spec_ok]; right
        exact ⟨by simp [onceBad, snd, z, this], _, rfl, by rw [vo]; rfl⟩

/-- The first framed option of a non-empty, cleanly framed area starts at its
first octet and has the bit `once_bit` gives its first two octets. -/
theorem head_item (header : Std.Array U8 60#usize) (L pos : Nat) (hL : L ≤ 60) (hlt : pos < L)
    (herr : (frameIpv4Options pos ((hb header L).drop pos)).error = none) :
    ∃ r rest, (frameIpv4Options pos ((hb header L).drop pos)).items = (pos, r) :: rest ∧
      bitOf r = bitNum (oct header pos) (oct header (pos + 1)) := by
  have hdrop := hb_drop header L pos hL hlt
  have ht := hb_get header L pos hL hlt
  generalize (hb header L)[pos]'(by rw [hb_length header L hL]; exact hlt) = t at hdrop ht
  rw [hdrop] at herr ⊢
  by_cases t0 : t.toNat = 0
  · rw [frame0 _ _ _ t0]
    exact ⟨_, _, rfl, by simp [bitOf, bitNum, ← ht, t0]⟩
  by_cases t1 : t.toNat = 1
  · rw [frame1 _ _ _ t1]
    exact ⟨_, _, rfl, by simp [bitOf, bitNum, ← ht, t1]⟩
  obtain ⟨-, u, hd1, hu, fr⟩ := decomp header L pos hL t t0 t1 herr
  rw [hd1, frame_tlv _ _ _ _ t0 t1 fr]
  exact ⟨_, _, rfl, by simp [bitOf, ← ht, ← hu]⟩

theorem loop_spec (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k → pos.val ≤ L.val →
      (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).error = none →
      ip.check_v4_option_contents_loop header L d pos seen ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
        (r = .Ok () ↔ walkOk (snd d) (dlv d) seen.val
          (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).items = true) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk hle _
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [hb_drop_nil header L.val pos.val hL (by omega)]
    simp [walkOk, frameIpv4Options]
  | succ k ih =>
    intro pos seen hk hle herr
    by_cases hlt : pos.val < L.val
    · obtain ⟨r0, rest0, hitems, hbit0⟩ := head_item header L.val pos.val hL hlt herr
      have hdrop := hb_drop header L.val pos.val hL hlt
      have ht := hb_get header L.val pos.val hL hlt
      generalize (hb header L.val)[pos.val]'(by rw [hb_length header L.val hL]; exact hlt) = t at hdrop ht
      rw [ip.check_v4_option_contents_loop]
      have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_bind (once_spec i0 i2)
      intro bit hbit
      rw [hi0, hi2, hi1] at hbit
      apply WP.spec_bind (check_once_spec d seen bit)
      intro c hc
      rcases hc with ⟨bad0, rfl⟩ | ⟨ok0, x, rfl, hx⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        refine ⟨Or.inr trivial, ?_⟩
        rw [hitems]
        simp only [reduceCtorEq, false_iff, walkOk]
        rw [hbit0, ← hbit, bad0]
        simp
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (next_spec header pos L d hlt hL)
      intro r hr
      rw [hdrop] at herr hitems ⊢
      rcases hr with ⟨k0, rfl⟩ | ⟨k1, q, rfl, hq⟩ | ⟨k2, s1, rfl⟩ | ⟨k2, -, s2, -, bad, rfl⟩ |
        ⟨k2, -, s2, -, good, q, rfl, hq⟩
      · have t0 : t.toNat = 0 := by rw [ht]; exact k0
        simp only [bind_ok]
        have nil := hb_drop_nil header L.val L.val hL (le_refl _)
        apply WP.spec_mono (ih L x (by omega) (le_refl _) (by rw [nil]; simp [frameIpv4Options]))
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        rw [nil] at h2
        refine ⟨h1, ?_⟩
        rw [h2, frame0 _ _ _ t0]
        have b0 : bitNum (oct header pos.val) (oct header (pos.val + 1)) = 0 := by
          rw [← ht, t0]; simp [bitNum]
        rw [b0] at hbit
        rw [hbit] at ok0
        simp [walkOk, frameIpv4Options, bitOf, ok0, optErr, ipv4OptionErrors, SecBadOpt, openRoute]
      · have t1 : t.toNat = 1 := by rw [ht]; exact k1
        simp only [bind_ok]
        rw [frame1 _ _ _ t1] at herr ⊢
        simp only at herr
        apply WP.spec_mono (ih q x (by omega) (by omega) (by rw [hq]; exact herr))
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        have b0 : bitNum (oct header pos.val) (oct header (pos.val + 1)) = 0 := by
          rw [← ht, t1]; simp [bitNum]
        rw [b0] at hbit
        rw [hbit] at ok0 hx
        rw [h2, hq]
        have hx' : x.val = seen.val := by rw [hx]; split <;> simp
        simp [walkOk, bitOf, ok0, optErr, ipv4OptionErrors, SecBadOpt, openRoute, hx']
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, good⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        have hlen : ((hb header L.val).drop (pos.val + 2)).length = L.val - (pos.val + 2) := by
          rw [List.length_drop, hb_length header L.val hL]
        rw [hlen] at good
        exfalso; omega
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, fr⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp only [bind_tc_ok]
        rw [WP.spec_ok]
        refine ⟨Or.inr rfl, ?_⟩
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr]
        simp only [reduceCtorEq, false_iff]
        have hb2 := optBadD_iff (snd d) (dlv d) pos t.toNat u.toNat (oct header (pos.val + 2))
          (oct header (pos.val + 3))
          (((hb header L.val).drop (pos.val + 2)).take (u.toNat - 2))
          (fun h3 => by rw [byteAt_hb header L.val _ _ 0 hL (by omega) (by simp at fr; omega)])
          (fun h4 => by rw [byteAt_hb header L.val _ _ 1 hL (by omega) (by simp at fr; omega)])
        rw [← ht, ← hu] at bad
        rw [bad] at hb2
        have hbt : bitOf (.tlv t.toNat u.toNat (((hb header L.val).drop (pos.val + 2)).take
            (u.toNat - 2))) = bit.val := by
          rw [hbit]; simp [bitOf, ← ht, ← hu]
        simp only [walkOk, hbt, ok0, Bool.false_eq_true, ↓reduceIte, ← hb2]
        simp
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, fr⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        simp only [bind_ok]
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr] at herr ⊢
        simp only at herr
        have rest : ((hb header L.val).drop (pos.val + 2)).drop (u.toNat - 2) =
            (hb header L.val).drop q.val := by
          rw [List.drop_drop, hq, ← hu]; congr 1; simp at fr; omega
        have qpos : pos.val + u.toNat = q.val := by rw [hq, hu]
        rw [rest, qpos] at herr ⊢
        have hqL : q.val ≤ L.val := by
          rw [← qpos]; simp [hb_length header L.val hL] at fr; omega
        apply WP.spec_mono (ih q x (by omega) hqL herr)
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        rw [h2]
        have hb2 := optBadD_iff (snd d) (dlv d) pos t.toNat u.toNat (oct header (pos.val + 2))
          (oct header (pos.val + 3))
          (((hb header L.val).drop (pos.val + 2)).take (u.toNat - 2))
          (fun h3 => by rw [byteAt_hb header L.val _ _ 0 hL (by omega) (by simp at fr; omega)])
          (fun h4 => by rw [byteAt_hb header L.val _ _ 1 hL (by omega) (by simp at fr; omega)])
        rw [← ht, ← hu] at good
        rw [good] at hb2
        have hbt : bitOf (.tlv t.toNat u.toNat (((hb header L.val).drop (pos.val + 2)).take
            (u.toNat - 2))) = bit.val := by
          rw [hbit]; simp [bitOf, ← ht, ← hu]
        simp only [walkOk, hbt, ok0, Bool.false_eq_true, ↓reduceIte, ← hb2, hx]
    · rw [ip.check_v4_option_contents_loop]
      have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [hb_drop_nil header L.val pos.val hL (by omega)]
      simp [walkOk, frameIpv4Options]

/-- The check ends, refusing only with `Option`. -/
theorem loop_total (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k →
      ip.check_v4_option_contents_loop header L d pos seen ⦃ r => r = .Ok () ∨ r = .Err .Option ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact Or.inl trivial
  | succ k ih =>
    intro pos seen hk
    rw [ip.check_v4_option_contents_loop]
    by_cases hlt : pos.val < L.val
    · have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step as ⟨i0, _⟩
      step as ⟨i1, _⟩
      step as ⟨i2, _⟩
      apply WP.spec_bind (once_spec i0 i2)
      intro bit _
      apply WP.spec_bind (check_once_spec d seen bit)
      intro c hc
      rcases hc with ⟨-, rfl⟩ | ⟨-, x, rfl, -⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        exact Or.inr trivial
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (next_spec header pos L d hlt hL)
      intro r hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, q, rfl, hq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
        ⟨_, _, s2, _, _, q, rfl, hq⟩
      · simp only [bind_ok]
        exact ih L x (by omega)
      · simp only [bind_ok]
        exact ih q x (by omega)
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; exact Or.inr rfl
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; exact Or.inr rfl
      · simp only [bind_ok]
        exact ih q x (by omega)
    · have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      exact Or.inl trivial

/-- On receipt the walk passes exactly when no framed option breaks a rule of
its definition. -/
theorem walk_receive (seen : Nat) (items : List (Nat × RawOption)) :
    walkOk false false seen items = true ↔ ∀ p o, (p, o) ∈ items → ipv4OptionErrors p o = [] := by
  induction items generalizing seen with
  | nil => simp [walkOk]
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    simp only [walkOk, onceBad, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      optErr, Bool.false_eq_true, false_and, or_false, List.mem_cons, Prod.mk.injEq]
    by_cases h : ipv4OptionErrors p0 r0 = []
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro a p o m
        rcases m with ⟨rfl, rfl⟩ | m
        · exact h
        · exact a p o m
      · intro a p o m; exact a p o (Or.inr m)
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Bool.false_eq_true,
        false_iff, not_forall]
      exact ⟨p0, r0, Or.inl ⟨rfl, rfl⟩, h⟩

/-- On delivery the walk passes exactly when no framed option breaks a rule of
its definition and no source route is open. -/
theorem walk_deliver (seen : Nat) (items : List (Nat × RawOption)) :
    walkOk false true seen items = true ↔
      ∀ p o, (p, o) ∈ items → ipv4OptionErrors p o = [] ∧ openRoute o = false := by
  induction items generalizing seen with
  | nil => simp [walkOk]
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    by_cases h : ipv4OptionErrors p0 r0 = [] ∧ openRoute r0 = false
    · have hc : (optErr false p0 r0 || (true && openRoute r0)) = false := by
        simp [optErr, h.1, h.2]
      simp only [walkOk, onceBad, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc, ih]
      constructor
      · intro a p o m
        rcases List.mem_cons.mp m with e | m
        · simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact h
        · exact a p o m
      · intro a p o m; exact a p o (List.mem_cons_of_mem _ m)
    · have hc : (optErr false p0 r0 || (true && openRoute r0)) = true := by
        by_cases e : ipv4OptionErrors p0 r0 = []
        · have : openRoute r0 = true := by simpa [e] using h
          simp [this]
        · simp [optErr, e]
      simp only [walkOk, onceBad, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc]
      constructor
      · intro hf; cases hf
      · intro a; exact absurd (a p0 r0 (by simp)) h

/-- A run of the check, read twice. -/
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ fun x => P x ∧ Q x ⦄ := by
  cases m <;> simp_all

/-- The check accepts only an options area the spec frames without error. -/
theorem loop_frames (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k → pos.val ≤ L.val →
      ip.check_v4_option_contents_loop header L d pos seen ⦃ r =>
        r = .Ok () → (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).error = none ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk hle
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    intro _
    rw [hb_drop_nil header L.val pos.val hL (by omega)]
    simp [frameIpv4Options]
  | succ k ih =>
    intro pos seen hk hle
    by_cases hlt : pos.val < L.val
    · have hdrop := hb_drop header L.val pos.val hL hlt
      have ht := hb_get header L.val pos.val hL hlt
      generalize (hb header L.val)[pos.val]'(by rw [hb_length header L.val hL]; exact hlt) = t at hdrop ht
      rw [ip.check_v4_option_contents_loop]
      have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_bind (once_spec i0 i2)
      intro bit _
      apply WP.spec_bind (check_once_spec d seen bit)
      intro c hc
      rcases hc with ⟨-, rfl⟩ | ⟨-, x, rfl, -⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        intro h; cases h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (next_spec header pos L d hlt hL)
      intro r hr
      rw [hdrop]
      rcases hr with ⟨k0, rfl⟩ | ⟨k1, q, rfl, hq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
        ⟨k2, h1L, s2, hend, _, q, rfl, hq⟩
      · have t0 : t.toNat = 0 := by rw [ht]; exact k0
        simp only [bind_ok]
        apply WP.spec_mono (loop_total header L d hL (L.val - L.val) L x (by omega))
        intro _ _ _
        rw [frame0 _ _ _ t0]
      · have t1 : t.toNat = 1 := by rw [ht]; exact k1
        simp only [bind_ok]
        apply WP.spec_mono (ih q x (by omega) (by omega))
        intro r hr hok
        rw [frame1 _ _ _ t1]
        have := hr hok
        rw [hq] at this
        exact this
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; intro h; cases h
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; intro h; cases h
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        have hd1 := hb_drop header L.val (pos.val + 1) hL h1L
        have hu := hb_get header L.val (pos.val + 1) hL h1L
        generalize (hb header L.val)[pos.val + 1]'(by rw [hb_length header L.val hL]; exact h1L) = u at hd1 hu
        have hlen : ((hb header L.val).drop (pos.val + 2)).length = L.val - (pos.val + 2) := by
          rw [List.length_drop, hb_length header L.val hL]
        have fr : ¬ (u.toNat < 2 ∨ u.toNat - 2 > ((hb header L.val).drop (pos.val + 2)).length) := by
          rw [hlen]; omega
        simp only [bind_ok]
        apply WP.spec_mono (ih q x (by omega) (by omega))
        intro r hr hok
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr]
        have rest : ((hb header L.val).drop (pos.val + 2)).drop (u.toNat - 2) =
            (hb header L.val).drop q.val := by
          rw [List.drop_drop, hq, ← hu]; congr 1; omega
        have qpos : pos.val + u.toNat = q.val := by rw [hq, hu]
        simp only
        rw [rest, qpos]
        exact hr hok
    · rw [ip.check_v4_option_contents_loop]
      have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      intro _
      rw [hb_drop_nil header L.val pos.val hL (by omega)]
      simp [frameIpv4Options]

/-- `check_v4_option_contents` on delivery to this host, over a header of `L`
octets: it refuses only with `Option`, and accepts exactly when the spec frames
the options area without error, no framed option breaks a rule of its
definition, and no source route is open. -/
theorem contents_deliver (header : Std.Array U8 60#usize) (L : Usize) (h20 : 20 ≤ L.val)
    (hL : L.val ≤ 60) :
    ip.check_v4_option_contents header L .Deliver ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
      (r = .Ok () ↔ (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none ∧
        ∀ p o, (p, o) ∈ (frameIpv4Options 20 ((hb header L.val).drop 20)).items →
          ipv4OptionErrors p o = [] ∧ openRoute o = false) ⦄ := by
  have v : (20#usize : Usize).val = 20 := by simp
  by_cases hfr : (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none
  · have := loop_spec header L .Deliver hL (L.val - 20) 20#usize 0#u8 (by rw [v])
      (by rw [v]; exact h20) (by rw [v]; exact hfr)
    rw [v] at this
    apply WP.spec_mono this
    intro r ⟨a, b⟩
    exact ⟨a, b.trans ((walk_deliver _ _).trans ⟨fun h => ⟨hfr, h⟩, fun h => h.2⟩)⟩
  · have hf := loop_frames header L .Deliver hL (L.val - 20) 20#usize 0#u8 (by rw [v])
      (by rw [v]; exact h20)
    have ht := loop_total header L .Deliver hL (L.val - 20) 20#usize 0#u8 (by rw [v])
    rw [v] at hf
    apply WP.spec_mono (spec_both hf ht)
    intro r ⟨a, b⟩
    refine ⟨b, fun h => absurd (a h) hfr, fun h => absurd h.1 hfr⟩

/-- `check_v4_option_contents` on receipt, over a header of `L` octets whose
options area the spec frames without error: it refuses only with `Option`,
and accepts exactly when no framed option breaks a rule of its definition. -/
theorem contents_spec (header : Std.Array U8 60#usize) (L : Usize) (h20 : 20 ≤ L.val)
    (hL : L.val ≤ 60) (hfr : (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none) :
    ip.check_v4_option_contents header L .Receive ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
      (r = .Ok () ↔ AllOk (frameIpv4Options 20 ((hb header L.val).drop 20))) ⦄ := by
  have v : (20#usize : Usize).val = 20 := by simp
  have := loop_spec header L .Receive hL (L.val - 20) 20#usize 0#u8 (by rw [v])
    (by rw [v]; exact h20) (by rw [v]; exact hfr)
  rw [v] at this
  apply WP.spec_mono this
  intro r ⟨a, b⟩
  exact ⟨a, b.trans (walk_receive _ _)⟩

/-- `check_v4_option_contents` ends, refusing only with `Option`. -/
theorem contents_total (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction)
    (hL : L.val ≤ 60) :
    ip.check_v4_option_contents header L d ⦃ r => r = .Ok () ∨ r = .Err .Option ⦄ :=
  loop_total header L d hL L.val 20#usize 0#u8 (by omega)

end Ipv4Options
