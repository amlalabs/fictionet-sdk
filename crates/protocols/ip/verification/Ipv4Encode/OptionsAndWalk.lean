import FictionetProtoIp
import Ip.Facts.ProtoSpec
import IpCodecWire
import Ipv4Options
import Ipv4HeaderRfc
import CodecRfc.Span
import Library
import PzBe

/-! # The IPv4 header emitter against RFC 791 3.1 and RFC 1122 3.2.1

`ip::PutIpv4::new`, stated against the spec's sender rule `Ipv4Encodes`:
every header it builds, followed by data of the length it was given, is the
encoding of a datagram (`Ipv4Valid` when sending, Total Length, the header
checksum as `withChecksum` writes it, the Security levels, `ipv4Meaning`),
and that datagram carries the fields it was given. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4Encode

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The framing check `check_v4_options`

The check walks the options octet by octet with a count of option data
still to come and a state: 0 between options, 1 after a multi-octet type,
2 after End of Option List, 3 after an error. -/

/-- One octet `x` of the walk. -/
def cstep (left st x : Nat) : Nat × Nat :=
  if st = 0 then
    (if left ≠ 0 then (left - 1, 0) else if x = 0 then (0, 2) else if x = 1 then (0, 0)
      else (0, 1))
  else if st = 1 then (if 2 ≤ x then (x - 2, 0) else (left, 3))
  else if st = 2 then (if x ≠ 0 then (left, 3) else (left, 2))
  else (left, st)

/-- The walk over `l`. -/
def crun : Nat × Nat → List Nat → Nat × Nat
  | s, [] => s
  | s, x :: l => crun (cstep s.1 s.2 x) l

/-- The walk ends clean. -/
def cok (s : Nat × Nat) : Prop := s.2 ≠ 1 ∧ s.2 ≠ 3 ∧ s.1 = 0

theorem sat_sub (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hx := x.hBounds
  show (BitVec.ofNat _ (max 0 (x.val - y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have : x.val - y.val ≤ x.val := Nat.sub_le _ _
  exact Nat.lt_of_le_of_lt this hx

theorem sat_add_one (x : Usize) (h : x.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (core.num.Usize.saturating_add x 1#usize).val = x.val + 1 := by
  rw [core.num.Usize.saturating_add_val_eq, show (1#usize : Usize).val = 1 by simp]
  simp only [UScalar.max]
  omega

theorem opts_loop (bytes : Slice U8) : ∀ (k : Nat) (pos left : Usize) (st : U8),
    bytes.length - pos.val ≤ k →
    ip.check_v4_options_loop bytes pos left st ⦃ p =>
      (p.1.val, p.2.val) = crun (left.val, st.val) ((bytes.val.drop pos.val).map (·.val)) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos left st hk
    rw [ip.check_v4_options_loop]
    have : ¬ pos < Slice.len bytes := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    rfl
  | succ k ih =>
    intro pos left st hk
    rw [ip.check_v4_options_loop]
    by_cases hlt : pos.val < bytes.length
    · have hlt' : pos < Slice.len bytes := by scalar_tac
      have hl : pos.val < bytes.val.length := by scalar_tac
      have hget : bytes[pos]? = some (bytes.val[pos.val]'hl) := by
        simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
      have hd : bytes.val.drop pos.val = bytes.val[pos.val]'hl :: bytes.val.drop (pos.val + 1) :=
        List.drop_eq_getElem_cons hl
      have hmax : pos.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := bytes.property; scalar_tac
      simp only [hlt', ↓reduceIte, core.slice.Slice.get,
        core.slice.index.Usize.get, bind_ok, hget, lift]
      rw [hd]
      generalize bytes.val[pos.val]'hl = x
      have hrest := fun (l' : Usize) (s' : U8) => ih (core.num.Usize.saturating_add pos 1#usize)
        l' s' (by rw [sat_add_one pos hmax]; omega)
      rw [sat_add_one pos hmax] at hrest
      have hx := x.hBounds
      split
      · split
        · rename_i hz
          have : left.val ≠ 0 := fun e => (bne_iff_ne).mp hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
          simp only [bind_ok]
          apply WP.spec_mono (hrest _ _)
          intro p hp
          rw [hp, sat_sub]
          simp [crun, cstep, this, Ipv4Options.lit]
        · rename_i hz
          have z : left.val = 0 := by
            have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hz); rw [this]; rfl
          split
          · simp only [bind_ok]
            apply WP.spec_mono (hrest _ _)
            intro p hp
            rw [hp]; simp [crun, cstep, z, Ipv4Options.lit]
          · simp only [bind_ok]
            apply WP.spec_mono (hrest _ _)
            intro p hp
            rw [hp]; simp [crun, cstep, z, Ipv4Options.lit]
          · rename_i n0 n1
            have a : x.val ≠ 0 := fun h => n0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            have b : x.val ≠ 1 := fun h => n1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            simp only [bind_ok]
            apply WP.spec_mono (hrest _ _)
            intro p hp
            rw [hp]; simp [crun, cstep, z, a, b, Ipv4Options.lit]
      · split
        · rename_i h2
          have : 2 ≤ x.val := by scalar_tac
          simp only [bind_ok]
          apply WP.spec_mono (hrest _ _)
          intro p hp
          rw [hp, sat_sub, core.convert.num.FromUsizeU8.from_val_eq]
          simp [crun, cstep, this, Ipv4Options.lit]
        · rename_i h2
          have : ¬ 2 ≤ x.val := by scalar_tac
          simp only [bind_ok]
          apply WP.spec_mono (hrest _ _)
          intro p hp
          rw [hp]; simp [crun, cstep, this, Ipv4Options.lit]
      · split
        · rename_i hz
          have : x.val ≠ 0 := fun e => (bne_iff_ne).mp hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
          simp only [bind_ok]
          apply WP.spec_mono (hrest _ _)
          intro p hp
          rw [hp]; simp [crun, cstep, this, Ipv4Options.lit]
        · rename_i hz
          have z : x.val = 0 := by
            have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hz); rw [this]; rfl
          simp only [bind_ok]
          apply WP.spec_mono (hrest _ _)
          intro p hp
          rw [hp]; simp [crun, cstep, z, Ipv4Options.lit]
      · rename_i n0 n1 n2
        have a : st.val ≠ 0 := fun h => n0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        have b : st.val ≠ 1 := fun h => n1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        have c : st.val ≠ 2 := fun h => n2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp only [bind_ok]
        apply WP.spec_mono (hrest _ _)
        intro p hp
        rw [hp]; simp [crun, cstep, a, b, c]
    · have : ¬ pos < Slice.len bytes := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      rfl

/-- The walk's state as the spec's walk keeps it (`Ipv4HeaderRfc.ostep`). -/
def toO (left st : Nat) : Ipv4HeaderRfc.OSt :=
  ⟨decide (st = 2), decide (st = 1), if st = 0 then left else 0⟩

/-- With more option data to come than octets left, the walk only counts down. -/
theorem crun_drain (l : List Nat) : ∀ left, l.length < left → crun (left, 0) l = (left - l.length, 0) := by
  induction l with
  | nil => intro left _; simp [crun]
  | cons x l ih =>
    intro left h
    simp only [List.length_cons] at h
    simp only [crun, cstep, ↓reduceIte, show left ≠ 0 by omega, ne_eq, not_false_eq_true]
    rw [ih (left - 1) (by omega)]
    simp only [List.length_cons, Prod.mk.injEq, and_true]
    omega

theorem crun_dead (l : List Nat) (left st : Nat) (h : 3 ≤ st) : crun (left, st) l = (left, st) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [crun, cstep, show st ≠ 0 by omega, show st ≠ 1 by omega, show st ≠ 2 by omega,
      ↓reduceIte]
    exact ih

/-- The check's walk ends clean exactly when the spec's walk does. -/
theorem crun_orun (l : List Nat) : ∀ (left st : Nat), st ≤ 3 → ((st = 1 ∨ st = 2) → left = 0) →
    (cok (crun (left, st) l) ↔
      (st < 3 ∧ ∃ τ, Ipv4HeaderRfc.orun (toO left st) l l.length = some τ ∧ Ipv4HeaderRfc.Clean τ)) := by
  induction l with
  | nil =>
    intro left st h3 inv
    simp only [crun, cok, Ipv4HeaderRfc.orun, Option.some.injEq, exists_eq_left',
      Ipv4HeaderRfc.Clean, toO]
    by_cases s0 : st = 0
    · subst s0; simp
    by_cases s1 : st = 1
    · subst s1; simp
    by_cases s2 : st = 2
    · subst s2; simp [inv (Or.inr rfl)]
    · have : st = 3 := by omega
      subst this; simp
  | cons x l ih =>
    intro left st h3 inv
    by_cases s3 : 3 ≤ st
    · rw [crun_dead _ _ _ s3]
      simp only [cok]
      constructor
      · intro h; omega
      · intro h; omega
    simp only [crun]
    simp only [Ipv4HeaderRfc.orun, List.length_cons, Nat.add_sub_cancel]
    by_cases s0 : st = 0
    · subst s0
      by_cases hl : left = 0
      · subst hl
        by_cases x0 : x = 0
        · subst x0
          rw [show cstep 0 0 0 = (0, 2) by simp [cstep], ih 0 2 (by omega) (fun _ => rfl)]
          simp [toO, Ipv4HeaderRfc.ostep]
        by_cases x1 : x = 1
        · subst x1
          rw [show cstep 0 0 1 = (0, 0) by simp [cstep], ih 0 0 (by omega) (fun h => by omega)]
          simp [toO, Ipv4HeaderRfc.ostep]
        · rw [show cstep 0 0 x = (0, 1) by simp [cstep, x0, x1]]
          rw [ih 0 1 (by omega) (fun _ => rfl)]
          simp [toO, Ipv4HeaderRfc.ostep, x0, x1]
      · rw [show cstep left 0 x = (left - 1, 0) by simp [cstep, hl]]
        rw [ih (left - 1) 0 (by omega) (fun h => by omega)]
        simp [toO, Ipv4HeaderRfc.ostep, show 0 < left by omega]
    by_cases s1 : st = 1
    · subst s1
      have l0 := inv (Or.inl rfl)
      subst l0
      by_cases x2 : 2 ≤ x
      · rw [show cstep 0 1 x = (x - 2, 0) by simp [cstep, x2]]
        by_cases over : x - 2 > l.length
        · rw [crun_drain l (x - 2) over]
          simp [cok, toO, Ipv4HeaderRfc.ostep, over]
          omega
        · rw [ih (x - 2) 0 (by omega) (fun h => by omega)]
          simp [toO, Ipv4HeaderRfc.ostep, show ¬ x < 2 by omega, over]
      · rw [show cstep 0 1 x = (0, 3) by simp [cstep, x2]]
        rw [crun_dead _ _ _ (le_refl 3)]
        simp [cok, toO, Ipv4HeaderRfc.ostep, show x < 2 by omega]
    have s2 : st = 2 := by omega
    subst s2
    have l0 := inv (Or.inr rfl)
    subst l0
    by_cases x0 : x = 0
    · subst x0
      rw [show cstep 0 2 0 = (0, 2) by simp [cstep]]
      rw [ih 0 2 (by omega) (fun _ => rfl)]
      simp [toO, Ipv4HeaderRfc.ostep]
    · rw [show cstep 0 2 x = (0, 3) by simp [cstep, x0]]
      rw [crun_dead _ _ _ (le_refl 3)]
      simp [cok, toO, Ipv4HeaderRfc.ostep, x0]

/-- `check_v4_options` accepts exactly the options areas the spec frames
without error and with zero padding, and refuses only with `Option`. -/
theorem opts_spec (bytes : Slice U8) :
    ip.check_v4_options bytes ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
      (r = .Ok () ↔ ((frameIpv4Options 20 (wire bytes.val)).error = none ∧
        ∀ k, k < (frameIpv4Options 20 (wire bytes.val)).padding.length →
          byteAt (frameIpv4Options 20 (wire bytes.val)).padding k = 0)) ⦄ := by
  unfold ip.check_v4_options
  have run := opts_loop bytes bytes.length 0#usize 0#usize 0#u8 (by simp)
  apply WP.spec_bind run
  intro p hp
  obtain ⟨left, st⟩ := p
  simp only [show (0#usize : Usize).val = 0 by simp, show (0#u8 : U8).val = 0 by simp,
    List.drop_zero] at hp
  have key := crun_orun (bytes.val.map (·.val)) 0 0 (by omega) (by omega)
  rw [← hp] at key
  have fr := Ipv4HeaderRfc.frame_iff (wire bytes.val) 20
  have nat_eq : Ipv4HeaderRfc.nats (wire bytes.val) = bytes.val.map (·.val) := by
    simp [Ipv4HeaderRfc.nats]
  rw [nat_eq, List.length_map] at fr
  have o0 : toO 0 0 = Ipv4HeaderRfc.normal := rfl
  rw [o0, List.length_map] at key
  have iff : cok (left.val, st.val) ↔ ((frameIpv4Options 20 (wire bytes.val)).error = none ∧
      ∀ k, k < (frameIpv4Options 20 (wire bytes.val)).padding.length →
        byteAt (frameIpv4Options 20 (wire bytes.val)).padding k = 0) := by
    rw [key, ← fr]; simp
  simp only [cok] at iff
  show WP.spec (if st = 1#u8 then _ else _) _
  split
  · rename_i h1
    have : st.val = 1 := by rw [h1]; rfl
    rw [WP.spec_ok]; refine ⟨Or.inr rfl, ?_⟩; simp only [reduceCtorEq, false_iff]
    rw [← iff]; omega
  split
  · rename_i h1 h3
    have : st.val = 3 := by rw [h3]; rfl
    rw [WP.spec_ok]; refine ⟨Or.inr rfl, ?_⟩; simp only [reduceCtorEq, false_iff]
    rw [← iff]; omega
  rename_i h1 h3
  have n1 : st.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  have n3 : st.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  split
  · rename_i hz
    have : left.val ≠ 0 := fun e => (bne_iff_ne).mp hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
    rw [WP.spec_ok]; refine ⟨Or.inr rfl, ?_⟩; simp only [reduceCtorEq, false_iff]
    rw [← iff]; omega
  · rename_i hz
    have z : left.val = 0 := by
      have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hz); rw [this]; rfl
    rw [WP.spec_ok]; refine ⟨Or.inl rfl, ?_⟩; simp only [true_iff]
    rw [← iff]; omega


/-! ## The walk before sending

What `walkOk true false 0` of the framed options gives: no option breaks a rule of
its definition when sending, no Security option a sender may not send, no
kind that appears twice, and not both source routes. -/

/-- The bits `once_bit` gives. -/
def bits : List Nat := [0, 1, 2, 4, 8, 16, 32]

theorem bitOf_mem (r : RawOption) : Ipv4Options.bitOf r ∈ bits := by
  cases r with
  | single t => simp [Ipv4Options.bitOf, bits]
  | tlv t len d =>
    simp only [Ipv4Options.bitOf, Ipv4Options.bitNum]
    split_ifs <;> simp [bits]

theorem or_lt : ∀ s, s < 64 → ∀ b ∈ bits, s ||| b < 64 := by decide

theorem and_mono : ∀ s, s < 64 → ∀ b ∈ bits, ∀ c ∈ bits,
    (s ||| b) &&& c = 0 → b &&& c = 0 := by decide

theorem six_mono : ∀ s, s < 64 → ∀ b ∈ bits, ∀ c ∈ bits,
    ((s ||| b) ||| c) &&& 6 ≠ 6 → (b ||| c) &&& 6 ≠ 6 := by decide

theorem and_mono_left : ∀ s, s < 64 → ∀ b ∈ bits, ∀ c ∈ bits,
    (s ||| b) &&& c = 0 → s &&& c = 0 := by decide

theorem six_mono_left : ∀ s, s < 64 → ∀ b ∈ bits, ∀ c ∈ bits,
    ((s ||| b) ||| c) &&& 6 ≠ 6 → (s ||| c) &&& 6 ≠ 6 := by decide

/-- One step of the walk before sending. -/
theorem walk_head (s p : Nat) (r : RawOption) (rest : List (Nat × RawOption))
    (h : Ipv4Options.walkOk true false s ((p, r) :: rest) = true) :
    s &&& Ipv4Options.bitOf r = 0 ∧ (s ||| Ipv4Options.bitOf r) &&& 6 ≠ 6 ∧
      ipv4OptionErrors p r true = [] ∧ ¬ Ipv4Options.SecBadOpt r ∧
      Ipv4Options.walkOk true false (s ||| Ipv4Options.bitOf r) rest = true := by
  unfold Ipv4Options.walkOk at h
  by_cases h1 : Ipv4Options.onceBad true s (Ipv4Options.bitOf r) = true
  · simp [h1] at h
  by_cases h2 : Ipv4Options.optErr true p r = true
  · simp [h1, h2] at h
  simp only [h1, h2, Bool.false_eq_true, Bool.false_and, Bool.or_false, ↓reduceIte] at h
  simp only [Ipv4Options.onceBad, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, not_or, not_not] at h1
  simp only [Ipv4Options.optErr, decide_eq_true_eq, not_or, not_and, ne_eq, not_not] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2 trivial, h⟩

/-- Every option the walk passes, before sending. -/
theorem walk_all (items : List (Nat × RawOption)) : ∀ s, s < 64 →
    Ipv4Options.walkOk true false s items = true → ∀ p r, (p, r) ∈ items →
      s &&& Ipv4Options.bitOf r = 0 ∧ (s ||| Ipv4Options.bitOf r) &&& 6 ≠ 6 ∧
      ipv4OptionErrors p r true = [] ∧ ¬ Ipv4Options.SecBadOpt r := by
  induction items with
  | nil => intro s _ _ p r m; cases m
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    intro s hs h p r m
    obtain ⟨a, b, c, d, w⟩ := walk_head s p0 r0 tl h
    rcases List.mem_cons.mp m with e | m
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨a, b, c, d⟩
    · have hs' := or_lt s hs _ (bitOf_mem r0)
      obtain ⟨a', b', c', d'⟩ := ih _ hs' w p r m
      exact ⟨and_mono_left s hs _ (bitOf_mem r0) _ (bitOf_mem r) a',
        six_mono_left s hs _ (bitOf_mem r0) _ (bitOf_mem r) b', c', d'⟩

/-- Two options the walk passes, the earlier first, before sending. -/
theorem walk_pairs (items : List (Nat × RawOption)) : ∀ s, s < 64 →
    Ipv4Options.walkOk true false s items = true →
    ∀ (i j pi pj : Nat) (ri rj : RawOption), i < j → items[i]? = some (pi, ri) →
      items[j]? = some (pj, rj) →
      Ipv4Options.bitOf ri &&& Ipv4Options.bitOf rj = 0 ∧
        (Ipv4Options.bitOf ri ||| Ipv4Options.bitOf rj) &&& 6 ≠ 6 := by
  induction items with
  | nil => intro s _ _ i j pi pj ri rj _ hi; simp at hi
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    intro s hs h i j pi pj ri rj hij hi hj
    obtain ⟨-, -, -, -, w⟩ := walk_head s p0 r0 tl h
    have hs' := or_lt s hs _ (bitOf_mem r0)
    match i, j, hij with
    | 0, j' + 1, _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨a, b, -, -⟩ := walk_all tl _ hs' w pj rj (List.mem_of_getElem? hj)
      exact ⟨and_mono s hs _ (bitOf_mem r0) _ (bitOf_mem rj) a,
        six_mono s hs _ (bitOf_mem r0) _ (bitOf_mem rj) b⟩
    | i' + 1, j' + 1, hij =>
      simp only [List.getElem?_cons_succ] at hi hj
      exact ih _ hs' w i' j' pi pj ri rj (by omega) hi hj

/-- The bit of a kind that appears at most once. -/
def bitK : Nat → Nat
  | 130 => 1
  | 131 => 2
  | 137 => 4
  | 7 => 8
  | 136 => 16
  | 68 => 32
  | _ => 0

theorem once_bitOf (r : RawOption) (k : Nat) (h : (decodeIpv4Option r).onceKind = some k) :
    Ipv4Options.bitOf r = bitK k ∧ bitK k ≠ 0 := by
  cases r with
  | single t =>
    simp only [decodeIpv4Option] at h
    split at h <;> simp_all [Ipv4Option.onceKind]
  | tlv t len d =>
    simp only [decodeIpv4Option] at h
    simp only [Ipv4Options.bitOf, Ipv4Options.bitNum]
    split_ifs at h <;> simp_all [Ipv4Option.onceKind, bitK]

theorem sr_bitOf (r : RawOption) (h : (decodeIpv4Option r).isSourceRoute = true) :
    ((decodeIpv4Option r).onceKind = some 131 ∧ Ipv4Options.bitOf r = 2) ∨
      ((decodeIpv4Option r).onceKind = some 137 ∧ Ipv4Options.bitOf r = 4) := by
  have kinds : ∀ o : Ipv4Option, o.isSourceRoute = true →
      o.onceKind = some 131 ∨ o.onceKind = some 137 := by
    intro o ho
    cases o <;> simp_all [Ipv4Option.isSourceRoute, Ipv4Option.onceKind]
  rcases kinds _ h with k | k
  · exact Or.inl ⟨k, (once_bitOf r 131 k).1⟩
  · exact Or.inr ⟨k, (once_bitOf r 137 k).1⟩

/-- Before sending, an options area the spec frames without error, with zero
padding, that the walk passes, breaks no option rule. -/
theorem send_no_option_error (area : Bytes) (fe : (frameIpv4Options 20 area).error = none)
    (fp : ∀ k, k < (frameIpv4Options 20 area).padding.length →
      byteAt (frameIpv4Options 20 area).padding k = 0)
    (hw : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 area).items = true) :
    ∀ e, ¬ Ipv4OptionsError area e true := by
  intro e ho
  rcases ho with f | ⟨p, r, mem, err⟩ | ⟨i, j, pi, pj, ri, rj, k, hij, hi, hj, ki, kj, -⟩ |
    ⟨i, j, pi, pj, ri, rj, hij, hi, hj, si, sj, ne, -⟩ | ⟨k, hk, hz, -⟩
  · rw [fe] at f; cases f
  · obtain ⟨-, -, c, -⟩ := walk_all _ 0 (by omega) hw p r mem
    rw [c] at err; cases err
  · obtain ⟨a, -⟩ := walk_pairs _ 0 (by omega) hw i j pi pj ri rj hij hi hj
    obtain ⟨bi, nz⟩ := once_bitOf ri k ki
    obtain ⟨bj, -⟩ := once_bitOf rj k kj
    rw [bi, bj, Nat.and_self] at a
    exact nz a
  · obtain ⟨-, b⟩ := walk_pairs _ 0 (by omega) hw i j pi pj ri rj hij hi hj
    rcases sr_bitOf ri si with ⟨ki, bi⟩ | ⟨ki, bi⟩ <;>
      rcases sr_bitOf rj sj with ⟨kj, bj⟩ | ⟨kj, bj⟩
    · rw [ki, kj] at ne; exact ne rfl
    · rw [bi, bj] at b; exact b (by decide)
    · rw [bi, bj] at b; exact b (by decide)
    · rw [ki, kj] at ne; exact ne rfl
  · exact hz (fp k hk)

/-- Options none of which breaks a rule of its definition interpret as their
decoded values. -/
theorem interpret_ok (items : List (Nat × RawOption)) (s : Bool)
    (h : ∀ p r, (p, r) ∈ items → ipv4OptionErrors p r s = []) :
    interpretAll items s = .ok (items.map (fun x => (x.1, decodeIpv4Option x.2))) := by
  induction items with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    have h0 := h p0 r0 (List.mem_cons_self ..)
    have ht := ih (fun p r m => h p r (List.mem_cons_of_mem _ m))
    simp only [interpretAll, interpretIpv4Option, h0, ht, List.map_cons]
    rfl

theorem decode_security (r : RawOption) {s c h t : _}
    (hd : decodeIpv4Option r = .security s c h t) :
    ∃ d, r = .tlv 130 11 d ∧ s = BitVec.ofNat 16 (be16 d 0) := by
  cases r with
  | single t' =>
    simp only [decodeIpv4Option] at hd
    split at hd <;> simp_all
  | tlv t' len d =>
    simp only [decodeIpv4Option] at hd
    split_ifs at hd with h1
    all_goals (try cases hd)
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨d, rfl, rfl⟩

theorem decode_other130 (r : RawOption) {d : Bytes} (hd : decodeIpv4Option r = .other 130 d) :
    ∃ len, r = .tlv 130 len d ∧ len ≠ 11 := by
  cases r with
  | single t' =>
    simp only [decodeIpv4Option] at hd
    split at hd <;> simp_all
  | tlv t' len d' =>
    simp only [decodeIpv4Option] at hd
    split_ifs at hd with h1 h2 h3 h4 h5 h6 h7
    all_goals (try cases hd)
    exact ⟨len, rfl, fun e => h1 ⟨rfl, e⟩⟩

/-- Options that the walk passes before sending carry no Security option a
sender may not send. -/
theorem security_ok (items : List (Nat × RawOption))
    (h : ∀ p r, (p, r) ∈ items → ¬ Ipv4Options.SecBadOpt r) :
    ∀ o ∈ (items.map (fun x => (x.1, decodeIpv4Option x.2))).map Prod.snd, (match o with
      | .security s _ _ _ => Ipv4SecurityLevel s
      | .other 130 _ => False
      | _ => True) := by
  intro o mo
  simp only [List.map_map, List.mem_map, Function.comp] at mo
  obtain ⟨⟨p, r⟩, mem, rfl⟩ := mo
  have nb := h p r mem
  split
  · rename_i s c hh t hd
    obtain ⟨d, rfl, rfl⟩ := decode_security r hd
    simp only [Ipv4Options.SecBadOpt, true_and, ne_eq, not_true_eq_false, false_or,
      not_not] at nb
    exact nb
  · rename_i d hd
    obtain ⟨len, rfl, hl⟩ := decode_other130 r hd
    exact nb ⟨rfl, Or.inl hl⟩
  · trivial


/-! ## The header checksum as the emitter writes it -/

/-- With the one's complement of the sum of the header with a zero checksum
written in the checksum field, the header sums to all ones. -/
theorem cv_written (A B : List U8) (hA : A.length % 2 = 0) (c0 c1 : U8)
    (hc : c0.val * 256 + c1.val = Wire.internetChecksum (A ++ [0#u8, 0#u8] ++ B)) :
    Wire.onesSum (A ++ [c0, c1] ++ B) = 65535 := by
  unfold Wire.internetChecksum Wire.onesSum at hc
  unfold Wire.onesSum
  rw [List.append_assoc, Wire.words16_sum_append _ _ hA,
    Wire.words16_sum_append [c0, c1] B (by simp)]
  rw [List.append_assoc, Wire.words16_sum_append _ _ hA,
    Wire.words16_sum_append [0#u8, 0#u8] B (by simp)] at hc
  simp only [Wire.words16, List.sum_cons, List.sum_nil] at hc ⊢
  have z : (0#u8 : U8).val = 0 := by simp
  rw [z] at hc
  generalize (Wire.words16 A).sum = a at hc ⊢
  generalize (Wire.words16 B).sum = b at hc ⊢
  rw [Wire.foldCarries_eq] at hc ⊢
  split_ifs at hc ⊢ <;> omega

theorem u8_wire (x : U8) : UInt8.ofNat x.val = UInt8.ofBitVec x.bv := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofBitVec]
  have := x.hBounds
  simp only [UScalarTy.U8_numBits_eq] at this
  exact Nat.mod_eq_of_lt (by simpa using this)

theorem wire_zero : (UInt8.ofBitVec (0#u8 : U8).bv) = (0 : UInt8) := by decide

theorem toWire_wire (l : List U8) : toWire (wire l) = l := IpCodecWire.toWire_octets l

/-- Writing two octets at offset 10 of a header whose first ten octets are `a`. -/
theorem overwrite_mid (a b v : Bytes) (x y : UInt8) (ha : a.length = 10) (hv : v.length = 2) :
    overwrite (a ++ x :: y :: b) 10 v = a ++ v ++ b := by
  unfold overwrite
  rw [hv, List.take_append, List.drop_append, ha]
  simp [List.take_of_length_le, ha]

/-- The emitter's checksum is the one `withChecksum` writes. -/
theorem with_written (A B : List U8) (hA : A.length = 10) (c0 c1 : U8)
    (hc : c0.val * 256 + c1.val = Wire.internetChecksum (A ++ [0#u8, 0#u8] ++ B)) :
    withChecksum (wire (A ++ [c0, c1] ++ B)) 10 = wire (A ++ [c0, c1] ++ B) := by
  have hA' : (wire A).length = 10 := by simp [hA]
  have split : ∀ (u v : U8), (wire (A ++ [u, v] ++ B)) =
      (wire A) ++ UInt8.ofBitVec u.bv :: UInt8.ofBitVec v.bv :: (wire B) := by
    intro u v; simp
  have hz : overwrite (wire (A ++ [c0, c1] ++ B)) 10 [0, 0] = wire (A ++ [0#u8, 0#u8] ++ B) := by
    rw [split, overwrite_mid _ _ _ _ _ hA' rfl, split, wire_zero]
    simp
  unfold withChecksum
  simp only
  rw [hz, toWire_wire, ← hc]
  have h0 := c0.hBounds
  have h1 := c1.hBounds
  simp only [UScalarTy.U8_numBits_eq] at h0 h1
  have e0 : (c0.val * 256 + c1.val) / 256 % 256 = c0.val := by omega
  have e1 : (c0.val * 256 + c1.val) % 256 = c1.val := by omega
  have nb0 : natBytes 2 (c0.val * 256 + c1.val) =
      [UInt8.ofNat ((c0.val * 256 + c1.val) / 256 % 256), UInt8.ofNat ((c0.val * 256 + c1.val) % 256)] := by
    simp [natBytes, List.range_succ]
  have nb : natBytes 2 (c0.val * 256 + c1.val) = [UInt8.ofBitVec c0.bv, UInt8.ofBitVec c1.bv] := by
    rw [nb0, e0, e1, u8_wire, u8_wire]
  rw [nb, split, overwrite_mid _ _ _ _ _ hA' rfl, split]
  simp


end Ipv4Encode
