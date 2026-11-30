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

/-! ## The encoding of a header the emitter builds -/

/-- The header the emitter builds: the first ten octets, the checksum, the
addresses and the options. -/
def hdrList (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 : U8) (s dd O : List U8) : List U8 :=
  [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, c0, c1] ++ s ++ dd ++ O

theorem byteAt_app (l p : Bytes) (i : Nat) (h : i < l.length) : byteAt (l ++ p) i = byteAt l i := by
  simp [byteAt, List.getElem?_append_left h]

theorem beNat_congr (a b : Bytes) (i j n : Nat)
    (h : ∀ k, k < n → byteAt a (i + k) = byteAt b (j + k)) : beNat a i n = beNat b j n := by
  unfold beNat
  have : ∀ (l : List Nat), (∀ k ∈ l, k < n) → ∀ acc,
      l.foldl (fun acc k => acc * 256 + byteAt a (i + k)) acc =
        l.foldl (fun acc k => acc * 256 + byteAt b (j + k)) acc := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons x l ih =>
      intro hl acc
      simp only [List.foldl_cons]
      rw [h x (hl x (List.mem_cons_self ..))]
      exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) _
  exact this _ (fun k hk => List.mem_range.mp hk) 0

theorem byteAt_lt (b : Bytes) (k : Nat) : byteAt b k < 256 := by
  unfold byteAt
  cases h : b[k]? with
  | none => simp
  | some x => simp only [Option.map_some, Option.getD_some]; exact x.toNat_lt

theorem beNat_succ (b : Bytes) (i n : Nat) : beNat b i (n + 1) = beNat b i n * 256 + byteAt b (i + n) := by
  simp [beNat, List.range_succ, List.foldl_append]

theorem beNat_lt (b : Bytes) (i n : Nat) : beNat b i n < 256 ^ n := by
  induction n with
  | zero => simp [beNat]
  | succ n ih =>
    rw [beNat_succ, pow_succ]
    have := byteAt_lt b (i + n)
    omega

theorem encodes_of (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 : U8) (s dd O : List U8)
    (payload : Bytes) (df mf : Bool) (frag : Nat)
    (hs : s.length = 4) (hd : dd.length = 4) (hO : O.length ≤ 40) (hO4 : O.length % 4 = 0)
    (h0 : z0.val = 64 + (20 + O.length) / 4)
    (h2 : z2.val * 256 + z3.val = 20 + O.length + payload.length)
    (h6 : z6.val * 256 + z7.val = (if df then 16384 else 0) + (if mf then 8192 else 0) + frag)
    (hfrag : frag ≤ 8191)
    (hmf : mf = true → payload.length % 8 = 0)
    (hc : c0.val * 256 + c1.val =
      Wire.internetChecksum (hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 0#u8 0#u8 s dd O))
    (fe : (frameIpv4Options 20 (wire O)).error = none)
    (fp : ∀ k, k < (frameIpv4Options 20 (wire O)).padding.length →
      byteAt (frameIpv4Options 20 (wire O)).padding k = 0)
    (hw : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true) :
    ∃ d, Ipv4Encodes d ((wire (hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O)) ++ payload) ∧
      d.header.tos.toNat = z1.val ∧ d.header.identification.toNat = z4.val * 256 + z5.val ∧
      d.header.reservedFlag = false ∧ d.header.df = df ∧ d.header.mf = mf ∧
      d.header.fragmentOffset.toNat = frag ∧
      d.header.ttl.toNat = z8.val ∧ d.header.protocol.toNat = z9.val ∧
      d.header.src.toNat = beNat (wire s) 0 4 ∧ d.header.dst.toNat = beNat (wire dd) 0 4 ∧
      d.payload = payload ∧
      d.header.ihl.toNat * 4 = 20 + O.length ∧
      d.header.totalLength.toNat = 20 + O.length + payload.length ∧
      (interpretAll (frameIpv4Options 20 (wire O)).items true).map (List.map Prod.snd) =
        .ok d.header.options := by
  set H := hdrList z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 c0 c1 s dd O with hH
  set b := (wire H) ++ payload with hb
  have hlen : H.length = 20 + O.length := by simp [hH, hdrList, hs, hd]; omega
  have blen : b.length = 20 + O.length + payload.length := by simp [hb, hlen]
  -- The first twelve octets.
  have pre : ∀ i, i < 12 → byteAt b i =
      ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, c0, c1][i]!).val := by
    intro i hi
    rw [hb, byteAt_app _ _ _ (by simp [hlen]; omega), Ipv4HeaderRfc.byteAt_w _ _ (by omega)]
    simp only [hH, hdrList, List.append_assoc]
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp; omega),
      List.getElem_append_left (by simp; omega)]
  have b0 : byteAt b 0 = z0.val := pre 0 (by omega)
  have b1 : byteAt b 1 = z1.val := pre 1 (by omega)
  have b2 : byteAt b 2 = z2.val := pre 2 (by omega)
  have b3 : byteAt b 3 = z3.val := pre 3 (by omega)
  have b4 : byteAt b 4 = z4.val := pre 4 (by omega)
  have b5 : byteAt b 5 = z5.val := pre 5 (by omega)
  have b6 : byteAt b 6 = z6.val := pre 6 (by omega)
  have b7 : byteAt b 7 = z7.val := pre 7 (by omega)
  have b8 : byteAt b 8 = z8.val := pre 8 (by omega)
  have b9 : byteAt b 9 = z9.val := pre 9 (by omega)
  have two : ∀ (c : Bytes) (i : Nat), beNat c i 2 = byteAt c i * 256 + byteAt c (i + 1) := by
    intro c i; simp [beNat, List.range_succ]
  have z6l := z6.hBounds
  have z7l := z7.hBounds
  simp only [UScalarTy.U8_numBits_eq] at z6l z7l
  have ver : v4Version b = 4 := by unfold v4Version; rw [b0, h0]; omega
  have ihl : v4Ihl b = (20 + O.length) / 4 := by unfold v4Ihl; rw [b0, h0]; omega
  have hl : v4HeaderLen b = 20 + O.length := by unfold v4HeaderLen; rw [ihl]; omega
  have tl : v4TotalLength b = 20 + O.length + payload.length := by
    unfold v4TotalLength be16; rw [two, b2, b3, h2]
  have rsv : v4ReservedFlag b = false := by
    unfold v4ReservedFlag; rw [b6]; simp only [decide_eq_false_iff_not]
    cases df <;> cases mf <;> simp at h6 <;> omega
  have dfv : v4DF b = df := by
    unfold v4DF; rw [b6]; cases df <;> cases mf <;> simp at h6 ⊢ <;> omega
  have mfv : v4MF b = mf := by
    unfold v4MF; rw [b6]; cases df <;> cases mf <;> simp at h6 ⊢ <;> omega
  have fov : v4FragmentOffset b = frag := by
    unfold v4FragmentOffset be16; rw [two, b6, b7, h6]; cases df <;> cases mf <;> simp <;> omega
  have area : slice b 20 (v4HeaderLen b - 20) = wire O := by
    rw [hl, hb]
    unfold slice
    have : (wire H) = (wire ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, c0, c1] ++ s ++ dd)) ++ (wire O) := by
      simp [hH, hdrList]
    rw [this, List.append_assoc, List.drop_append_of_le_length (by simp [hs, hd]),
      List.drop_eq_nil_of_le (by simp [hs, hd]), List.nil_append,
      show 20 + O.length - 20 = O.length by omega, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have head : b.take (v4HeaderLen b) = wire H := by
    rw [hl, hb, List.take_append_of_le_length (by simp [hlen]), List.take_of_length_le (by simp [hlen])]
  -- The checksum.
  have hA : ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] : List U8).length = 10 := rfl
  have hsplit : H = [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] ++ [c0, c1] ++ (s ++ dd ++ O) := by
    simp [hH, hdrList]
  have hc' : c0.val * 256 + c1.val = Wire.internetChecksum
      ([z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] ++ [0#u8, 0#u8] ++ (s ++ dd ++ O)) := by
    rw [hc]; simp [hdrList]
  have cv : ChecksumVerifies (b.take (v4HeaderLen b)) := by
    rw [head, ChecksumVerifies, toWire_wire, hsplit]
    exact cv_written _ _ (by simp) c0 c1 hc'
  have wc : b.take (v4HeaderLen b) = withChecksum (b.take (v4HeaderLen b)) 10 := by
    rw [head, hsplit, with_written _ _ hA c0 c1 hc']
  -- No option error.
  have noopt := send_no_option_error (wire O) fe fp hw
  have trusted : V4HeaderTrusted b := by
    refine ⟨by omega, ver, by omega, by omega, cv⟩
  have valid : Ipv4Valid b true := by
    intro e he
    by_cases k : Witness.optionKind e = true
    · rw [Witness.hasError_option k, area] at he
      exact noopt e he.2
    · cases e with
      | truncated =>
        rcases he with h | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      | badVersion => exact he.2 ver
      | badIhl => have := he.2; omega
      | badChecksum => exact he.2.2.2 cv
      | badTotalLength => have := he.2; omega
      | reservedFlag => have := he.2; rw [rsv] at this; cases this
      | fragmentMisaligned =>
        obtain ⟨-, -, hm, hmis⟩ := he
        rw [mfv] at hm
        have := hmf hm
        omega
      | _ => simp [Witness.optionKind] at k
  -- The meaning.
  obtain ⟨-, -, items_ok, -⟩ : True ∧ True ∧
      (∀ p r, (p, r) ∈ (frameIpv4Options 20 (wire O)).items → ipv4OptionErrors p r true = []) ∧
      True := ⟨trivial, trivial, fun p r m => (walk_all _ 0 (by omega) hw p r m).2.2.1, trivial⟩
  have interp := interpret_ok _ true items_ok
  have mean : ipv4Meaning b true = some
      { header :=
          { ihl := BitVec.ofNat 4 (v4Ihl b)
            tos := BitVec.ofNat 8 (v4Tos b)
            totalLength := BitVec.ofNat 16 (v4TotalLength b)
            identification := BitVec.ofNat 16 (v4Identification b)
            reservedFlag := v4ReservedFlag b
            df := v4DF b
            mf := v4MF b
            fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset b)
            ttl := BitVec.ofNat 8 (v4Ttl b)
            protocol := BitVec.ofNat 8 (v4Protocol b)
            checksum := BitVec.ofNat 16 (v4Checksum b)
            src := BitVec.ofNat 32 (v4Src b)
            dst := BitVec.ofNat 32 (v4Dst b)
            options := ((frameIpv4Options 20 (wire O)).items.map
              (fun x => (x.1, decodeIpv4Option x.2))).map Prod.snd }
        payload := slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) } := by
    unfold ipv4Meaning
    simp only
    have cond : b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧
        v4TotalLength b ≤ b.length ∧ (frameIpv4Options 20 (wire O)).error = none :=
      ⟨by omega, by omega, by omega, by omega, fe⟩
    rw [area]
    simp only [cond, true_and, ↓reduceIte, interp]
  refine ⟨_, ⟨valid, by omega, wc, ?_, mean⟩, ?_, ?_, rsv, dfv, mfv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact security_ok _ (fun p r m => (walk_all _ 0 (by omega) hw p r m).2.2.2)
  · show (BitVec.ofNat 8 (v4Tos b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Tos; rw [b1]; have := z1.hBounds; simp at this; omega
  · show (BitVec.ofNat 16 (v4Identification b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Identification be16; rw [two, b4, b5]
    have := z4.hBounds; have := z5.hBounds; simp at *; omega
  · show (BitVec.ofNat 13 (v4FragmentOffset b)).toNat = _
    rw [BitVec.toNat_ofNat, fov]; omega
  · show (BitVec.ofNat 8 (v4Ttl b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Ttl; rw [b8]; have := z8.hBounds; simp at this; omega
  · show (BitVec.ofNat 8 (v4Protocol b)).toNat = _
    rw [BitVec.toNat_ofNat]; unfold v4Protocol; rw [b9]; have := z9.hBounds; simp at this; omega
  · show (BitVec.ofNat 32 (v4Src b)).toNat = _
    rw [BitVec.toNat_ofNat]
    have e : v4Src b = beNat (wire s) 0 4 := by
      unfold v4Src be32
      apply beNat_congr
      intro k hk
      rw [hb, byteAt_app _ _ _ (by simp [hlen]; omega), Ipv4HeaderRfc.byteAt_w _ _ (by omega),
        Ipv4HeaderRfc.byteAt_w _ _ (by omega)]
      simp only [hH, hdrList, List.append_assoc]
      rw [getElem!_pos _ _ (by simp [hs, hd]; omega), getElem!_pos _ _ (by omega)]
      rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
      simp
    rw [e, Nat.mod_eq_of_lt (by have := beNat_lt (wire s) 0 4; simpa using this)]
  · show (BitVec.ofNat 32 (v4Dst b)).toNat = _
    rw [BitVec.toNat_ofNat]
    have e : v4Dst b = beNat (wire dd) 0 4 := by
      unfold v4Dst be32
      apply beNat_congr
      intro k hk
      rw [hb, byteAt_app _ _ _ (by simp [hlen]; omega), Ipv4HeaderRfc.byteAt_w _ _ (by omega),
        Ipv4HeaderRfc.byteAt_w _ _ (by omega)]
      simp only [hH, hdrList, List.append_assoc]
      rw [getElem!_pos _ _ (by simp [hs, hd]; omega), getElem!_pos _ _ (by omega)]
      rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega),
        List.getElem_append_right (by simp [hs]; omega),
        List.getElem_append_left (by simp [hs]; omega)]
      simp [hs, show 16 + k - 12 - 4 = k from by omega]
    rw [e, Nat.mod_eq_of_lt (by have := beNat_lt (wire dd) 0 4; simpa using this)]
  · show slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) = payload
    rw [hl, tl, hb]
    unfold slice
    rw [List.drop_append_of_le_length (by simp [hlen]), List.drop_eq_nil_of_le (by simp [hlen]),
      List.nil_append, show 20 + O.length + payload.length - (20 + O.length) = payload.length by omega,
      List.take_of_length_le (by simp)]
  · show (BitVec.ofNat 4 (v4Ihl b)).toNat * 4 = _
    rw [BitVec.toNat_ofNat, ihl]; omega
  · show (BitVec.ofNat 16 (v4TotalLength b)).toNat = _
    have z2l := z2.hBounds
    have z3l := z3.hBounds
    simp only [UScalarTy.U8_numBits_eq] at z2l z3l
    rw [BitVec.toNat_ofNat, tl]; omega
  · rw [interp]; rfl


/-! ## What `PutIpv4::new` builds -/

theorem be2 (x : U16) : ∃ a b : U8, (core.num.U16.to_be_bytes x).val = [a, b] ∧
    a.val * 256 + b.val = x.val := by
  have hl : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  match hv : (core.num.U16.to_be_bytes x).val, hl with
  | [a, b], _ =>
    refine ⟨a, b, rfl, ?_⟩
    have e : core.num.U16.to_be_bytes x = Std.Array.make 2#usize [a, b] := by
      apply Std.Array.ext
      rw [hv]
      simp [Std.Array.make]
    have := Pz.be16_val a b
    rw [← e, Pz.be16_from_to] at this
    exact this.symm

theorem setSlice_left {α : Type} (A R M : List α) (i : Nat) (h : i + M.length ≤ A.length) :
    (A ++ R).setSlice! i M = A.setSlice! i M ++ R := by
  simp only [List.setSlice!, List.length_append]
  rw [show min M.length (A.length + R.length - i) = M.length by omega,
    show min M.length (A.length - i) = M.length by omega,
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp

theorem setSlice_right {α : Type} (A R M : List α) (h : M.length ≤ R.length) :
    (A ++ R).setSlice! A.length M = A ++ (M ++ R.drop M.length) := by
  simp only [List.setSlice!, List.length_append]
  rw [show min M.length (A.length + R.length - A.length) = M.length by omega,
    List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _),
    List.take_of_length_le (le_refl _), List.drop_append]
  simp

theorem set_app {α : Type} (A R : List α) (i : Nat) (x : α) (h : i < A.length) :
    (A ++ R).set i x = A.set i x ++ R := by
  induction A generalizing i with
  | nil => simp at h
  | cons a A ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih i (by simpa using h)]

theorem or64 : ∀ x, x < 64 → 64 ||| x = 64 + x := by decide

/-- What the emitter holds once it has built a header. -/
def Built (h : ip.Ipv4) (backing : Slice U8) (put : ip.PutIpv4) : Prop :=
  ∃ (z0 z2 z3 z4 z5 z6 z7 c0 c1 : U8) (O : List U8),
    O = (Wire.Span.mk h.options.start.val h.options.end.val).of backing.val ∧
    put.at.val = 0 ∧ put.length.val = 20 + O.length ∧
    put.bytes.val.take put.length.val =
      hdrList z0 h.traffic_class z2 z3 z4 z5 z6 z7 h.ttl h.protocol c0 c1 h.source.val
        h.destination.val O ∧
    O.length ≤ 40 ∧ O.length % 4 = 0 ∧
    z0.val = 64 + (20 + O.length) / 4 ∧
    z2.val * 256 + z3.val = 20 + O.length + h.payload_length.val ∧
    z4.val * 256 + z5.val = h.identification.val ∧
    z6.val * 256 + z7.val = (if h.dont_fragment then 16384 else 0) +
      (if h.more_fragments then 8192 else 0) + h.fragment_offset.val ∧
    h.fragment_offset.val ≤ 8191 ∧
    (h.more_fragments = true → h.payload_length.val % 8 = 0) ∧
    c0.val * 256 + c1.val = Wire.internetChecksum (hdrList z0 h.traffic_class z2 z3 z4 z5 z6 z7
      h.ttl h.protocol 0#u8 0#u8 h.source.val h.destination.val O) ∧
    (frameIpv4Options 20 (wire O)).error = none ∧
    (∀ k, k < (frameIpv4Options 20 (wire O)).padding.length →
      byteAt (frameIpv4Options 20 (wire O)).padding k = 0) ∧
    Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true

/-- What the emitter needs to build a header: an options span within its
backing, at most forty octets and a whole number of words, that the spec frames
with zero padding and whose options pass the walk before sending; a fragment
offset of thirteen bits; data of a multiple of eight octets when More
Fragments is set; and a Total Length of sixteen bits. -/
def Accepts (h : ip.Ipv4) (backing : Slice U8) : Prop :=
  h.options.start.val ≤ h.options.end.val ∧ h.options.end.val ≤ backing.val.length ∧
  ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length ≤ 40 ∧
  ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length % 4 = 0 ∧
  h.fragment_offset.val ≤ 8191 ∧
  (h.more_fragments = true → h.payload_length.val % 8 = 0) ∧
  20 + ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length +
    h.payload_length.val ≤ 65535 ∧
  (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of
    backing.val))).error = none ∧
  (∀ k, k < (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val
      h.options.end.val).of backing.val))).padding.length →
    byteAt (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val
      h.options.end.val).of backing.val))).padding k = 0) ∧
  Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire ((Wire.Span.mk h.options.start.val
    h.options.end.val).of backing.val))).items = true

theorem new_spec (h : ip.Ipv4) (backing : Slice U8) :
    ip.PutIpv4.new h backing ⦃ r => (∀ put, r = .Ok put → Built h backing put) ∧
      (Accepts h backing → ∃ put, r = .Ok put) ⦄ := by
  unfold ip.PutIpv4.new
  obtain ⟨o, ho, hsome, hval⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc h.options backing)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    intro acc
    have := hsome.mpr ⟨acc.1, acc.2.1⟩
    simp at this
  | some val =>
    have hv := hval val rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    · rename_i h40
      simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have := acc.2.2.1
      rw [← hv] at this
      simp [Slice.len] at h40
      scalar_tac
    rename_i h40
    step*
    · simp only [reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have := ‹h.fragment_offset > 8191#u16›
      have := acc.2.2.2.2.1
      scalar_tac
    · simp only [reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have hmf := ‹(h.more_fragments && decide ¬b1 = true) = true›
      have := acc.2.2.2.2.2.1
      cases hm : h.more_fragments <;> simp_all
    pick_goal 2
    · simp only [reduceCtorEq, false_implies, implies_true, exists_false, true_and]
      intro acc
      have := acc.2.2.2.1
      rw [← hv] at this
      have hb := ‹¬b = true›
      rw [b_post] at hb
      exact hb (by simpa [Slice.len] using this)
    have h4 : val.val.length % 4 = 0 := by
      have hb := ‹b = true›
      rw [b_post] at hb
      simpa [Slice.len] using hb
    have hfrag : h.fragment_offset.val ≤ 8191 := by
      have := ‹¬h.fragment_offset > 8191#u16›
      scalar_tac
    have hmf : h.more_fragments = true → h.payload_length.val % 8 = 0 := by
      intro m
      have := ‹¬(h.more_fragments && decide ¬b1 = true) = true›
      rw [m] at this
      cases hb1 : b1
      · rw [hb1] at this; simp at this
      · have := b1_post; rw [hb1] at this; simpa using this
    apply WP.spec_bind (opts_spec val)
    intro r1 hr1
    obtain ⟨hr1, hiff1⟩ := hr1
    rcases hr1 with rfl | rfl
    swap
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      intro acc
      obtain ⟨-, -, -, -, -, -, -, fe, fp, -⟩ := acc
      rw [← hv] at fe fp
      exact absurd (hiff1.mpr ⟨fe, fp⟩) (by simp)
    have clean := hiff1.mp rfl
    simp only [bind_ok]
    step*
    rcases o1 with _ | val1
    · simp at o1_post; scalar_tac
    obtain ⟨-, hv1, -⟩ := o1_post
    simp only [bind_ok]
    simp only [lift, bind_ok]
    have c2 := Usize.checked_add_bv_spec val1 (core.convert.num.FromUsizeU16.from h.payload_length)
    cases hc2 : val1.checked_add (core.convert.num.FromUsizeU16.from h.payload_length) with
    | none =>
      rw [hc2] at c2
      simp only [core.convert.num.FromUsizeU16.from_val_eq] at c2
      scalar_tac
    | some val2 =>
      rw [hc2] at c2
      obtain ⟨-, hv2, -⟩ := c2
      simp only [bind_ok]
      split
      · simp
        intro acc
        have := acc.2.2.2.2.2.2.1
        rw [← hv] at this
        have hm := ‹val2 > core.convert.num.FromUsizeU16.from core.num.U16.MAX›
        have hU : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
          rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
        rw [gt_iff_lt, UScalar.lt_equiv, hU] at hm
        rw [hv2, core.convert.num.FromUsizeU16.from_val_eq, hv1] at hm
        simp [Slice.len] at hm
        omega
      rename_i hmax
      step*
      · simp only [Slice.length] at s12_post1
        simp [Array.to_slice]
        omega
      -- The numbers the first twenty octets carry.
      obtain ⟨t0, t1, ht, htv⟩ := be2 (UScalar.cast .U16 val2)
      obtain ⟨i0, i1, hi, hiv⟩ := be2 h.identification
      obtain ⟨f0, f1, hf, hfv⟩ := be2 (i9 ||| i11 ||| h.fragment_offset)
      have hn : val.length ≤ 40 := by scalar_tac
      have hvl : val.val.length = val.length := rfl
      have hL : val1.val = 20 + val.length := by rw [hv1]; simp [Slice.len]
      have hUmax : 60 ≤ Usize.max := by scalar_tac
      -- The header array before the options.
      set z0 : U8 := 64#u8 ||| UScalar.cast .U8 i5 with hz0
      have r60 : List.replicate (60#usize : Usize).val (0#u8 : U8) =
          [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
            0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 (0#u8 : U8) := by
        rw [show (60#usize : Usize).val = 20 + 40 by simp, List.replicate_add]
        rfl
      have mid : ∀ (P N M S : List U8), M.length = N.length →
          (P ++ N ++ S).setSlice! P.length M = P ++ M ++ S := by
        intro P N M S hM
        rw [List.append_assoc, setSlice_right P (N ++ S) M (by simp; omega)]
        simp [hM]
      have B9 : b9.val = [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8,
          0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 (0#u8 : U8) := by
        have s2v : s2.val = [t0, t1] := by rw [s2_post]; simp [Array.to_slice, ht]
        have s5v : s5.val = [i0, i1] := by rw [s5_post]; simp [Array.to_slice, hi]
        have s8v : s8.val = [f0, f1] := by rw [s8_post]; simp [Array.to_slice, hf]
        have i0' : (0#usize : Usize).val = 0 := by simp
        have i1' : (1#usize : Usize).val = 1 := by simp
        have i8' : (8#usize : Usize).val = 8 := by simp
        have i9' : (9#usize : Usize).val = 9 := by simp
        rw [b9_post, Array.set_val_eq, b8_post, Array.set_val_eq, s6_post2, s8v, s3_post2, s5v,
          s_post2, s2v, b4_post, Array.set_val_eq, b3_post, Array.set_val_eq, Array.repeat_val, r60,
          i0', i1', i8', i9']
        generalize (0#u8 : U8) = zz
        rw [set_app _ _ _ _ (by simp), set_app _ _ _ _ (by simp), setSlice_left _ _ _ _ (by simp),
          setSlice_left _ _ _ _ (by simp), setSlice_left _ _ _ _ (by simp), set_app _ _ _ _ (by simp),
          set_app _ _ _ _ (by simp)]
        simp [List.setSlice!]
      have hsrc : h.source.val.length = 4 := h.source.property
      have hdst : h.destination.val.length = 4 := h.destination.property
      set P : List U8 := [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
        h.source.val ++ h.destination.val with hP
      have Plen : P.length = 20 := by simp [hP, hsrc, hdst]
      have B11 : (index_mut_back4 s14).val = P ++ List.replicate 40 (0#u8 : U8) := by
        rw [s12_post2, s14_post, s9_post2, s11_post, B9]
        simp only [Array.to_slice, Slice.from_val]
        have e1 := mid [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8]
          [0#u8, 0#u8, 0#u8, 0#u8] h.source.val ([0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8)
          (by simp [hsrc])
        simp only [List.length_cons, List.length_nil] at e1
        rw [show ([z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8, 0#u8,
            0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8) =
            [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
              [0#u8, 0#u8, 0#u8, 0#u8] ++ ([0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8) by rfl,
          e1]
        have e2 := mid ([z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
          h.source.val) [0#u8, 0#u8, 0#u8, 0#u8] h.destination.val (List.replicate 40 0#u8)
          (by simp [hdst])
        simp only [List.length_append, List.length_cons, List.length_nil, hsrc] at e2
        rw [show [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
            h.source.val ++ ([0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8) =
            [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol, 0#u8, 0#u8] ++
              h.source.val ++ [0#u8, 0#u8, 0#u8, 0#u8] ++ List.replicate 40 0#u8 by simp, e2]
      simp only [Array.to_slice_mut, uncurry_apply_pair, core.slice.Slice.get_mut,
        core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
      split
      swap
      · simp
        rename_i hr
        exact fun _ => hr ⟨by scalar_tac, by simp [Array.to_slice, Slice.length]; omega⟩
      rename_i hrange
      simp only [bind_ok, uncurry_apply_pair]
      apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ val (by
        simp only [Slice.length, Slice.from_val, List.slice, Array.to_slice]
        simp; scalar_tac))
      intro target1 ht1
      subst target1
      have hlen20 : val.length = val1.val - (20#usize : Usize).val := by simp; omega
      simp only [hlen20, ↓reduceDIte]
      have hts : ((index_mut_back4 s14).to_slice).val = (index_mut_back4 s14).val := by
        simp [Array.to_slice]
      have i20 : (20#usize : Usize).val = 20 := by simp
      have sR : (P ++ List.replicate 40 (0#u8 : U8)).setSlice! 20 val.val =
          P ++ (val.val ++ (List.replicate 40 (0#u8 : U8)).drop val.length) := by
        rw [← Plen]; exact setSlice_right P _ val.val (by simp; omega)
      simp only [hts, B11, i20, sR]
      clear_value P
      have Dlen : ((List.replicate 40 (0#u8 : U8)).drop val.length).length = 40 - val.length := by simp
      set b12 := (index_mut_back4 s14).from_slice
        (Slice.from (P ++ (val.val ++ List.drop val.length (List.replicate 40 0#u8)))
          (by rw [List.length_append, Plen, List.length_append, List.length_drop, List.length_replicate]
              omega))
        with hb12def
      have B12 : b12.val = P ++ (val.val ++ List.drop val.length (List.replicate 40 0#u8)) := by
        rw [hb12def, Array.from_slice_val _ _ (by
          simp only [Slice.from_val, List.length_append, Plen, List.length_drop, List.length_replicate]
          simp; omega), Slice.from_val]
      have tk : b12.val.take val1.val = P ++ val.val := by
        rw [B12, hL, ← List.append_assoc, List.take_left' (by simp [Plen])]
      have hbL : (Ipv4Options.hb b12 val1.val).drop 20 = wire val.val := by
        unfold Ipv4Options.hb
        rw [← List.map_take, tk, List.map_append, List.drop_left' (by simp [Plen])]
      have hL60 : val1.val ≤ 60 := by omega
      apply WP.spec_bind (Ipv4Options.loop_spec b12 val1 .Send hL60 (val1.val - 20) 20#usize 0#u8
        (by simp) (by simp; omega) (by
          simp only [show (20#usize : Usize).val = 20 by simp]
          rw [hbL]; exact clean.1))
      intro r4 hr4
      obtain ⟨hr4, hiff4⟩ := hr4
      rcases hr4 with rfl | rfl
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        intro acc
        have aw := acc.2.2.2.2.2.2.2.2.2
        rw [← hv] at aw
        simp only [show (20#usize : Usize).val = 20 by simp, show (0#u8 : U8).val = 0 by simp, hbL,
          Ipv4Options.snd, Ipv4Options.dlv] at hiff4
        exact absurd (hiff4.mpr aw) (by simp)
      have walk := hiff4.mp rfl
      simp only [show (20#usize : Usize).val = 20 by simp, show (0#u8 : U8).val = 0 by simp, hbL,
        Ipv4Options.snd, Ipv4Options.dlv] at walk
      simp only [bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
      split
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rename_i hr
        exact fun _ => hr (by simp [Array.to_slice, Slice.length]; omega)
      rename_i hto
      simp only [bind_ok]
      apply WP.spec_bind (CodecMeaning.internet_spec _)
      intro sum hsum
      have v3 : ∀ pr, (Slice.from (List.slice 0 val1.val b12.to_slice.val) pr : Slice U8).val =
          P ++ val.val := by
        intro pr
        rw [Slice.from_val]
        simp only [Array.to_slice, Slice.from_val, List.slice, Nat.sub_zero, List.drop_zero]
        exact tk
      rw [v3 _] at hsum
      obtain ⟨c0, c1, hc, hcv⟩ := be2 sum
      step*
      · simp only [Slice.length] at s18_post1
        simp [Array.to_slice]
        omega
      refine ⟨fun put hp => ?_, fun _ => ⟨_, rfl⟩⟩
      simp only [core.result.Result.Ok.injEq] at hp
      subst hp
      have s20v : s20.val = [c0, c1] := by rw [s20_post]; simp [Array.to_slice, hc]
      have mid' : ∀ (A N M S : List U8) (i : Nat), i = A.length → M.length = N.length →
          (A ++ N ++ S).setSlice! i M = A ++ M ++ S := by
        intro A N M S i hi hM
        subst hi
        exact mid A N M S hM
      have Psplit : P = [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol] ++
          [0#u8, 0#u8] ++ (h.source.val ++ h.destination.val) := by
        simp [hP]
      have fin : (index_mut_back5 s20).val.take val1.val =
          hdrList z0 h.traffic_class t0 t1 i0 i1 f0 f1 h.ttl h.protocol c0 c1 h.source.val
            h.destination.val val.val := by
        rw [s18_post2, s20v, B12, setSlice_left _ _ _ _ (by simp [Plen]), Psplit,
          mid' [z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol] [0#u8, 0#u8] [c0, c1]
            (h.source.val ++ h.destination.val) 10 rfl rfl, hL]
        rw [show ([z0, h.traffic_class, t0, t1, i0, i1, f0, f1, h.ttl, h.protocol] ++ [c0, c1] ++
              (h.source.val ++ h.destination.val)) ++
              (val.val ++ List.drop val.length (List.replicate 40 0#u8)) =
            hdrList z0 h.traffic_class t0 t1 i0 i1 f0 f1 h.ttl h.protocol c0 c1 h.source.val
              h.destination.val val.val ++ List.drop val.length (List.replicate 40 0#u8) by
              simp [hdrList],
          List.take_left' (by
            simp only [hdrList, List.length_append, List.length_cons, List.length_nil, hsrc, hdst, hvl])]
      have hz0v : z0.val = 64 + (20 + val.val.length) / 4 := by
        have c8 : (UScalar.cast .U8 i5).val = i5.val := by
          rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
        rw [hz0, UScalar.val_or, c8, i5_post, hL, show (64#u8 : U8).val = 64 by simp,
          or64 _ (by omega)]
      have htot : t0.val * 256 + t1.val = 20 + val.val.length + h.payload_length.val := by
        have hm := ‹¬val2 > core.convert.num.FromUsizeU16.from core.num.U16.MAX›
        have hU : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
          rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
        have hle : val2.val ≤ 65535 := by
          rw [gt_iff_lt, UScalar.lt_equiv, hU] at hm; omega
        rw [htv, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by
            simp only [UScalarTy.U16_numBits_eq, Nat.reducePow]; omega),
          hv2, core.convert.num.FromUsizeU16.from_val_eq, hL]
      have hflags : f0.val * 256 + f1.val = (if h.dont_fragment then 16384 else 0) +
          (if h.more_fragments then 8192 else 0) + h.fragment_offset.val := by
        rw [hfv, UScalar.val_or, UScalar.val_or, i9_post, i11_post]
        cases h.dont_fragment <;> cases h.more_fragments <;>
          simp [core.convert.num.FromU16Bool.from, U16.size, U16.numBits] <;>
          first
          | rw [show 16384 = 1 <<< 14 by rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num; omega)]
          | rw [show 8192 = 1 <<< 13 by rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num; omega)]
          | rw [show 24576 = 3 <<< 13 by rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num; omega)]
      have hck : c0.val * 256 + c1.val = Wire.internetChecksum (hdrList z0 h.traffic_class t0 t1 i0 i1
          f0 f1 h.ttl h.protocol 0#u8 0#u8 h.source.val h.destination.val val.val) := by
        rw [hcv, hsum, hP]
        simp [hdrList]
      exact ⟨z0, t0, t1, i0, i1, f0, f1, c0, c1, val.val, hv, by simp, hL, fin, hn, h4, hz0v, htot, hiv,
        hflags, hfrag, hmf, hck, clean.1, clean.2, walk⟩

/-! ## The top theorem -/

/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.8 and RFC 2113 2.1, sending a header:
`PutIpv4::new` gives an emitter at its start whose header ends with the
option octets its span gives; that header, followed by data of the length it
was given, is the encoding (`Ipv4Encodes`: no error when sending, Total Length,
the header checksum as `withChecksum` writes it, only the sixteen Security
levels, and the meaning) of a datagram with the given type of service,
identification, flags, fragment offset, time to live, protocol, addresses
and data, and the reserved flag clear. -/
theorem ipv4_header_encode (h : ip.Ipv4) (backing : Slice U8) :
    ip.PutIpv4.new h backing ⦃ r => ∀ put, r = .Ok put →
      put.at.val = 0 ∧
      (wire (put.bytes.val.take put.length.val)).drop 20 =
        (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val)) ∧
      ∀ payload : Bytes, payload.length = h.payload_length.val →
        ∃ d, Ipv4Encodes d ((wire (put.bytes.val.take put.length.val)) ++ payload) ∧
          d.header.tos.toNat = h.traffic_class.val ∧
          d.header.identification.toNat = h.identification.val ∧
          d.header.reservedFlag = false ∧ d.header.df = h.dont_fragment ∧
          d.header.mf = h.more_fragments ∧
          d.header.fragmentOffset.toNat = h.fragment_offset.val ∧
          d.header.ttl.toNat = h.ttl.val ∧ d.header.protocol.toNat = h.protocol.val ∧
          d.header.src.toNat = beNat (wire h.source.val) 0 4 ∧
          d.header.dst.toNat = beNat (wire h.destination.val) 0 4 ∧
          d.payload = payload ⦄ := by
  apply WP.spec_mono (new_spec h backing)
  intro r hr put hp
  replace hr := hr.1
  obtain ⟨z0, z2, z3, z4, z5, z6, z7, c0, c1, O, hO, hat, hlen, hbytes, hOl, hO4, h0, h2, h4, h6,
    hfrag, hmf, hc, fe, fp, hw⟩ := hr put hp
  have hs : h.source.val.length = 4 := by simp
  have hd : h.destination.val.length = 4 := by simp
  refine ⟨hat, ?_, ?_⟩
  · rw [hbytes, ← hO]
    simp only [hdrList, List.map_append]
    rw [List.drop_left' (by simp [hs, hd])]
  · intro payload hpl
    rw [hbytes]
    obtain ⟨d, he, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, -, -, -⟩ :=
      encodes_of z0 h.traffic_class z2 z3 z4 z5 z6 z7 h.ttl h.protocol c0 c1 h.source.val
        h.destination.val O payload h.dont_fragment h.more_fragments h.fragment_offset.val hs hd hOl
        hO4 h0 (by rw [hpl]; exact h2) h6 hfrag (fun m => by rw [hpl]; exact hmf m) hc fe fp hw
    exact ⟨d, he, e1, by rw [e2, h4], e3, e4, e5, e6, e7, e8, e9, e10, e11⟩

end Ipv4Encode
