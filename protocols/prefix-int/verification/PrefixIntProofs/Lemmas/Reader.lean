module

public import FictionetProtoPrefixInt.Groups.prefix_int_Error
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_byte
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_full
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_run_loop
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecMachineSMU8_step
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecMachineSourceResultFedU64Error_next
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_added
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_fail
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_first
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_give
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_group
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_with_limits
public import Library
public import Driver
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize
public import PrefixIntProofs.Lemmas.Mask
public import PrefixIntProofs.Lemmas.IntegerState

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open CodecInputProofs
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The reader's states -/

abbrev BI := prefix_int.Integer.Insts.Fictionet_codecParseBytewise

/-- The limits a reader built with `with_limits _ mv mo` applies. -/
def lim (mv : U64) (mo : Usize) : Limits := ⟨mv.val, mo.val⟩

/-- A decided reader's output means what the decoder rule requires for any
input that begins with `done`. -/
def Decided (N : PrefixSize) (L : Limits)
    (out : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (done : List UInt8) : Prop :=
  (∃ v : U64, out = some (.Ok (.Last v)) ∧ Represents N done v.val ∧ Within L done v.val) ∨
  (out = some (.Err .Overflow) ∧ Doomed N L done)

/-- After the prefix octet and some continuation octets, all with the flag
set: the reader holds the partial value and the octet count, both within
the limits. -/
def RestInv (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  ∃ b cs, done = b :: cs ∧ prefixBits N b = N.maxPrefix ∧ (∀ x ∈ cs, contFlag x = true) ∧
    s.octets.val = cs.length + 1 ∧ s.octets.val < mo.val ∧
    s.value.val = N.maxPrefix + contValue cs ∧ s.value.val ≤ mv.val ∧
    s.shift.val = min (7 * cs.length) 70

def Phased (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  match s.phase with
  | .Prefix => done = [] ∧ s.out = none ∧ 1 ≤ mo.val
  | .Rest => s.out = none ∧ RestInv N mv mo s done
  | .Done => Decided N (lim mv mo) s.out done

/-- The reader `s`, having taken the octets `done`, for prefix size `N`
(its `prefix` field is `p`) and limits `mv` and `mo`. -/
def Inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  s.prefix = p ∧ s.max_value = mv ∧ s.max_octets = mo ∧ Phased N mv mo s done

def fullF (s : prefix_int.Integer) : Bool :=
  match s.phase with
  | .Prefix => false
  | .Rest => false
  | .Done => true

theorem full_eq (s : prefix_int.Integer) : BI.full s = ok (fullF s) := by
  simp only [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full, fullF]
  cases s.phase <;> rfl

/-! ## One octet -/

theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem pow7 (k : Nat) : 2 ^ (7 * k) = 128 ^ k := by
  rw [Nat.pow_mul]

theorem added_spec (s : prefix_int.Integer) (d : U64) (k : Nat) (hd : d.val < 128)
    (hsh : s.shift.val = min (7 * k) 70) :
    ∃ o, prefix_int.Integer.added s d = ok o ∧
      (o = none → 2 ^ 64 - 1 < s.value.val + d.val * 128 ^ k) ∧
      (∀ w, o = some w → w.val = s.value.val + d.val * 128 ^ k) := by
  unfold prefix_int.Integer.added
  split
  · rename_i h0
    have : d.val = 0 := by scalar_tac
    refine ⟨_, rfl, by simp, fun w hw => ?_⟩
    simp only [Option.some.injEq] at hw
    rw [← hw, this]; simp
  · rename_i h0
    have hd0 : d.val ≠ 0 := fun hv => h0 (by scalar_tac)
    split
    · rename_i hs
      refine ⟨_, rfl, fun _ => ?_, by simp⟩
      have hk : 10 ≤ k := by
        have : 64 ≤ s.shift.val := by scalar_tac
        omega
      have h1 : 128 ^ 10 ≤ 128 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h2 : 128 ^ k ≤ d.val * 128 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (2 : Nat) ^ 64 - 1 < 128 ^ 10 := by decide
      omega
    · rename_i hs
      have hs64 : s.shift.val < 64 := by scalar_tac
      have hsk : s.shift.val = 7 * k := by omega
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.ShiftRight_spec core.num.U64.MAX s.shift hs64)
      rw [u64_max_val, Nat.shiftRight_eq_div_pow, hsk, pow7] at hiv
      have hpos : 0 < 128 ^ k := Nat.pow_pos (by decide)
      simp only [hi, bind_ok]
      split
      · rename_i hgt
        refine ⟨_, rfl, fun _ => ?_, by simp⟩
        have : i.val < d.val := (UScalar.lt_equiv _ _).mp hgt
        rw [hiv] at this
        have := (Nat.div_lt_iff_lt_mul hpos).mp this
        omega
      · rename_i hle
        have hle' : d.val ≤ i.val := Nat.le_of_not_lt (fun h => hle ((UScalar.lt_equiv _ _).mpr h))
        rw [hiv] at hle'
        have hm := (Nat.le_div_iff_mul_le hpos).mp hle'
        obtain ⟨j, hj, hjv, _⟩ := ok_of_spec (U64.ShiftLeft_spec d s.shift hs64)
        have hjv' : j.val = d.val * 128 ^ k := by
          rw [hjv, Nat.shiftLeft_eq, hsk, pow7]
          have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hsz]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hj, bind_ok]
        have hc := U64.checked_add_bv_spec s.value j
        refine ⟨_, rfl, fun hn => ?_, fun w hw => ?_⟩
        · rw [hn] at hc
          simp only [U64.max_eq] at hc
          rw [← hjv']; omega
        · rw [hw] at hc
          rw [hc.2.1, hjv']

theorem from_val (x : U8) : (core.convert.num.FromU64U8.from x).val = x.val :=
  core.convert.num.FromU64U8.from_val_eq x

theorem low7 (b : U8) : (b &&& 127#u8).val = contBits (oct b) := by
  rw [UScalar.val_and, contBits_oct]
  have := Nat.and_two_pow_sub_one_eq_mod b.val 7
  simpa using this

theorem high_bit (b : U8) : (b &&& 128#u8 = 0#u8) ↔ contFlag (oct b) = false := by
  have hb := b.hmax
  have hb' : b.val < 256 := by scalar_tac
  rw [contFlag_oct, UScalar.eq_equiv, UScalar.val_and]
  have h128 : (128#u8).val = 128 := rfl
  have h0 : (0#u8).val = 0 := rfl
  rw [h128, h0, and128 _ hb']
  simp


/-- The prefix octet. -/
theorem first_step (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (b : U8) (hp : p.val = N.n) (hpre : s.prefix = p) (hmv : s.max_value = mv)
    (hmo : s.max_octets = mo) (hmo1 : 1 ≤ mo.val) (hout : s.out = none) :
    ∃ t, prefix_int.Integer.first s b = ok t ∧ Inv N p mv mo t [oct b] := by
  obtain ⟨m, q, hm, hqp, hmval⟩ := mask_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hlow : (b &&& m).val = prefixBits N (oct b) := by
    rw [UScalar.val_and, hmval, hqq, hp, Nat.and_two_pow_sub_one_eq_mod, prefixBits_oct]
  have hmx : m.val = N.maxPrefix := by rw [hmval, hqq, hp]; rfl
  have hi := from_val (b &&& m)
  unfold prefix_int.Integer.first
  simp only [hpre, hm, lift, bind_ok, fail_spec, give_spec]
  split
  · rename_i h1
    refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
    refine Or.inr ⟨rfl, doomed_first_value ?_⟩
    have := (UScalar.lt_equiv _ _).mp h1
    rw [hmv, hi, hlow] at this
    exact this
  · rename_i h1
    have hle : (core.convert.num.FromU64U8.from (b &&& m)).val ≤ mv.val := by
      rw [← hmv]; exact Nat.le_of_not_lt (fun h => h1 ((UScalar.lt_equiv _ _).mpr h))
    rw [hi, hlow] at hle
    split
    · rename_i h2
      have h2' := (UScalar.lt_equiv _ _).mp h2
      rw [hlow, hmx] at h2'
      refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
      refine Or.inl ⟨_, rfl, ?_, ?_⟩
      · rw [hi, hlow]; exact Represents.inPrefix (oct b) h2'
      · rw [hi, hlow]; exact ⟨hle, by show [oct b].length ≤ mo.val; simpa using hmo1⟩
    · rename_i h2
      have h2' : ¬ (b &&& m).val < m.val := fun h => h2 ((UScalar.lt_equiv _ _).mpr h)
      rw [hlow, hmx] at h2'
      have hlt : prefixBits N (oct b) < 2 ^ N.n := by
        rw [prefixBits_oct]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hb : prefixBits N (oct b) = N.maxPrefix := by
        unfold PrefixSize.maxPrefix at h2' ⊢; omega
      split
      · rename_i h3
        refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
        refine Or.inr ⟨rfl, doomed_first_len hb ?_⟩
        have := (UScalar.lt_equiv _ _).mp h3
        rw [hmo] at this
        exact this
      · rename_i h3
        have h3' : 2 ≤ mo.val := by
          rw [← hmo]; exact Nat.le_of_not_lt (fun h => h3 ((UScalar.lt_equiv _ _).mpr h))
        refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
        refine ⟨?_, oct b, [], rfl, hb, by simp, rfl, ?_, ?_, ?_, rfl⟩
        · exact hout
        · show 1 < mo.val; omega
        · show (core.convert.num.FromU64U8.from (b &&& m)).val = _
          rw [hi, hlow, hb]; simp [contValue]
        · show (core.convert.num.FromU64U8.from (b &&& m)).val ≤ mv.val
          rw [hi, hlow]; exact hle


/-- A continuation octet. -/
theorem group_step (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (b : U8) (done : List UInt8) (hpre : s.prefix = p) (hmv : s.max_value = mv)
    (hmo : s.max_octets = mo) (hout : s.out = none) (hphase : s.phase = .Rest) (hr : RestInv N mv mo s done) :
    ∃ t, prefix_int.Integer.group s b = ok t ∧ Inv N p mv mo t (done ++ [oct b]) := by
  obtain ⟨b0, cs, rfl, hb, hcs, hoct, hoctlt, hval, hvle, hsh⟩ := hr
  have hsat : (core.num.Usize.saturating_add s.octets 1#usize).val = cs.length + 2 := by
    rw [usize_sat_add_val]
    have := mo.hmax
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]
    scalar_tac
  have hd : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = contBits (oct b) := by
    rw [from_val, low7]
  have hd128 : contBits (oct b) < 128 := by rw [contBits_oct]; omega
  have hfull : N.maxPrefix + contValue (cs ++ [oct b]) =
      s.value.val + (core.convert.num.FromU64U8.from (b &&& 127#u8)).val * 128 ^ cs.length := by
    rw [contValue_append, hval, hd]
    simp only [contValue, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm (contBits (oct b))]
    omega
  have hmvmax : mv.val ≤ 2 ^ 64 - 1 := by have := mv.hmax; scalar_tac
  obtain ⟨o, ho, hnone, hsome⟩ := added_spec
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8)) cs.length (by rw [hd]; exact hd128) hsh
  dsimp only at hnone hsome
  have hdone : b0 :: cs ++ [oct b] = b0 :: (cs ++ [oct b]) := rfl
  rw [hdone]
  unfold prefix_int.Integer.group
  simp only [lift, bind_ok, ho, fail_spec, give_spec]
  cases o with
  | none =>
    refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
    refine Or.inr ⟨rfl, doomed_rest_value hb hcs ?_⟩
    have := hnone rfl
    show mv.val < _
    omega
  | some w =>
    have hw := hsome w rfl
    simp only
    split
    · rename_i h1
      refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
      refine Or.inr ⟨rfl, doomed_rest_value hb hcs ?_⟩
      have := (UScalar.lt_equiv _ _).mp h1
      rw [hmv] at this
      show mv.val < _
      omega
    · rename_i h1
      have hwle : w.val ≤ mv.val := by
        rw [← hmv]; exact Nat.le_of_not_lt (fun h => h1 ((UScalar.lt_equiv _ _).mpr h))
      split
      · rename_i h2
        have hf : contFlag (oct b) = false := (high_bit b).mp h2
        refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
        have hrep := Represents.extended (N := N) b0 (cs ++ [oct b]) hb
          ((isContList_snoc cs (oct b)).mpr ⟨hcs, hf⟩)
        rw [hfull, ← hw] at hrep
        refine Or.inl ⟨w, rfl, hrep, hwle, ?_⟩
        show (b0 :: (cs ++ [oct b])).length ≤ mo.val
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · rename_i h2
        have hf : contFlag (oct b) = true := by
          have := (high_bit b).not.mp h2
          simpa using this
        split
        · rename_i h3
          refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
          refine Or.inr ⟨rfl, doomed_rest_len hb hcs hf ?_⟩
          have := (UScalar.le_equiv _ _).mp h3
          rw [hmo, hsat] at this
          exact this
        · rename_i h3
          have h3' : cs.length + 2 < mo.val := by
            have : ¬ (mo.val ≤ cs.length + 2) := by
              intro h; apply h3; apply (UScalar.le_equiv _ _).mpr; rw [hmo, hsat]; exact h
            omega
          have hcs' : ∀ x ∈ cs ++ [oct b], contFlag x = true := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hcs x hx
            · rw [List.mem_singleton.mp hx]; exact hf
          split
          · rename_i h4
            have h4' : s.shift.val < 64 := (UScalar.lt_equiv _ _).mp h4
            obtain ⟨z, hz, hzv⟩ := ok_of_spec (U32.add_spec (x := s.shift) (y := 7#u32)
              (by scalar_tac))
            simp only [hz, bind_ok]
            refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
            unfold Phased; simp only [hphase]
            refine ⟨hout, b0, cs ++ [oct b], rfl, hb, hcs', ?_, ?_, ?_,
              ?_, ?_⟩
            · show (core.num.Usize.saturating_add s.octets 1#usize).val = _
              rw [hsat]; simp
            · show (core.num.Usize.saturating_add s.octets 1#usize).val < mo.val
              rw [hsat]; exact h3'
            · show w.val = _
              rw [hw, hfull]
            · exact hwle
            · show z.val = _
              have h7 : (7#u32).val = 7 := rfl
              rw [hzv, h7, hsh]
              simp only [List.length_append, List.length_singleton]
              omega
          · rename_i h4
            have h4' : 64 ≤ s.shift.val :=
              Nat.le_of_not_lt (fun h => h4 ((UScalar.lt_equiv _ _).mpr h))
            refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
            unfold Phased; simp only [hphase]
            refine ⟨hout, b0, cs ++ [oct b], rfl, hb, hcs', ?_, ?_, ?_,
              ?_, ?_⟩
            · show (core.num.Usize.saturating_add s.octets 1#usize).val = _
              rw [hsat]; simp
            · show (core.num.Usize.saturating_add s.octets 1#usize).val < mo.val
              rw [hsat]; exact h3'
            · show w.val = _
              rw [hw, hfull]
            · exact hwle
            · show s.shift.val = _
              rw [hsh]
              simp only [List.length_append, List.length_singleton]
              omega


/-! ## The reader is a lawful bytewise parser -/

theorem first_total (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.first s b = ok t := by
  obtain ⟨m, q, hm, _, _⟩ := mask_spec s.prefix
  unfold prefix_int.Integer.first
  simp only [hm, lift, bind_ok, fail_spec, give_spec]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem added_total (s : prefix_int.Integer) (d : U64) :
    ∃ o, prefix_int.Integer.added s d = ok o := by
  unfold prefix_int.Integer.added
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i hs
      have hs64 : s.shift.val < 64 := Nat.lt_of_not_le (fun h => hs ((UScalar.le_equiv _ _).mpr
        (by simpa using h)))
      obtain ⟨i, hi, _⟩ := ok_of_spec (U64.ShiftRight_spec core.num.U64.MAX s.shift hs64)
      simp only [hi, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨j, hj, _⟩ := ok_of_spec (U64.ShiftLeft_spec d s.shift hs64)
        simp only [hj, bind_ok]
        exact ⟨_, rfl⟩

theorem group_total (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.group s b = ok t := by
  obtain ⟨o, ho⟩ := added_total
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8))
  unfold prefix_int.Integer.group
  simp only [lift, bind_ok, ho, fail_spec, give_spec]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some w =>
    simp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · split
          · rename_i h4
            have h4' : s.shift.val < 64 := (UScalar.lt_equiv _ _).mp h4
            obtain ⟨z, hz, _⟩ := ok_of_spec (U32.add_spec (x := s.shift) (y := 7#u32)
              (by scalar_tac))
            simp only [hz, bind_ok]
            exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩

theorem byte_total (s : prefix_int.Integer) (b : U8) : ∃ t, BI.byte s b = ok t := by
  show ∃ t, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t
  unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
  cases s.phase
  · exact first_total s b
  · exact group_total s b
  · exact ⟨_, rfl⟩

/-- The reader's meaning of one octet: the translated `byte`. -/
noncomputable abbrev byteF : prefix_int.Integer → U8 → prefix_int.Integer := byteMeaning BI

theorem full_eq' (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full s = ok (fullF s) := full_eq s

theorem byte_eq' (s : prefix_int.Integer) (b : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok (byteF s b) :=
  byteMeaning_spec BI byte_total s b

theorem run_loop_feed (r : Slice U8) :
    ∀ (k : Nat) (s : prefix_int.Integer) (taken : Usize), taken.val ≤ r.val.length →
      r.val.length - taken.val = k →
      ∃ n s1, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop s r taken =
          ok (n, s1) ∧ taken.val ≤ n.val ∧ n.val ≤ r.val.length ∧
        feed fullF byteF s ((r.val.drop taken.val).take (n.val - taken.val)) = (s1, []) ∧
        (n.val = r.val.length ∨ fullF s1 = true) := by
  intro k
  induction k with
  | zero =>
    intro s taken hle hk
    refine ⟨taken, s, ?_, Nat.le_refl _, hle, by simp [feed], Or.inl (by omega)⟩
    rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
    have : ¬ taken < Slice.len r := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp [this]
  | succ k ih =>
    intro s taken hle hk
    have hlt : taken.val < r.val.length := by omega
    rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
    have hlt' : taken < Slice.len r := by
      apply (UScalar.lt_equiv _ _).mpr; simpa [Slice.len_val] using hlt
    simp only [hlt', ↓reduceIte, full_eq', bind_ok]
    by_cases hf : fullF s = true
    · simp only [hf, ↓reduceIte]
      exact ⟨taken, s, rfl, Nat.le_refl _, hle, by simp [feed], Or.inr hf⟩
    · have hf' : fullF s = false := by simpa using hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec r taken (by simpa using hlt))
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.add_spec (x := taken) (y := 1#usize)
        (by have := r.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at ht1v
      simp only [hx, bind_ok, byte_eq' s x, ht1]
      obtain ⟨n, s1, hloop, hn1, hn2, hfeed, hstop⟩ := ih (byteF s x) t1 (by omega) (by omega)
      refine ⟨n, s1, hloop, by omega, hn2, ?_, hstop⟩
      have hsplit : (r.val.drop taken.val).take (n.val - taken.val) =
          x :: (r.val.drop t1.val).take (n.val - t1.val) := by
        rw [List.drop_eq_getElem_cons hlt, ht1v, hxv]
        have : n.val - taken.val = (n.val - (taken.val + 1)) + 1 := by omega
        rw [this, List.take_succ_cons]
      rw [hsplit]
      simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
      exact hfeed

theorem integer_lawful : Lawful BI fullF byteF where
  full_eq := full_eq
  byte_eq := byteMeaning_spec BI byte_total
  run_eq s r _ := by
    obtain ⟨n, s1, h, _, hn, hf, -⟩ := run_loop_feed r _ s 0#usize (by simp) rfl
    refine ⟨n, s1, h, hn, ?_⟩
    simpa using hf


/-! ## The reader over a whole input -/

theorem with_limits_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧ Inv N p mv mo s0 [] := by
  obtain ⟨q, hq, _, _, hqp⟩ := prefix_size_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  unfold prefix_int.Integer.with_limits
  simp only [hq, bind_ok, hqq]
  split
  · rename_i h0
    refine ⟨_, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, doomed_empty N _ ?_⟩⟩
    show mo.val = 0
    rw [h0]; rfl
  · rename_i h0
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have : mo.val ≠ 0 := fun h => h0 (by scalar_tac)
    omega

theorem byte_step (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s : prefix_int.Integer) (done : List UInt8) (b : U8) (hs : Inv N p mv mo s done)
    (hf : fullF s = false) : Inv N p mv mo (byteF s b) (done ++ [oct b]) := by
  obtain ⟨hpre, hmv, hmo, hph⟩ := hs
  unfold Phased at hph
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, hout, hmo1⟩ := hph
    obtain ⟨t, ht, hinv⟩ := first_step N p mv mo s b hp hpre hmv hmo hmo1 hout
    have hbt : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
      unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
      rw [hphase]; exact ht
    rw [show byteF s b = t from byteMeaning_of_eq BI s t b hbt]
    simpa using hinv
  | Rest =>
    rw [hphase] at hph
    obtain ⟨hout, hr⟩ := hph
    obtain ⟨t, ht, hinv⟩ := group_step N p mv mo s b done hpre hmv hmo hout hphase hr
    have hbt : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
      unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
      rw [hphase]; exact ht
    rw [show byteF s b = t from byteMeaning_of_eq BI s t b hbt]
    exact hinv
  | Done =>
    simp [fullF, hphase] at hf

theorem feed_inv (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize) :
    ∀ (l : List U8) (s : prefix_int.Integer) (done : List UInt8), Inv N p mv mo s done →
      ∃ used, l = used ++ (feed fullF byteF s l).2 ∧
        Inv N p mv mo (feed fullF byteF s l).1 (done ++ used.map oct) ∧
        (fullF (feed fullF byteF s l).1 = false → (feed fullF byteF s l).2 = []) := by
  intro l
  induction l with
  | nil =>
    intro s done hs
    exact ⟨[], by simp [feed], by simpa [feed] using hs, by simp [feed]⟩
  | cons b l ih =>
    intro s done hs
    by_cases hf : fullF s = true
    · refine ⟨[], by simp [feed, hf], by simpa [feed, hf] using hs, fun h => ?_⟩
      simp [feed, hf] at h
    · have hf' : fullF s = false := by simpa using hf
      obtain ⟨used, h1, h2, h3⟩ := ih (byteF s b) (done ++ [oct b]) (byte_step N p hp mv mo s done b hs hf')
      refine ⟨b :: used, ?_, ?_, ?_⟩
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte, List.cons_append]
        rw [← h1]
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte, List.map_cons]
        simpa using h2
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
        exact h3

/-- What the reader's output says, in the spec's terms: no output yet is a
request for more octets, the integer is a value with the octets it used,
and the overflow error is the decoding error. -/
def outcome (o : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (used : Nat) : Option Outcome :=
  match o with
  | none => some .needMore
  | some (.Ok (.Last v)) => some (.value v.val used)
  | some (.Err .Overflow) => some .decodingError
  | _ => none

theorem must_of_inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (used rest : List UInt8) (hs : Inv N p mv mo s used) (hopen : fullF s = false → rest = []) :
    ∃ out, outcome s.out used.length = some out ∧ DecoderMust N (lim mv mo) (used ++ rest) out := by
  obtain ⟨_, _, _, hph⟩ := hs
  unfold Phased at hph
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, hout, hmo1⟩ := hph
    have hr : rest = [] := hopen (by simp [fullF, hphase])
    subst hr
    refine ⟨.needMore, by simp [outcome, hout], ?_⟩
    exact must_of_open (no_rep_nil N) (open_nil hmo1)
  | Rest =>
    rw [hphase] at hph
    obtain ⟨hout, b, cs, rfl, hb, hcs, hoct, hoctlt, _, hvle, _⟩ := hph
    have hr : rest = [] := hopen (by simp [fullF, hphase])
    subst hr
    refine ⟨.needMore, by simp [outcome, hout], ?_⟩
    rw [List.append_nil]
    refine must_of_open (no_rep_rest hb hcs) (open_rest hb hcs ?_ ?_)
    · show _ ≤ mv.val; omega
    · show _ ≤ mo.val; omega
  | Done =>
    rw [hphase] at hph
    rcases hph with ⟨v, hout, hr, hw⟩ | ⟨hout, hd⟩
    · exact ⟨_, by simp [outcome, hout], must_of_good hr hw⟩
    · exact ⟨_, by simp [outcome, hout], must_of_doomed hd⟩

theorem next_out (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s =
      ok (s.out, { s with out := none }) := by
  simp [prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next,
    core.option.Option.take]

theorem decode_from (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s0 : prefix_int.Integer) (hinv : Inv N p mv mo s0 []) (input : List U8) :
    (feed fullF byteF s0 input).2 <:+ input ∧
      ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next
          (feed fullF byteF s0 input).1 = ok (o, s2) ∧
        ∃ out, outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out ∧
          DecoderMust N (lim mv mo) (input.map oct) out := by
  obtain ⟨used, hsplit, hinv1, hopen⟩ := feed_inv N p hp mv mo input s0 [] hinv
  refine ⟨⟨used, hsplit.symm⟩, _, _, next_out _, ?_⟩
  have hlen : input.length - (feed fullF byteF s0 input).2.length = (used.map oct).length := by
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    simp only [List.length_map]
    omega
  rw [hlen]
  have hmap : input.map oct = used.map oct ++ (feed fullF byteF s0 input).2.map oct := by
    rw [← List.map_append, ← hsplit]
  rw [hmap]
  apply must_of_inv N p mv mo _ _ _ (by simpa using hinv1)
  intro hf
  rw [hopen hf]; rfl

/-! ## Main theorems: the reader -/

/-- RFC 7541 Section 5.1 and Section 7.4, the decoder rule. A reader built by
`Integer::with_limits p mv mo`, for prefix size `N` (`p = N`), takes octets
of any input one at a time until it decides, leaving the octets after. What
its `next` then reports, read through `outcome` (counting the octets it
took), is the outcome `DecoderMust` requires for that input under the limits
`mv` and `mo`: the value and length of a representation within the limits,
the decoding error for one that exceeds either or will exceed one however it
ends, and a request for more octets only when the input could still finish
within them. -/
theorem decode_refines (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (input : List U8) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
      (feed fullF byteF s0 input).2 <:+ input ∧
      ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next
          (feed fullF byteF s0 input).1 = ok (o, s2) ∧
        ∃ out, outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out ∧
          DecoderMust N (lim mv mo) (input.map oct) out := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  exact ⟨s0, h0, decode_from N p hp mv mo s0 hinv input⟩

/-- However the input arrives in pieces, feeding them in order leaves the
reader exactly where `decode_refines` puts it (codec's `feed_any_cut`). -/
theorem decode_any_cut (s0 : prefix_int.Integer) (pieces : List (List U8)) :
    feedPieces fullF byteF s0 pieces = feed fullF byteF s0 pieces.flatten :=
  feed_any_cut fullF byteF s0 pieces

/-- The same through the translated `step` (the codec's `pull`) over any
source that holds its octets in order, whatever runs it exposes: one `step`
of a fresh reader, then `next`, reports what `DecoderMust` requires for the
octets the source held, and leaves the octets after the integer in the
source. -/
theorem step_refines {I : Type} (src : fictionet_codec.machine.Source I U8) (held : I → List U8)
    (valid : I → Prop) (hI : Fifo src held valid) (N : PrefixSize) (p : U8)
    (hp : p.val = N.n) (mv : U64) (mo : Usize) (now : fictionet_core.Time) (i : I)
    (hi : valid i) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
      ∃ tick s1 i1, prefix_int.Integer.Insts.Fictionet_codecMachineSMU8.step src s0 now i =
          ok (tick, s1, i1) ∧ valid i1 ∧ held i1 <:+ held i ∧
        ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1 =
            ok (o, s2) ∧
          ∃ out, outcome o ((held i).length - (held i1).length) = some out ∧
            DecoderMust N (lim mv mo) ((held i).map oct) out := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  obtain ⟨tick, s1, i1, hpull, hv1, hfeed⟩ :=
    pull_refines BI src fullF byteF held valid integer_lawful hI s0 now i hi
  obtain ⟨hsuf, rest⟩ := decode_from N p hp mv mo s0 hinv (held i)
  rw [hfeed] at hsuf rest
  exact ⟨s0, h0, tick, s1, i1, hpull, hv1, hsuf, rest⟩


end PrefixIntRefines
