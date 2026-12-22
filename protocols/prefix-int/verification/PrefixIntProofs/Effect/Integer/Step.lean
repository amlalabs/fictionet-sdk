module

public import FictionetProtoPrefixInt.Groups.prefix_int_Error
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_byte
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_run_loop
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_added
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_first
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_group
public import Library
public import Driver
public import PrefixIntProofs.Effect.Constants
public import PrefixIntProofs.Effect.Integer.Init
public import PrefixIntProofs.Lemmas.IntegerState
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_byte
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise_run_loop
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_added
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_fail
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_first
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_give
import all FictionetProtoPrefixInt.Groups.prefix_int_Integer_group

@[expose] public section

/-! # Pure effect lemmas for `Integer::{added, first, group, byte, run}`

Every lemma states one translated function's result in terms of its inputs and
callee calls, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open CodecInputProofs

namespace PrefixIntRefines

theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem pow7 (k : Nat) : 2 ^ (7 * k) = 128 ^ k := by
  rw [Nat.pow_mul]

/-- Outcome of `Integer::added s d` when `s.shift = min (7 * k) 70`. -/
structure AddedOutcome (s : prefix_int.Integer) (d : U64) (k : Nat) (o : Option U64) : Prop where
  call : prefix_int.Integer.added s d = ok o
  overflow : o = none → 2 ^ 64 - 1 < s.value.val + d.val * 128 ^ k
  addedVal : ∀ w, o = some w → w.val = s.value.val + d.val * 128 ^ k

theorem added_effect (s : prefix_int.Integer) (d : U64) (k : Nat) (hd : d.val < 128)
    (hsh : s.shift.val = min (7 * k) 70) :
    ∃ o, AddedOutcome s d k o := by
  by_cases h0 : d = 0#u64
  · have hv0 : d.val = 0 := by scalar_tac
    refine ⟨some s.value, {
      call := by unfold prefix_int.Integer.added; simp only [h0, ↓reduceIte]
      overflow := by simp
      addedVal := fun w hw => by simp only [Option.some.injEq] at hw; rw [← hw, hv0]; simp
    }⟩
  · have hd0 : d.val ≠ 0 := fun hv => h0 (by scalar_tac)
    by_cases hs : s.shift ≥ 64#u32
    · refine ⟨none, {
        call := by unfold prefix_int.Integer.added; simp only [h0, hs, ↓reduceIte]
        overflow := fun _ => by
          have h64 : 64 ≤ s.shift.val := by scalar_tac
          have hk : 10 ≤ k := by omega
          have h1 : 128 ^ 10 ≤ 128 ^ k := Nat.pow_le_pow_right (by decide) hk
          have h2 : 128 ^ k ≤ d.val * 128 ^ k := Nat.le_mul_of_pos_left _ (by omega)
          have h3 : (2 : Nat) ^ 64 - 1 < 128 ^ 10 := by decide
          omega
        addedVal := by simp
      }⟩
    · have hs64 : s.shift.val < 64 := by scalar_tac
      have hsk : s.shift.val = 7 * k := by omega
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.ShiftRight_spec core.num.U64.MAX s.shift hs64)
      rw [u64_max_val, Nat.shiftRight_eq_div_pow, hsk, pow7] at hiv
      have hpos : 0 < 128 ^ k := Nat.pow_pos (by decide)
      by_cases hgt : d > i
      · refine ⟨none, {
          call := by unfold prefix_int.Integer.added; simp only [h0, hs, ↓reduceIte, hi, bind_ok, hgt]
          overflow := fun _ => by
            have : i.val < d.val := (UScalar.lt_equiv _ _).mp hgt
            rw [hiv] at this
            have := (Nat.div_lt_iff_lt_mul hpos).mp this
            omega
          addedVal := by simp
        }⟩
      · have hle' : d.val ≤ i.val := Nat.le_of_not_lt (fun h => hgt ((UScalar.lt_equiv _ _).mpr h))
        rw [hiv] at hle'
        have hm := (Nat.le_div_iff_mul_le hpos).mp hle'
        obtain ⟨j, hj, hjv, _⟩ := ok_of_spec (U64.ShiftLeft_spec d s.shift hs64)
        have hjv' : j.val = d.val * 128 ^ k := by
          rw [hjv, Nat.shiftLeft_eq, hsk, pow7]
          have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hsz]
          exact Nat.mod_eq_of_lt (by omega)
        have hc := U64.checked_add_bv_spec s.value j
        refine ⟨U64.checked_add s.value j, {
          call := by
            unfold prefix_int.Integer.added
            simp only [h0, hs, ↓reduceIte, hi, bind_ok, hgt, hj]
          overflow := fun hn => by
            rw [hn] at hc
            simp only [U64.max_eq] at hc
            rw [← hjv']; omega
          addedVal := fun w hw => by
            rw [hw] at hc
            rw [hc.2.1, hjv']
        }⟩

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

/-- Branch outcomes of `Integer::first s b` for prefix mask `m`. -/
inductive FirstStep (s t : prefix_int.Integer) (b m : U8) : Prop
  | valueTooLarge (hv : s.max_value.val < (b &&& m).val)
      (hphase : t.phase = .Done) (hout : t.out = some (.Err .Overflow))
  | fitsPrefix (hv : (b &&& m).val ≤ s.max_value.val) (hlt : (b &&& m).val < m.val)
      (hphase : t.phase = .Done)
      (hout : t.out = some (.Ok (.Last (core.convert.num.FromU64U8.from (b &&& m)))))
  | octetsTooSmall (hv : (b &&& m).val ≤ s.max_value.val) (hge : ¬ (b &&& m).val < m.val)
      (hmo : s.max_octets.val < 2) (hphase : t.phase = .Done)
      (hout : t.out = some (.Err .Overflow))
  | needRest (hv : (b &&& m).val ≤ s.max_value.val) (hge : ¬ (b &&& m).val < m.val)
      (hmo : 2 ≤ s.max_octets.val) (hphase : t.phase = .Rest) (hout : t.out = s.out)
      (hoct : t.octets.val = 1) (hval : t.value.val = (b &&& m).val) (hsh : t.shift.val = 0)

/-- Outcome of `Integer::first s b` given `mask s.prefix = ok m`. -/
structure FirstOutcome (s t : prefix_int.Integer) (b m : U8) : Prop where
  call : prefix_int.Integer.first s b = ok t
  prefixEq : t.prefix = s.prefix
  maxValueEq : t.max_value = s.max_value
  maxOctetsEq : t.max_octets = s.max_octets
  step : FirstStep s t b m

theorem first_effect {s : prefix_int.Integer} {b m : U8}
    (hm : prefix_int.mask s.prefix = ok m) :
    ∃ t, FirstOutcome s t b m := by
  have hi : (core.convert.num.FromU64U8.from (b &&& m)).val = (b &&& m).val :=
    core.convert.num.FromU64U8.from_val_eq (b &&& m)
  by_cases h1 : core.convert.num.FromU64U8.from (b &&& m) > s.max_value
  · have h1v : s.max_value.val < (b &&& m).val := by
      have := (UScalar.lt_equiv _ _).mp h1; rwa [hi] at this
    have hcall : prefix_int.Integer.first s b =
        ok { s with
          value := core.convert.num.FromU64U8.from (b &&& m)
          octets := 1#usize
          phase := .Done
          out := some (.Err .Overflow) } := by
      unfold prefix_int.Integer.first
      simp only [hm, lift, bind_ok, fail_spec, give_spec, h1, ↓reduceIte]
    exact ⟨_, {
      call := hcall
      prefixEq := rfl
      maxValueEq := rfl
      maxOctetsEq := rfl
      step := FirstStep.valueTooLarge h1v rfl rfl
    }⟩
  · have h1v : (b &&& m).val ≤ s.max_value.val := by
      have := Nat.le_of_not_lt (fun h => h1 ((UScalar.lt_equiv _ _).mpr h)); rwa [hi] at this
    by_cases h2 : (b &&& m) < m
    · have h2v : (b &&& m).val < m.val := (UScalar.lt_equiv _ _).mp h2
      have hcall : prefix_int.Integer.first s b =
          ok { s with
            value := core.convert.num.FromU64U8.from (b &&& m)
            octets := 1#usize
            phase := .Done
            out := some (.Ok (.Last (core.convert.num.FromU64U8.from (b &&& m)))) } := by
        unfold prefix_int.Integer.first
        simp only [hm, lift, bind_ok, fail_spec, give_spec, h1, h2, ↓reduceIte]
      exact ⟨_, {
        call := hcall
        prefixEq := rfl
        maxValueEq := rfl
        maxOctetsEq := rfl
        step := FirstStep.fitsPrefix h1v h2v rfl rfl
      }⟩
    · have h2v : ¬ (b &&& m).val < m.val := fun h => h2 ((UScalar.lt_equiv _ _).mpr h)
      by_cases h3 : s.max_octets < 2#usize
      · have h3v : s.max_octets.val < 2 := (UScalar.lt_equiv _ _).mp h3
        have hcall : prefix_int.Integer.first s b =
            ok { s with
              value := core.convert.num.FromU64U8.from (b &&& m)
              octets := 1#usize
              phase := .Done
              out := some (.Err .Overflow) } := by
          unfold prefix_int.Integer.first
          simp only [hm, lift, bind_ok, fail_spec, give_spec, h1, h2, h3, ↓reduceIte]
        exact ⟨_, {
          call := hcall
          prefixEq := rfl
          maxValueEq := rfl
          maxOctetsEq := rfl
          step := FirstStep.octetsTooSmall h1v h2v h3v rfl rfl
        }⟩
      · have h3v : 2 ≤ s.max_octets.val := Nat.le_of_not_lt (fun h => h3 ((UScalar.lt_equiv _ _).mpr h))
        have hcall : prefix_int.Integer.first s b =
            ok { s with
              value := core.convert.num.FromU64U8.from (b &&& m)
              shift := 0#u32
              octets := 1#usize
              phase := .Rest } := by
          unfold prefix_int.Integer.first
          simp only [hm, lift, bind_ok, fail_spec, give_spec, h1, h2, h3, ↓reduceIte]
        exact ⟨_, {
          call := hcall
          prefixEq := rfl
          maxValueEq := rfl
          maxOctetsEq := rfl
          step := FirstStep.needRest h1v h2v h3v rfl rfl rfl hi rfl
        }⟩

theorem first_total (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.first s b = ok t := by
  obtain ⟨q, hq⟩ := prefix_size_effect s.prefix
  obtain ⟨m, hm⟩ := mask_effect hq.call hq.oneLe hq.leEight
  obtain ⟨t, ht⟩ := first_effect (s := s) (b := b) hm.call
  exact ⟨t, ht.call⟩

/-- Branch outcomes of `Integer::group s b` given `added` returned `o`. -/
inductive GroupStep (s t : prefix_int.Integer) (b : U8) (o : Option U64) : Prop
  | addOverflow (ho : o = none) (hphase : t.phase = .Done) (hout : t.out = some (.Err .Overflow))
  | valueOverflow (w : U64) (ho : o = some w) (hgt : s.max_value.val < w.val)
      (hphase : t.phase = .Done) (hout : t.out = some (.Err .Overflow))
  | finished (w : U64) (ho : o = some w) (hle : w.val ≤ s.max_value.val)
      (hbit : b &&& 128#u8 = 0#u8) (hphase : t.phase = .Done) (hout : t.out = some (.Ok (.Last w)))
  | octetsOverflow (w : U64) (ho : o = some w) (hle : w.val ≤ s.max_value.val)
      (hbit : b &&& 128#u8 ≠ 0#u8)
      (hmo : s.max_octets.val ≤ (core.num.Usize.saturating_add s.octets 1#usize).val)
      (hphase : t.phase = .Done) (hout : t.out = some (.Err .Overflow))
  | more (w : U64) (ho : o = some w) (hle : w.val ≤ s.max_value.val)
      (hbit : b &&& 128#u8 ≠ 0#u8)
      (hmo : (core.num.Usize.saturating_add s.octets 1#usize).val < s.max_octets.val)
      (hphase : t.phase = s.phase) (hout : t.out = s.out)
      (hoct : t.octets = core.num.Usize.saturating_add s.octets 1#usize) (hval : t.value = w)
      (hsh : t.shift.val = if s.shift.val < 64 then s.shift.val + 7 else s.shift.val)

/-- Outcome of `Integer::group s b`. -/
structure GroupOutcome (s t : prefix_int.Integer) (b : U8) (o : Option U64) : Prop where
  call : prefix_int.Integer.group s b = ok t
  prefixEq : t.prefix = s.prefix
  maxValueEq : t.max_value = s.max_value
  maxOctetsEq : t.max_octets = s.max_octets
  step : GroupStep s t b o

theorem group_effect {s : prefix_int.Integer} {b : U8} {o : Option U64}
    (ho : prefix_int.Integer.added
      { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
      (core.convert.num.FromU64U8.from (b &&& 127#u8)) = ok o) :
    ∃ t, GroupOutcome s t b o := by
  cases o with
  | none =>
    have hcall : prefix_int.Integer.group s b =
        ok { s with
          octets := core.num.Usize.saturating_add s.octets 1#usize
          phase := .Done
          out := some (.Err .Overflow) } := by
      unfold prefix_int.Integer.group
      simp only [lift, bind_ok, ho, fail_spec, give_spec]
    exact ⟨_, {
      call := hcall
      prefixEq := rfl
      maxValueEq := rfl
      maxOctetsEq := rfl
      step := GroupStep.addOverflow rfl rfl rfl
    }⟩
  | some w =>
    by_cases h1 : w > s.max_value
    · have h1v : s.max_value.val < w.val := (UScalar.lt_equiv _ _).mp h1
      have hcall : prefix_int.Integer.group s b =
          ok { s with
            value := w
            octets := core.num.Usize.saturating_add s.octets 1#usize
            phase := .Done
            out := some (.Err .Overflow) } := by
        unfold prefix_int.Integer.group
        simp only [lift, bind_ok, ho, fail_spec, give_spec, h1, ↓reduceIte]
      exact ⟨_, {
        call := hcall
        prefixEq := rfl
        maxValueEq := rfl
        maxOctetsEq := rfl
        step := GroupStep.valueOverflow w rfl h1v rfl rfl
      }⟩
    · have h1v : w.val ≤ s.max_value.val := Nat.le_of_not_lt (fun h => h1 ((UScalar.lt_equiv _ _).mpr h))
      by_cases h2 : b &&& 128#u8 = 0#u8
      · have hcall : prefix_int.Integer.group s b =
            ok { s with
              value := w
              octets := core.num.Usize.saturating_add s.octets 1#usize
              phase := .Done
              out := some (.Ok (.Last w)) } := by
          unfold prefix_int.Integer.group
          simp only [lift, bind_ok, ho, fail_spec, give_spec, h1, h2, ↓reduceIte]
        exact ⟨_, {
          call := hcall
          prefixEq := rfl
          maxValueEq := rfl
          maxOctetsEq := rfl
          step := GroupStep.finished w rfl h1v h2 rfl rfl
        }⟩
      · by_cases h3 : core.num.Usize.saturating_add s.octets 1#usize ≥ s.max_octets
        · have h3v : s.max_octets.val ≤ (core.num.Usize.saturating_add s.octets 1#usize).val :=
            (UScalar.le_equiv _ _).mp h3
          have hcall : prefix_int.Integer.group s b =
              ok { s with
                value := w
                octets := core.num.Usize.saturating_add s.octets 1#usize
                phase := .Done
                out := some (.Err .Overflow) } := by
            unfold prefix_int.Integer.group
            simp only [lift, bind_ok, ho, fail_spec, give_spec, h1, h2, h3, ↓reduceIte]
          exact ⟨_, {
            call := hcall
            prefixEq := rfl
            maxValueEq := rfl
            maxOctetsEq := rfl
            step := GroupStep.octetsOverflow w rfl h1v h2 h3v rfl rfl
          }⟩
        · have h3v : (core.num.Usize.saturating_add s.octets 1#usize).val < s.max_octets.val :=
            Nat.lt_of_not_le (fun h => h3 ((UScalar.le_equiv _ _).mpr h))
          by_cases h4 : s.shift < 64#u32
          · have h4v : s.shift.val < 64 := (UScalar.lt_equiv _ _).mp h4
            obtain ⟨z, hz, hzv⟩ := ok_of_spec (U32.add_spec (x := s.shift) (y := 7#u32) (by scalar_tac))
            have hcall : prefix_int.Integer.group s b =
                ok { s with
                  value := w
                  shift := z
                  octets := core.num.Usize.saturating_add s.octets 1#usize } := by
              unfold prefix_int.Integer.group
              simp only [lift, bind_ok, ho, fail_spec, give_spec, h1, h2, h3, h4, ↓reduceIte, hz]
            exact ⟨_, {
              call := hcall
              prefixEq := rfl
              maxValueEq := rfl
              maxOctetsEq := rfl
              step := GroupStep.more w rfl h1v h2 h3v rfl rfl rfl rfl (by
                have h7 : (7#u32).val = 7 := rfl
                simp only [h4v, ↓reduceIte, hzv, h7])
            }⟩
          · have h4v : ¬ s.shift.val < 64 := fun h => h4 ((UScalar.lt_equiv _ _).mpr h)
            have hcall : prefix_int.Integer.group s b =
                ok { s with
                  value := w
                  octets := core.num.Usize.saturating_add s.octets 1#usize } := by
              unfold prefix_int.Integer.group
              simp only [lift, bind_ok, ho, fail_spec, give_spec, h1, h2, h3, h4, ↓reduceIte]
            exact ⟨_, {
              call := hcall
              prefixEq := rfl
              maxValueEq := rfl
              maxOctetsEq := rfl
              step := GroupStep.more w rfl h1v h2 h3v rfl rfl rfl rfl (by simp only [h4v, ↓reduceIte])
            }⟩

theorem group_total (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.group s b = ok t := by
  obtain ⟨o, ho⟩ := added_total
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8))
  obtain ⟨t, ht⟩ := group_effect ho
  exact ⟨t, ht.call⟩

theorem byte_effect_prefix {s : prefix_int.Integer} (hp : s.phase = .Prefix) (b : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b =
      prefix_int.Integer.first s b := by
  unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
  rw [hp]

theorem byte_effect_rest {s : prefix_int.Integer} (hp : s.phase = .Rest) (b : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b =
      prefix_int.Integer.group s b := by
  unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
  rw [hp]

theorem byte_effect_done {s : prefix_int.Integer} (hp : s.phase = .Done) (b : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok s := by
  unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
  rw [hp]

theorem byte_total (s : prefix_int.Integer) (b : U8) : ∃ t, BI.byte s b = ok t := by
  cases hp : s.phase with
  | Prefix => rw [show BI.byte s b = prefix_int.Integer.first s b from byte_effect_prefix hp b]; exact first_total s b
  | Rest => rw [show BI.byte s b = prefix_int.Integer.group s b from byte_effect_rest hp b]; exact group_total s b
  | Done => exact ⟨s, byte_effect_done hp b⟩

/-- The reader's meaning of one octet: the translated `byte`. -/
noncomputable abbrev byteF : prefix_int.Integer → U8 → prefix_int.Integer := byteMeaning BI

theorem byte_eq' (s : prefix_int.Integer) (b : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok (byteF s b) :=
  byteMeaning_spec BI byte_total s b

/-- Outcome of `Integer::run_loop` on slice `r` starting at `taken`. -/
structure RunLoopOutcome (r : Slice U8) (s : prefix_int.Integer) (taken n : Usize)
    (s1 : prefix_int.Integer) : Prop where
  call : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop s r taken = ok (n, s1)
  geTaken : taken.val ≤ n.val
  leLen : n.val ≤ r.val.length
  fed : feed fullF byteF s ((r.val.drop taken.val).take (n.val - taken.val)) = (s1, [])
  stopped : n.val = r.val.length ∨ fullF s1 = true

theorem run_loop_feed (r : Slice U8) :
    ∀ (k : Nat) (s : prefix_int.Integer) (taken : Usize), taken.val ≤ r.val.length →
      r.val.length - taken.val = k →
      ∃ n s1, RunLoopOutcome r s taken n s1 := by
  intro k
  induction k with
  | zero =>
    intro s taken hle hk
    have hge : ¬ taken < Slice.len r := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    refine ⟨taken, s, {
      call := by
        rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hge]
      geTaken := Nat.le_refl _
      leLen := hle
      fed := by simp [feed]
      stopped := Or.inl (by omega)
    }⟩
  | succ k ih =>
    intro s taken hle hk
    have hlt : taken.val < r.val.length := by omega
    have hlt' : taken < Slice.len r := by
      apply (UScalar.lt_equiv _ _).mpr; simpa [Slice.len_val] using hlt
    by_cases hf : fullF s = true
    · refine ⟨taken, s, {
        call := by
          rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
          simp only [hlt', ↓reduceIte, full_effect, bind_ok, hf]
        geTaken := Nat.le_refl _
        leLen := hle
        fed := by simp [feed]
        stopped := Or.inr hf
      }⟩
    · have hf' : fullF s = false := by simpa using hf
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec r taken (by simpa using hlt))
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.add_spec (x := taken) (y := 1#usize)
        (by have := r.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at ht1v
      obtain ⟨n, s1, hrec⟩ := ih (byteF s x) t1 (by omega) (by omega)
      refine ⟨n, s1, {
        call := by
          rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
          simp only [hlt', ↓reduceIte, full_effect, bind_ok, hf', Bool.false_eq_true, hx,
            byte_eq' s x, ht1]
          exact hrec.call
        geTaken := by have := hrec.geTaken; omega
        leLen := hrec.leLen
        fed := by
          have hsplit : (r.val.drop taken.val).take (n.val - taken.val) =
              x :: (r.val.drop t1.val).take (n.val - t1.val) := by
            rw [List.drop_eq_getElem_cons hlt, ht1v, hxv]
            have : n.val - taken.val = (n.val - (taken.val + 1)) + 1 := by
              have := hrec.geTaken; omega
            rw [this, List.take_succ_cons]
          rw [hsplit]
          simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
          exact hrec.fed
        stopped := hrec.stopped
      }⟩

theorem integer_lawful : Lawful BI fullF byteF where
  full_eq := full_effect
  byte_eq := byteMeaning_spec BI byte_total
  run_eq s r _ := by
    obtain ⟨n, s1, hrec⟩ := run_loop_feed r _ s 0#usize (by simp) rfl
    exists n, s1
    refine ⟨hrec.call, hrec.leLen, ?_⟩
    simpa using hrec.fed

end PrefixIntRefines
