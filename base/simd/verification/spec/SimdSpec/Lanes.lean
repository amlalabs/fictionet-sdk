module

public import FictionetSimd
import all Aeneas.Std.Scalar.SaturatingOps
import all FictionetSimd.Groups.plain_add_loop
import all FictionetSimd.Groups.plain_and_loop
import all FictionetSimd.Groups.plain_eq_loop
import all FictionetSimd.Groups.plain_lt_loop
import all FictionetSimd.Groups.plain_or_loop
import all FictionetSimd.Groups.plain_shuffle_loop
import all FictionetSimd.Groups.plain_splat
import all FictionetSimd.Groups.plain_sub_loop
import all FictionetSimd.Groups.plain_subs_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_simd

namespace SimdSpec

/-- A fixed number of eight-bit lanes. -/
abbrev Lanes (n : Nat) := Vector (BitVec 8) n

namespace Lanes

/-- Broadcast one byte to every lane. -/
def splat (n : Nat) (byte : BitVec 8) : Lanes n :=
  Vector.replicate n byte

/-- Lane-wise wrapping addition. -/
def add {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => left[i] + right[i]

/-- Lane-wise wrapping subtraction. -/
def sub {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => left[i] - right[i]

/-- Lane-wise subtraction, saturating at zero. -/
def subs {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => BitVec.ofNat 8 (left[i].toNat - right[i].toNat)

/-- Lane-wise bitwise AND. -/
def and {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => left[i] &&& right[i]

/-- Lane-wise bitwise OR. -/
def or {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => left[i] ||| right[i]

/-- All ones where the bytes are equal, zero otherwise. -/
def eq {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => if left[i] = right[i] then 255#8 else 0#8

/-- All ones where the left byte is smaller in unsigned order, zero otherwise. -/
def lt {n : Nat} (left right : Lanes n) : Lanes n :=
  Vector.ofFn fun i => if left[i] < right[i] then 255#8 else 0#8

/-- Look up the low nibble of each index within its own 16-lane table block. -/
def shuffle {n : Nat} (table index : Lanes n) : Lanes n :=
  Vector.ofFn fun i =>
    table.getD (i.val / 16 * 16 + (index[i] &&& 15#8).toNat) 0#8

end Lanes

/-- The bytes of an Aeneas array as a vector of bits. -/
def lanes {N : Usize} (a : plain.Bytes N) : Lanes N.val :=
  ⟨(a.val.map U8.bv).toArray, by simp⟩

@[simp] theorem getElem_lanes {N : Usize} (a : plain.Bytes N) (i : Nat) (hi : i < N.val) :
    (lanes a)[i] = a[i]!.bv := by
  have ha : i < a.val.length := by simpa only [Array.length_eq] using hi
  rw [Array.getElem!_Nat_eq, getElem!_pos a.val i ha]
  simp [lanes]

/-- An in-bounds vector lookup returns the corresponding Aeneas lane. -/
theorem getD_lanes_of_lt {N : Usize} (a : plain.Bytes N) (i : Nat) (hi : i < N.val)
    (fallback : BitVec 8) : (lanes a).getD i fallback = a[i]!.bv := by
  rw [Vector.getD, _root_.Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
    Vector.getD_getElem?, dite_eq_left hi, getElem_lanes]

private def fillStep {N : Usize}
    (nextStep : Array U8 N → Usize → Result (Array U8 N)) (byte : Nat → U8)
    (out : Array U8 N) (lane : Usize) : Result (Array U8 N) :=
  if lane < N then do
    let next ← out.update lane (byte lane.val)
    let lane' ← lane + 1#usize
    nextStep next lane'
  else ok out

/-- The lane writer preserves the prefix and fills the suffix.
Its termination measure is the number of lanes left to write. -/
private theorem fill_loop_spec {N : Usize}
    (loop : Array U8 N → Usize → Result (Array U8 N)) (byte : Nat → U8)
    (progress : ∀ out lane post, WP.spec (fillStep loop byte out lane) post →
      WP.spec (loop out lane) post)
    (out : Array U8 N) (lane : Usize) (bound : lane.val ≤ N.val) :
    loop out lane ⦃ r => ∀ i, i < N.val →
      r[i]! = if i < lane.val then out[i]! else byte i ⦄ := by
  induction fuelEq : N.val - lane.val using Nat.strong_induction_on generalizing lane out with
  | h fuel ih =>
    apply progress out lane
    rw [fillStep]
    split
    · rename_i active
      have inside : lane.val < N.val := by scalar_tac
      step as ⟨next, hnext⟩
      step as ⟨lane', hlane'⟩
      apply WP.spec_mono (ih (N.val - lane'.val) (by omega) next lane' (by omega) rfl)
      intro r hr i hi
      rw [hr i hi, hnext, hlane']
      by_cases before : i < lane.val
      · have h : i < lane.val + 1 := by omega
        rw [ite_eq_left h, ite_eq_left before, Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      · by_cases current : i = lane.val
        · subst current
          rw [ite_eq_left (by omega), ite_eq_right before,
            Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa [Array.length_eq] using inside⟩]
        · rw [ite_eq_right (by omega), ite_eq_right before]
    · rename_i done
      have at_end : lane.val = N.val := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      rw [ite_eq_left (by omega)]

private theorem array_index_eq {N : Usize} (a : Array U8 N) (i : Usize) (h : i < N) :
    a.index_usize i = ok a[i.val]! := by
  have inside : i.val < a.val.length := by scalar_tac
  simp [Array.index_usize, List.getElem?_eq_getElem inside]

private theorem fill_spec {N : Usize}
    (loop : Array U8 N → Usize → Result (Array U8 N)) (byte : Nat → U8)
    (progress : ∀ out lane post, WP.spec (fillStep loop byte out lane) post →
      WP.spec (loop out lane) post)
    (expected : Lanes N.val)
    (meaning : ∀ i (hi : i < N.val), (byte i).bv = expected[i]) :
    loop (Array.repeat N 0#u8) 0#usize ⦃ r => lanes r = expected ⦄ := by
  apply WP.spec_mono (fill_loop_spec loop byte progress _ _ (by scalar_tac))
  intro r hr
  apply Vector.ext
  intro i hi
  rw [getElem_lanes, hr i hi]
  simpa using meaning i hi

private theorem fill_binary_spec {N : Usize}
    (loop : Array U8 N → Usize → Result (Array U8 N))
    (left right : plain.Bytes N) (op : U8 → U8 → U8)
    (loop_eq : ∀ out lane, loop out lane = if lane < N then do
      let next ← out.update lane (op left[lane.val]! right[lane.val]!)
      let lane' ← lane + 1#usize
      loop next lane'
    else ok out)
    (meaning : BitVec 8 → BitVec 8 → BitVec 8)
    (agrees : ∀ a b, (op a b).bv = meaning a.bv b.bv) :
    loop (Array.repeat N 0#u8) 0#usize ⦃ r =>
      lanes r = Vector.ofFn (fun i => meaning (lanes left)[i] (lanes right)[i]) ⦄ := by
  apply fill_spec loop (fun i => op left[i]! right[i]!)
  · intro out lane post h
    rw [loop_eq out lane]
    exact h
  · intro i hi
    simp [agrees, hi]

private theorem bind_flag {α : Type} (condition : Prop) [Decidable condition]
    (rest : U8 → Result α) :
    Std.bind (if condition then ok 255#u8 else ok 0#u8) rest =
      rest (if condition then 255#u8 else 0#u8) := by
  split <;> simp_all

/-- Rust splat broadcasts the same byte to every lane. -/
@[step] theorem splat_spec (N : Usize) (byte : U8) :
    plain.splat N byte ⦃ r => lanes r = Lanes.splat N.val byte.bv ⦄ := by
  rw [plain.splat, WP.spec_ok]
  apply Vector.ext
  intro i hi
  rw [getElem_lanes, Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_replicate _ hi]
  simp [Lanes.splat]

/-- Rust addition gives the byte-wise wrapping sum. -/
@[step] theorem add_spec {N : Usize} (left right : plain.Bytes N) :
    plain.add left right ⦃ r => lanes r = Lanes.add (lanes left) (lanes right) ⦄ := by
  simp only [plain.add, Std.bind_pure, Lanes.add]
  apply fill_binary_spec (plain.add_loop left right) left right core.num.U8.wrapping_add
    (meaning := (· + ·))
  · intro out lane
    rw [plain.add_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, lift, bind_ok]
    · rfl
  · intros
    simp

/-- Rust subtraction gives the byte-wise wrapping difference. -/
@[step] theorem sub_spec {N : Usize} (left right : plain.Bytes N) :
    plain.sub left right ⦃ r => lanes r = Lanes.sub (lanes left) (lanes right) ⦄ := by
  simp only [plain.sub, Std.bind_pure, Lanes.sub]
  apply fill_binary_spec (plain.sub_loop left right) left right core.num.U8.wrapping_sub
    (meaning := (· - ·))
  · intro out lane
    rw [plain.sub_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, lift, bind_ok]
    · rfl
  · intros
    simp

/-- Rust saturating subtraction clamps negative byte differences at zero. -/
@[step] theorem subs_spec {N : Usize} (left right : plain.Bytes N) :
    plain.subs left right ⦃ r => lanes r = Lanes.subs (lanes left) (lanes right) ⦄ := by
  simp only [plain.subs, Std.bind_pure, Lanes.subs]
  apply fill_binary_spec (plain.subs_loop left right) left right core.num.U8.saturating_sub
    (meaning := fun a b => BitVec.ofNat 8 (a.toNat - b.toNat))
  · intro out lane
    rw [plain.subs_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, lift, bind_ok]
    · rfl
  · intros
    simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, Nat.zero_le, max_eq_right]
    rfl

/-- Rust bitwise AND is lane-wise AND. -/
@[step] theorem and_spec {N : Usize} (left right : plain.Bytes N) :
    plain.and left right ⦃ r => lanes r = Lanes.and (lanes left) (lanes right) ⦄ := by
  simp only [plain.and, Std.bind_pure, Lanes.and]
  apply fill_binary_spec (plain.and_loop left right) left right (· &&& ·)
    (meaning := (· &&& ·))
  · intro out lane
    rw [plain.and_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, lift, bind_ok]
    · rfl
  · intros
    simp

/-- Rust bitwise OR is lane-wise OR. -/
@[step] theorem or_spec {N : Usize} (left right : plain.Bytes N) :
    plain.or left right ⦃ r => lanes r = Lanes.or (lanes left) (lanes right) ⦄ := by
  simp only [plain.or, Std.bind_pure, Lanes.or]
  apply fill_binary_spec (plain.or_loop left right) left right (· ||| ·)
    (meaning := (· ||| ·))
  · intro out lane
    rw [plain.or_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, lift, bind_ok]
    · rfl
  · intros
    simp

/-- Rust equality yields 255 exactly in the equal lanes. -/
@[step] theorem eq_spec {N : Usize} (left right : plain.Bytes N) :
    plain.eq left right ⦃ r => lanes r = Lanes.eq (lanes left) (lanes right) ⦄ := by
  simp only [plain.eq, Std.bind_pure, Lanes.eq]
  apply fill_binary_spec (plain.eq_loop left right) left right (fun a b => if a = b then 255#u8 else 0#u8)
    (meaning := fun a b => if a = b then 255#8 else 0#8)
  · intro out lane
    rw [plain.eq_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, bind_ok, bind_flag]
    · rfl
  · intro a b
    by_cases h : a = b
    · subst b
      simp
    · have h' : a.bv ≠ b.bv := fun e => h ((U8.eq_equiv_bv_eq a b).mpr e)
      simp [h, h']

/-- Rust unsigned comparison yields 255 exactly where the left byte is smaller. -/
@[step] theorem lt_spec {N : Usize} (left right : plain.Bytes N) :
    plain.lt left right ⦃ r => lanes r = Lanes.lt (lanes left) (lanes right) ⦄ := by
  simp only [plain.lt, Std.bind_pure, Lanes.lt]
  apply fill_binary_spec (plain.lt_loop left right) left right (fun a b => if a < b then 255#u8 else 0#u8)
    (meaning := fun a b => if a < b then 255#8 else 0#8)
  · intro out lane
    rw [plain.lt_loop]
    split <;> rename_i h
    · simp only [array_index_eq _ _ h, bind_ok, bind_flag]
    · rfl
  · intro a b
    change (if a < b then 255#u8 else 0#u8).bv = if a < b then 255#8 else 0#8
    split <;> rfl

private theorem shuffle_index_lt {n i : Nat} (width : n % 16 = 0) (hi : i < n)
    (code : BitVec 8) : i / 16 * 16 + (code &&& 15#8).toNat < n := by
  have low : (code &&& 15#8).toNat ≤ 15 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

/-- Rust shuffle selects the low-nibble index in the lane's own table block. -/
@[step] theorem shuffle_spec {N : Usize} (table index : plain.Bytes N) (width : N.val % 16 = 0) :
    plain.shuffle table index ⦃ r => lanes r = Lanes.shuffle (lanes table) (lanes index) ⦄ := by
  rw [plain.shuffle]
  step as ⟨valid, hvalid⟩
  have legal : valid := by simp [hvalid, width]
  rw [(massert_ok _).mpr legal, bind_ok, Std.bind_pure]
  let byte (i : Nat) := table[i / 16 * 16 + (index[i]! &&& 15#u8).val]!
  apply fill_spec (plain.shuffle_loop table index) byte
  · intro out lane post writes
    rw [plain.shuffle_loop]
    by_cases active : lane < N
    · have hi : lane.val < N.val := by scalar_tac
      rw [ite_eq_left active]
      simp only [fillStep, ite_eq_left active] at writes
      step as ⟨block, hblock⟩
      step as ⟨base, hbase⟩
      rw [array_index_eq index lane active, bind_ok]
      simp only [lift, bind_ok]
      have capacity := shuffle_index_lt width hi index[lane.val]!.bv
      have hbase' : base.val = lane.val / 16 * 16 := by scalar_tac
      have hcast : (UScalar.cast .Usize (index[lane.val]! &&& 15#u8)).val =
          (index[lane.val]!.bv &&& 15#8).toNat := by
        rw [U8.cast_Usize_val_eq]
        rfl
      step as ⟨position, hposition⟩
      rw [array_index_eq table position (by scalar_tac), bind_ok]
      have selected : position.val = lane.val / 16 * 16 + (index[lane.val]! &&& 15#u8).val := by
        simp only [hposition, hbase', U8.cast_Usize_val_eq]
      simpa only [byte, selected] using writes
    · rw [ite_eq_right active]
      simpa only [fillStep, ite_eq_right active] using writes
  · intro i hi
    have h := shuffle_index_lt width hi index[i]!.bv
    simp only [Lanes.shuffle, Vector.getElem_ofFn]
    change (byte i).bv = (lanes table).getD (i / 16 * 16 + ((lanes index)[i] &&& 15#8).toNat) 0#8
    rw [getElem_lanes, getD_lanes_of_lt _ _ h]
    rfl

end SimdSpec
