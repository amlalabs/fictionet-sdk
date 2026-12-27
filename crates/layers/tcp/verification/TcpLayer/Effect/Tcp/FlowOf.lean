import FictionetLayerTcp.Groups.flow_of
import Library

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false

namespace TcpEffect

/-- The pure result of the translated bucket read. -/
def flowOf (l r : U16) : Usize :=
  let left : U32 := ⟨(UScalar.cast .U32 l).bv.shiftLeft 16⟩
  let ports := left ||| UScalar.cast .U32 r
  let mixed := core.num.U32.wrapping_mul ports 2654435761#u32
  let upper : U32 := ⟨mixed.bv.ushiftRight 24⟩
  UScalar.cast .Usize upper &&& 255#usize

theorem flow_of_eq (l r : U16) : flow_of l r = ok (flowOf l r) := by
  unfold flow_of flowOf
  simp only [lift, bind_ok, HShiftLeft.hShiftLeft, HShiftRight.hShiftRight,
    UScalar.shiftLeft_IScalar, UScalar.shiftRight_IScalar, UScalar.shiftLeft,
    UScalar.shiftRight]
  rw [FLOW_BUCKETS]
  obtain ⟨mask, hmask, hv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := 256#usize) (y := 1#usize) (by decide))
  have hm : mask = 255#usize := UScalar.eq_of_val_eq (by simpa using hv.1)
  rw [hm] at hmask
  simp only [show (16#i32 : I32).val ≥ 0 by decide, show (24#i32 : I32).val ≥ 0 by decide,
    show (16#i32 : I32).toNat < UScalarTy.U32.numBits by decide,
    show (24#i32 : I32).toNat < UScalarTy.U32.numBits by decide, ↓reduceIte, bind_ok,
    hmask]
  rfl

theorem flowOf_lt (l r : U16) : (flowOf l r).val < 256 := by
  unfold flowOf
  rw [UScalar.val_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end TcpEffect
