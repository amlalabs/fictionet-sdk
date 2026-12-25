import AddressOctets
import ReceiveBufferProofs.Core

/-! # Reading octets and comparing their big-endian values -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.OctetReads

theorem slice_index_eq (s : Slice U8) (i : Usize) (within : i.val < s.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  simpa only [ReceiveBufferProofs.getD_eq _ _ _ within, getElem!_pos s.val i.val within] using
    ReceiveBufferProofs.slice_ok s i within 0#u8

theorem array_index_eq {n : Usize} (a : Std.Array U8 n) (i : Usize) (within : i.val < n.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have bound : i.val < a.val.length := by rw [a.property]; exact within
  simpa only [ReceiveBufferProofs.getD_eq _ _ _ bound, getElem!_pos a.val i.val bound] using
    ReceiveBufferProofs.index_ok a i within 0#u8

theorem u16_from_be_bytes_inj {a b : Std.Array U8 2#usize}
    (equal : core.num.U16.from_be_bytes a = core.num.U16.from_be_bytes b) : a = b := by
  apply AddressOctets.bytes_eq
  have numbers := congrArg (fun x : U16 => x.bv.toNat) equal
  unfold core.num.U16.from_be_bytes at numbers
  exact numbers

end StackGlue.OctetReads
