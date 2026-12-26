import Mathlib.Tactic.IntervalCases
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

/-- The three numbers of an Ethernet header, read octet by octet: IPv4 (`a`, `b`), sent to `own`. -/
theorem own_ipv4_octets {dest own : List U8} {a b : U8}
    (kind : core.num.U16.from_be_bytes (Array.make 2#usize [a, b]) = 2048#u16)
    (first : core.num.U32.from_be_bytes (Array.make 4#usize [dest[0]!, dest[1]!, dest[2]!, dest[3]!]) =
      core.num.U32.from_be_bytes (Array.make 4#usize [own[0]!, own[1]!, own[2]!, own[3]!]))
    (last : core.num.U16.from_be_bytes (Array.make 2#usize [dest[4]!, dest[5]!]) =
      core.num.U16.from_be_bytes (Array.make 2#usize [own[4]!, own[5]!])) :
    (∀ i < 6, dest[i]! = own[i]!) ∧ a = 8#u8 ∧ b = 0#u8 := by
  have ipv4 : core.num.U16.from_be_bytes (Array.make 2#usize [8#u8, 0#u8]) = 2048#u16 := by decide
  have kind := congrArg Array.val (u16_from_be_bytes_inj (kind.trans ipv4.symm))
  have first := congrArg Array.val (AddressOctets.u32_from_be_bytes_inj _ _ first)
  have last := congrArg Array.val (u16_from_be_bytes_inj last)
  simp only [Array.make_val, List.cons.injEq, and_true] at kind first last
  refine ⟨fun i small => ?_, kind⟩
  interval_cases i
  exacts [first.1, first.2.1, first.2.2.1, first.2.2.2, last.1, last.2]

end StackGlue.OctetReads
