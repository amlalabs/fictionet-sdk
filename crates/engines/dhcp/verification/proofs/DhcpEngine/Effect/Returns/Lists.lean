import DhcpEngine.Effect.Returns.Copy
import DhcpEngine.Record.Address

/-! # Copying four bytes per address and one span per vendor -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

private theorem address_loop (x : Slice core.net.ip_addr.Ipv4Addr) (v : Slice U8) (a i : Usize)
    (room : a.val + 4 * x.val.length ≤ v.val.length) :
    ∃ w, setup.write_addresses_loop x v a i = ok w ∧ w.val.length = v.val.length := by
  rw [setup.write_addresses_loop]
  split
  · next h =>
    obtain ⟨address, get, -⟩ := Library.ok_of_spec (Slice.index_usize_spec x i (by scalar_tac))
    obtain ⟨offset, mul, ov⟩ := Library.ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    obtain ⟨pos, add, pv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := a) (y := offset) (by scalar_tac))
    obtain ⟨out, run, -, size⟩ := write_returns address.octets.to_slice v pos
      (by simp; scalar_tac)
    obtain ⟨j, inc, jv⟩ := index_next x i h
    simp only [get, DhcpAddress.octets_eq, lift, bind_ok, mul, add, run, uncurry_apply_pair, inc]
    obtain ⟨y, copied, len⟩ := address_loop x out.bytes a j (by omega)
    exact ⟨y, copied, len.trans size⟩
  · exact ⟨_, rfl, rfl⟩
termination_by x.val.length - i.val
decreasing_by scalar_tac

theorem addresses_returns (x : Option (Slice core.net.ip_addr.Ipv4Addr)) (v : Slice U8) (a : Usize)
    (room : a.val + 4 * listBytes x ≤ v.val.length) :
    Copies v (a.val + 4 * listBytes x) (setup.write_addresses x v a) := by
  cases x with
  | none => exact copies_ok rfl rfl
  | some x =>
    change a.val + 4 * x.val.length ≤ v.val.length at room
    obtain ⟨w, run, len⟩ := address_loop x v a 0#usize room
    obtain ⟨k, mul, kv⟩ := Library.ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := x.len) (by scalar_tac))
    obtain ⟨n, add, nv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := a) (y := k) (by scalar_tac))
    simp only [setup.write_addresses, run, bind_ok, mul, add]
    exact copies_ok (nv.trans (congrArg (a.val + ·) kv)) len

private abbrev read := core.convert.AsRefShared (Slice.Insts.CoreConvertAsRefSlice U8)

theorem vendor_loop (xs : Slice (Slice U8)) (rows : Slice server.config.Span)
    (v : Slice U8) (a i : Usize) (count : xs.val.length = rows.val.length)
    (room : a.val + vendorBytes (xs.val.drop i.val) ≤ v.val.length) :
    ∃ out, setup.write_each_loop read xs rows v a i = ok out := by
  rw [setup.write_each_loop]
  split
  · next h =>
    have lt : i.val < xs.val.length := by scalar_tac
    obtain ⟨_, get, rfl⟩ := Library.ok_of_spec (Slice.index_usize_spec xs i lt)
    rw [List.drop_eq_getElem_cons lt] at room
    have bytes (y : Slice U8) (ys : List (Slice U8)) :
        vendorBytes (y :: ys) = y.val.length + vendorBytes ys := by simp [vendorBytes]
    rw [bytes] at room
    obtain ⟨out, run, nv, len⟩ := write_returns xs.val[i.val] v a (by omega)
    obtain ⟨_, put, rfl⟩ := Library.ok_of_spec (Slice.update_spec rows i out.value (by scalar_tac))
    obtain ⟨j, inc, jv⟩ := index_next xs i h
    have access (x : Slice U8) : read.as_ref x = ok x := rfl
    simp only [get, bind_ok, access, run, uncurry_apply_pair, put, inc]
    exact vendor_loop xs (rows.set i out.value) out.bytes out.next j (by simpa) (by rw [jv]; omega)
  · exact ⟨_, rfl⟩
termination_by xs.val.length - i.val
decreasing_by scalar_tac

end DhcpReturns
