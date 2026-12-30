import DhcpEngine.Effect.Client.Encode.Parts
import DhcpEngine.PublicReturns

/-! # The option writer returns even if the next option does not fit -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

set_option autoImplicit false

namespace DhcpReturns

private theorem spill_loop (code : U8) (v : Slice U8) (limit : Usize)
    (out : Slice U8) (pos offset : Usize)
    (inside : limit.val ≤ out.val.length) (fits : pos.val ≤ limit.val) :
    ∃ result, dhcp.Writer.spill_area_loop code v pos limit out offset = ok result ∧
      result.2.1.val ≤ limit.val := by
  rw [dhcp.Writer.spill_area_loop]
  split
  · obtain ⟨room, sub, roomv, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := limit) (y := pos) fits)
    rw [sub, bind_ok]
    split
    · exact ⟨_, rfl, fits⟩
    obtain ⟨cap, hc, cv, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := room) (y := 2#usize) (by scalar_tac))
    obtain ⟨rem, hr, rv, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := v.len) (y := offset) (by scalar_tac))
    let k := if cap < 255#usize then cap else 255#usize
    let n := if rem < k then rem else k
    have ck : (if cap < 255#usize then ok cap else ok 255#usize) = ok k := by
      simp only [k, apply_ite ok]
    have cn : (if rem < k then ok rem else ok k) = ok n := by
      simp only [n, apply_ite ok]
    have kv : k.val = min cap.val 255 := by unfold k; split <;> scalar_tac
    have nv : n.val = min rem.val k.val := by unfold n; split <;> scalar_tac
    obtain ⟨j, add, jv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := offset) (y := n) (by scalar_tac))
    obtain ⟨part, slice, val⟩ := DhcpValues.range_index v offset j (by scalar_tac) (by scalar_tac)
    have len : part.val.length = n.val := by
      rw [val, DhcpValues.slice_length _ _ _ (by scalar_tac)]
      scalar_tac
    obtain ⟨p, bytes, put, facts⟩ := write_tlv_spec out pos code part
      (by scalar_tac) (by scalar_tac)
    have pv : p.val = pos.val + 2 + part.val.length := by grind only
    have len' : bytes.val.length = out.val.length := by grind only
    simp only [hc, bind_ok, hr, bind_ok, ck, bind_ok, cn, bind_ok, add, bind_ok, slice, bind_ok,
      put, uncurry_apply_pair]
    exact spill_loop code v limit bytes p j (by omega) (by scalar_tac)
  · exact ⟨_, rfl, fits⟩
termination_by v.val.length - offset.val
decreasing_by scalar_tac

theorem spill_returns (code : U8) (v : Slice U8) (limit : Usize)
    (out : Slice U8) (pos : Usize) (inside : limit.val ≤ out.val.length)
    (fits : pos.val ≤ limit.val) :
    ∃ result, dhcp.Writer.spill_area code v 0#usize pos limit out = ok result ∧
      result.2.1.val ≤ limit.val := by
  have empty : core.slice.Slice.is_empty v = ok (decide (v.val.length = 0)) := by
    simp [core.slice.Slice.is_empty]
  rw [dhcp.Writer.spill_area, empty, bind_ok]
  split
  · obtain ⟨room, sub, roomv, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := limit) (y := pos) fits)
    rw [sub, bind_ok]
    split
    · have h := DhcpClientEncode.noSlice_val
      obtain ⟨p, bytes, put, facts⟩ := write_tlv_spec out pos code DhcpClientEncode.noSlice
        (by rw [h]; decide) (by rw [h]; scalar_tac)
      have pv : p.val = pos.val + 2 + DhcpClientEncode.noSlice.val.length := by grind only
      unfold DhcpClientEncode.noSlice at put
      simp only [lift, bind_ok, put, uncurry_apply_pair]
      exact ⟨_, rfl, by dsimp only; rw [h] at pv; scalar_tac⟩
    · exact ⟨_, rfl, fits⟩
  · exact spill_loop code v limit out pos 0#usize inside fits

end DhcpReturns
