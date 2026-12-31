import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Reply.Dest
import DhcpEngine.Lemmas.Server.Select.Items
import DhcpEncodeValidate

/-! # `reply::to_hardware`, the one place proofs read it

`to_hardware own request yiaddr`: from `own` to `yiaddr`, port 68, to the
client's hardware address: the first 'hlen' octets of 'chaddr'.

Form: straight-line (one outcome). `to_hardware_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRoute

/-- The effect lemma of `reply::to_hardware`, for an 'hlen' of at most 16. -/
theorem to_hardware_eq (own : U32) (r : server.request.Request) (y : U32)
    (hl : r.header.hlen.val ≤ 16) :
    ∃ a : Array U8 16#usize, server.reply.to_hardware own r y =
        ok { source := DhcpAddress.addr own, destination := DhcpAddress.addr y, port := 68#u16
             link := .Hardware r.header.hlen a } ∧
      a.val.take r.header.hlen.val = r.chaddr.val.take r.header.hlen.val := by
  unfold server.reply.to_hardware
  simp only [DhcpAddress.from_bits_eq, lift, bind_ok]
  have hc : (UScalar.cast .Usize r.header.hlen : Usize).val = r.header.hlen.val := by
    rw [UScalar.cast_val_eq]
    have := DhcpEncode.usize_max_ge_2_32
    apply Nat.mod_eq_of_lt
    have := r.header.hlen.hBounds
    simp only [UScalarTy.numBits] at this ⊢
    have h2 : 2 ^ 8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) (by
      rcases System.Platform.numBits_eq with h | h <;> omega)
    omega
  obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 16#usize 0#u8)
      { «end» := UScalar.cast .Usize r.header.hlen }
          (by change _ ≤ (16#usize).val; rw [hc]; simp; omega))
  obtain ⟨hsval, hslen, hback⟩ := hsv
  dsimp only at hsval hslen
  rw [hs, DhcpServerDraft.bind_ok₂]
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := UScalar.cast .Usize r.header.hlen } r.chaddr.to_slice
      (by change _ ≤ r.chaddr.to_slice.val.length; rw [hc]; simp; omega))
  rw [hs1, bind_ok]
  have hs1val : s1.val = r.chaddr.val.take r.header.hlen.val := by
    rw [hs1v.1]; dsimp only; rw [hc]; simp [List.slice, Array.to_slice]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 :=
    DhcpEncode.copy_from_slice_ok s s1 (by
      rw [hsval, hs1val, hc]; simp [List.slice])
  rw [hcopy, bind_ok]
  refine ⟨back s1, rfl, ?_⟩
  have hb := hback s1
  have hl1 : s1.val.length = r.header.hlen.val := by rw [hs1val]; simp; omega
  rw [hb, DhcpEncode.setSlice_eq_append _ _ _ (by rw [hl1]; simp; omega), List.take_zero,
    List.nil_append, List.take_append_of_le_length (by rw [hl1]), hs1val, List.take_take,
    Nat.min_self]

end DhcpServerRoute
