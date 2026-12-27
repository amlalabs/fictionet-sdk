import FictionetEngineDhcp
import DhcpEncodeBase

/-! # `request::chaddr`, the one place proofs read it

`chaddr payload`: the 16 octets of 'chaddr' (`dhcp::chaddr`), copied into
an array.

Form: straight-line (one outcome). `chaddr_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The effect lemma of `request::chaddr`. -/
theorem chaddr_eq (payload s : Slice U8) (hs : dhcp.chaddr payload = ok s)
    (hl : s.val.length = 16) :
    ∃ a, server.request.chaddr payload = ok a ∧ a.val = s.val := by
  unfold server.request.chaddr
  have hlen : (Array.to_slice (Array.repeat 16#usize 0#u8)).val.length = s.val.length := by
    have h16 : (Array.to_slice (Array.repeat 16#usize 0#u8)).val.length = (16#usize).val := by
      simp [Array.to_slice]
    rw [h16, hl]
    rfl
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry, hs,
    DhcpEncode.copy_from_slice_ok (Array.to_slice (Array.repeat 16#usize 0#u8)) s hlen]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val _ _ (by rw [hl]; rfl)]

end DhcpServerReq
