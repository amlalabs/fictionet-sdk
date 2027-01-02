import StackProofs.Top.Glue.PollReturnsIp

/-! # `path_mtu` returns

The path MTU of a destination is IP's payload limit for it and its header. The limit is at most
65,535 octets, so the sum fits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

theorem path_mtu_returns {im : IpMemory} {s : stackOn! lm im} (reads : IpTablesRead s.ip) (remote : addresses.Address) :
    ∃ mtu, Stack.path_mtu lm.mem im.mem s remote = ok mtu := by
  have h4 : (UScalar.cast .U32 fictionet_layer_ip.v4.HEADER).val = 20 := by
    rw [UScalar.cast_val_eq]
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
    rfl
  have h6 : (UScalar.cast .U32 fictionet_layer_ip.v6.HEADER).val = 40 := by
    rw [UScalar.cast_val_eq]
    unfold fictionet_layer_ip.v6.HEADER fictionet_proto_ip.ipv6.HEADER
    rfl
  unfold Stack.path_mtu
  cases remote with
  | V4 d =>
    obtain ⟨r, run, le⟩ := reads.path4 (core.num.U32.from_be_bytes d)
    obtain ⟨sum, add, _⟩ := Library.ok_of_spec (U32.add_spec (x := r) (y := UScalar.cast .U32 fictionet_layer_ip.v4.HEADER)
      (by rw [h4]; scalar_tac))
    simp only [lift, Std.bind_ok]
    erw [run, Std.bind_ok]
    exact ⟨sum, add⟩
  | V6 d =>
    obtain ⟨r, run, le⟩ := reads.path6 (core.num.U128.from_be_bytes d)
    obtain ⟨sum, add, _⟩ := Library.ok_of_spec (U32.add_spec (x := r) (y := UScalar.cast .U32 fictionet_layer_ip.v6.HEADER)
      (by rw [h6]; scalar_tac))
    simp only [lift, Std.bind_ok]
    erw [run, Std.bind_ok]
    exact ⟨sum, add⟩

#print axioms path_mtu_returns

end StackGlue.Poll
