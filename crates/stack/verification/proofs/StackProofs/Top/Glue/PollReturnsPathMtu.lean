import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollReturnsIp

/-! # `path_mtu` returns

The path MTU of a destination is IP's payload limit for it and its header. The limit is at most
65,535 octets, so the sum fits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

theorem path_mtu_returns {R MB : Usize} {s : stackOn! lm R MB} (reads : IpTablesRead s.ip) (remote : addresses.Address) :
    ∃ mtu, Stack.path_mtu lm.mem s remote = ok mtu := by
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
    obtain ⟨entries, view⟩ := reads.paths4
    obtain ⟨r, run, _⟩ := IpLayerPmtu.payload_max4_native (StackEffect.Tx.ipMem R MB) s.ip.host entries view
      (core.num.U32.from_be_bytes d)
    have le := IpLayerPmtu.payload_max4_le run
    have pay := reads.payload4
    have mtuLe := reads.bounds.mtuLe
    obtain ⟨sum, add, _⟩ := Library.ok_of_spec (U32.add_spec (x := r) (y := UScalar.cast .U32 fictionet_layer_ip.v4.HEADER)
      (by rw [h4]; scalar_tac))
    simp only [lift, Std.bind_ok]
    erw [run, Std.bind_ok]
    exact ⟨sum, add⟩
  | V6 d =>
    obtain ⟨entries, view⟩ := reads.paths6
    obtain ⟨r, run, value⟩ := IpLayerPmtu.payload_max6_native (StackEffect.Tx.ipMem R MB) s.ip.host entries view
      (core.num.U128.from_be_bytes d)
    have le : r.val ≤ 65535 := by
      have := reads.payload6
      rw [value]
      split <;> omega
    obtain ⟨sum, add, _⟩ := Library.ok_of_spec (U32.add_spec (x := r) (y := UScalar.cast .U32 fictionet_layer_ip.v6.HEADER)
      (by rw [h6]; scalar_tac))
    simp only [lift, Std.bind_ok]
    erw [run, Std.bind_ok]
    exact ⟨sum, add⟩

#print axioms path_mtu_returns

end StackGlue.Poll
