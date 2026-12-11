import IpLayer.Effect.New
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import StackProofs.Effect.Stack.New

/-! # Initial IP configuration and field readback -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetTopCore

/-- Initial IP configuration after applying the device capability. -/
def stackIpConfig (mtu : Usize) (loopback : Bool) : fictionet_layer_ip.Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := mtu
    path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS)
    reassembly_timeout_ms := 60000#u64
    any_ip := false, loopback }

theorem ip_new_initial_fields {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits}
    (mtu : Usize) (ip : StackEffect.StackIp R MB)
    (hnew : fictionet_layer_ip.Ip.new (StackEffect.stackMem R MB) (stackIpConfig mtu false) limits (StackEffect.stackIpArenas R MB) =
      ok (some ip)) :
    ip.host.v4_len = 0#usize ∧
    ip.host.v6_len = 0#usize ∧
    ip.host.config = stackIpConfig mtu false ∧
    ip.host.icmp.len = 0#usize ∧
    ip.host.routes4_len = 0#usize ∧ ip.host.routes6_len = 0#usize ∧
    ip.host.last4 = (0#u32, none) ∧ ip.host.last4_until = core.num.U64.MAX ∧
    ip.host.last6 = (0#u128, 0#u128, none) ∧ ip.host.last6_until = core.num.U64.MAX := by
  cases (IpEffect.ip_new_effect (StackEffect.stackMem R MB) _ _ _ _).mp hnew with
  | created _ _ _ icmpNew hostNew _ hostEq _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (StackEffect.stackMem R MB) _ _ _ _ _ _ _ _).mp hostNew
    obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect (StackEffect.stackMem R MB) _ _ _ _).mp icmpNew
    rw [hostEq, host.outEq]
    simp [IpEffect.hostNewState, owed.lenEq]

end NetTopCore
