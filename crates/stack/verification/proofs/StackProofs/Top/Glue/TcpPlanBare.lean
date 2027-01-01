import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Top.Glue.TcpUnitRequest

/-! # A segment that TCP and IP planned has no IP options -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {T B G C O : Type}
  {mem : fictionet_layer_tcp.memory.Memory T B G C O} {s s' : stackOn! lm im}
  {host host' : fictionet_layer_tcp.Tcp T B G C O}

theorem tcp_ip_plan_bare {step : tx.TcpIpStep}
    (run : tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (step, s', host')) {plan : tx.IpPlan}
    (is : step = .Emit plan ∨ step = .Local plan) : plan.request.options.len = 0#u8 := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | emit offered | inside offered => rcases is with is | is <;> cases is; exact (tcp_unit_request offered).2.2
  | idle | later | never => rcases is with is | is <;> cases is

theorem tcp_eth_plan_bare {step : tx.TcpEthStep}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, s', host')) :
    (∀ plan, step = .Emit plan → plan.ip_request.options.len = 0#u8) ∧
      ∀ plan, step = .Local plan → plan.request.options.len = 0#u8 := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | emit offered => exact ⟨fun _ is => by cases is; exact (tcp_unit_request offered).2.2, nofun⟩
  | inside offered => exact ⟨nofun, fun _ is => by cases is; exact (tcp_unit_request offered).2.2⟩
  | idle | unresolved | refused | later | never => exact ⟨nofun, nofun⟩

end StackGlue.Poll
