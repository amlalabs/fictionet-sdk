import StackProofs.Lemmas.Answered
import TcpLayer.Top.Calls.LeftAlone

/-! # TCP tells IP's refusal of a segment from all else

An event of TCP's rules that takes a refusal is one of the segment it hands down, and of no other. -/

open Aeneas Aeneas.Std Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

private theorem host_not_refusal {Message : Type} (b : HostForm.Below Message) :
    StackAccept.isRefusal (hostBelowToCalls b) = false := by
  unfold hostBelowToCalls; split <;> rfl

theorem tcp_refuses_alone {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} :
    StackAccept.RefusesAlone (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      StackAccept.isRefusal where
  never done why := by
    change StackAccept.isRefusal (tcpRefusalOf why).below = true
    cases tcpRefusalOf why <;> rfl
  record done b := by rcases b with (_ | _) | _ <;> rfl
  deferred t := nofun
  failed t b is := by cases is; rfl
  waiting t b is := by cases is; rfl
  one step took := by
    cases step with
    | base e =>
      change (CallsEv.below e).any StackAccept.isRefusal = true at took
      change e.down.length = 1
      cases e with
      | host e =>
        obtain ⟨b, here, is⟩ := List.any_eq_true.mp took
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp here
        simp [host_not_refusal] at is
      | _ => simp_all [CallsEv.below, CallsEv.down, StackAccept.isRefusal]
    | _ => cases took

#print axioms tcp_refuses_alone

end StackGlue.Poll
