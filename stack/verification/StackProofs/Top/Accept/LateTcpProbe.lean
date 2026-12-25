import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.LastMoved
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.Probe

/-! # At rest, a window probe that is late was put off

The arm `TcpLate.probe`, in a stack that stood between two calls and rests at `t`. Data or a FIN has waited behind a zero window
since `since`, and the retransmission timeout after it was over two milliseconds before `t` (RFC 9293 3.8.6.1, SHLD-29). No
ECN-Echo holds the connection (RFC 3168 6.1.2). TCP's wake is then by `t` (`TcpTop.wake_by_probe`), unless the layer below
put the connection off (`TcpTop.PutOff`). That the probe is not early by its interval (`spacedProbe`) is not needed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

theorem late_probe_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ ∃ since,
        HeldSince (entries log) since (fun past => Waits c.agreed past ∧ zeroWindowRegime c.agreed (proj past) = true) ∧
        (since : Rat) + wholeRto tcpEndpointConfig.rto c.agreed (entries log) + 2 ≤ t ∧
        ¬ EcnHeld c.agreed (entries log) t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  refine not_due_at_rest stood rest late fun run named reads now_ took
    ⟨live, since, ⟨k, long, stands, e, at_, by_, some_⟩, over, free⟩ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
  have scale := fun syn others came => (took syn others came).2
  have stood_ := And.intro long fun j low high => (stands j low high).imp_left waits_in_tcp
  have since_ : (e.time : Rat) ≤ since := by exact_mod_cast by_
  rw [wholeRto_eq] at over
  rcases TcpTop.wake_by_probe stood.with_.reached.tcp.1 run reads named now_ live (option := codeOffsets.option)
    (fun _ _ => rfl) scale stood_ at_ (by linarith) fun hold => free (ecnHeld_of_hold hold (by linarith)) with soon | put
  · exact (TcpTop.wake_set_by_probe stood.with_.reached.tcp.1 run (stood.tcp_form_clock rest).2 reads named now_ live
      (option := codeOffsets.option) (fun _ _ => rfl) scale stood_ at_).imp_left fun set_ => ⟨soon, set_⟩
  · exact .inr put

end StackAccept
