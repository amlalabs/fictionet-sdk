import TcpLayer.Top.Wake.RowWakes
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.LastMoved
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.Probe

/-! # At rest, a window probe that is late was put off

The arm `TcpLate.probe`, in a stack that stood between two calls and rests at `t`. Data or a FIN has waited behind a zero
window since `since`, and the retransmission timeout after it was over two milliseconds before `t` (RFC 9293 3.8.6.1,
SHLD-29). No ECN-Echo holds the connection (RFC 3168 6.1.2), and R2 has not stopped the probes (RFC 9293 3.8.3 (c)). TCP's
wake is then by `t` (`TcpTop.wake_by_probe`), unless the layer below put the connection off (`TcpTop.PutOff`). After a
probe the next one is late only once its interval is over, too (`spacedProbe`, SHLD-30). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

/-- The time of the next probe is the same in the text and in TCP's Top. -/
private theorem spacedProbe_eq (a : Agreed) (log : TcpEntries) :
    spacedProbe a log = TcpLayerRtoWhole.spacedProbe tcpEndpointConfig.rto a log := by
  have sent : probesSent a log = TcpLayerRtoWhole.probesSent a log := by
    unfold probesSent TcpLayerRtoWhole.probesSent
    congr 2
    funext ⟨_, e⟩
    cases e <;> rfl
  unfold spacedProbe TcpLayerRtoWhole.spacedProbe
  rw [sent, wholeRto_eq]
  rcases TcpLayerRtoWhole.probesSent a log with _ | ⟨_, _ | _⟩ <;> rfl

/-- What R2 stopped in TCP's Top it stopped in the text, whose excuse lasts two milliseconds longer. -/
private theorem stopped_in_text {a : Agreed} {log : TcpEntries} {now : Nat}
    (stopped : TcpTop.ProbeStoppedByR2 a log now) : ProbeStoppedByR2 a log now := by
  obtain ⟨unanswered, reached, i, at_, expired, before, soon⟩ := stopped
  refine ⟨unanswered, reached, i, at_, expired, before, ?_⟩
  rw [wholeRto_eq]
  linarith

theorem late_probe_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ ∃ since,
        HeldSince (entries log) since (fun past => Waits c.agreed past ∧ zeroWindowRegime c.agreed (proj past) = true) ∧
        (since : Rat) + wholeRto tcpEndpointConfig.rto c.agreed (entries log) + 2 ≤ t ∧
        spacedProbe c.agreed (entries log) + 2 ≤ t ∧
        ¬ ProbeStoppedByR2 c.agreed (entries log) t ∧
        ¬ EcnHeld c.agreed (entries log) t) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  refine not_due_at_rest stood rest late fun run named reads now_ took
    ⟨live, since, ⟨k, long, stands, e, at_, by_, some_⟩, over, spaced, may, free⟩ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
  have scale := fun syn others came => (took syn others came).2
  have stood_ := And.intro long fun j low high => (stands j low high).imp_left waits_in_tcp
  have since_ : (e.time : Rat) ≤ since := by exact_mod_cast by_
  rw [wholeRto_eq] at over
  rw [spacedProbe_eq] at spaced
  obtain ⟨passed, early⟩ := stood.tcp_form_clock rest
  rcases TcpTop.wake_by_probe stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 run) early reads named now_ live (option := codeOffsets.option)
    (fun _ _ => rfl) scale stood_ at_ (by linarith) (by linarith) passed
    (fun stopped => may (stopped_in_text stopped)) fun hold => free (ecnHeld_of_hold hold (by linarith)) with soon | put
  · exact (TcpTop.wake_set_by_probe stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 run) early reads named now_ live
      (option := codeOffsets.option) (fun _ _ => rfl) scale stood_ at_).imp_left fun set_ => ⟨soon, set_⟩
  · exact .inr put

end StackAccept
