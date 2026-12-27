import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.NothingLateEnd
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.InTime
import TcpLayer.Top.Wake.UserTimeout

/-! # At rest, no connection should be over

The arm `Late.ended` (`not_should_end_at_rest`), by the three arms of `ShouldEnd`, in a stack that stood between two calls:

* TIME-WAIT over at `t` (RFC 9293 3.6.1): not while the stack rests at `t`
  (`time_wait_not_over_at_rest`, from TCP's `wake_by_time_wait` and `log_by_clock`);
* not the first to close, its FIN acknowledged and the peer's here: no connection that has not ended is
  so (`not_last_ack_waits`, from TCP's `last_ack_ends`);
* the user timeout over two milliseconds before `t` (RFC 9293 3.10.8): not while the stack rests at `t`
  (`user_timeout_not_over_at_rest`, from TCP's `wake_by_user_timeout`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}

/-- At rest at `t`, TIME-WAIT of no connection is over two milliseconds before `t`. -/
theorem time_wait_not_over_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ timeWait c.agreed (proj (entries log)) = true ∧
        twAnchor c.agreed (proj (entries log)) + 2 * mslMs + 2 ≤ t) : False := by
  refine not_due_at_rest stood rest late fun {_ _ c log} run named reads now_ _ ⟨live, waits, over⟩ => .inl ?_
  have bound := TcpTop.wake_by_time_wait stood.with_.reached.tcp.1 run reads named now_ live waits
  have anchor : twAnchor c.agreed (proj (entries log)) ≤ state.sockets.tcp.host.clock.val :=
    (TcpTop.log_by_clock stood.with_.reached.tcp.1 reads named now_).2.2.2
  have clock := stood.tcp_clock
  have early := stood.clock_early
  have msl : mslMs = 120000 := rfl
  omega

/-- No connection that has not ended was not the first to close, has its FIN acknowledged and has the
peer's. -/
theorem not_last_ack_waits (reached : PublicReached p state m) (holds : HoldsSettings s m) (records : RecordsOf n m r) :
    ¬ ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ activeClose c.agreed (proj (entries log)) = false ∧
        ourFinAcked c.agreed (proj (entries log)) = true ∧ (peerFinSeq c.agreed (proj (entries log))).isSome := by
  rintro ⟨cs, c, log, named, reads, now_, -, live, passive, acked, peer⟩
  obtain ⟨named, reads, now_⟩ := reads_at_model holds records named reads now_
  have none := TcpTop.last_ack_ends reached.tcp.1 reads named now_ live passive peer
  rw [none] at acked
  cases acked

/-- At rest at `t`, the user timeout of no connection is over two milliseconds before `t`. -/
theorem user_timeout_not_over_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (late : ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ userTimeoutExpiredAt c.agreed (entries log) (t - 2) = true) :
    False := by
  refine not_due_at_rest stood rest late fun run named reads now_ took ⟨live, over⟩ => .inl ?_
  obtain ⟨clock, early⟩ := stood.tcp_form_clock rest
  have scale := fun syn others came => (took syn others came).2
  exact ⟨(TcpTop.wake_by_user_timeout stood.with_.reached.tcp.1 run reads named now_ live
      (option := codeOffsets.option) (fun _ _ => rfl) scale over).trans (max_le clock (Nat.sub_le t 2)),
    TcpTop.wake_set_by_user_timeout stood.with_.reached.tcp.1 run early reads named now_ live
      (option := codeOffsets.option) (fun _ _ => rfl) scale over⟩

theorem not_should_end_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) :
    ¬ ConnectionNow codeOffsets s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ ShouldEnd c (entries log) t := by
  rintro ⟨cs, c, log, named, reads, now_, took, live, over | closed | over⟩
  · exact time_wait_not_over_at_rest stood rest ⟨cs, c, log, named, reads, now_, took, live, over⟩
  · exact not_last_ack_waits stood.with_.reached stood.with_.holds stood.with_.records
      ⟨cs, c, log, named, reads, now_, took, live, closed⟩
  · exact user_timeout_not_over_at_rest stood rest ⟨cs, c, log, named, reads, now_, took, live, over⟩

end StackAccept
