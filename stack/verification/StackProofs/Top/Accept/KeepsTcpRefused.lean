import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsLedger
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The step law for the TCP calls the socket set refused

`KeepsProgram` for `remove_tcp`, `release_tcp`, `abort` and `set_options` of a TCP socket, each for the
call that answered `Err`: the code made no host call (`PublicCall.TcpCallsOf []`), so the step of the
model saw nothing, the state is the one before, and the ledger stays.

The same calls answering `Ok` are NOT here. Not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem keepsProgram_removeTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.removeTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨refused, rfl⟩ := socketSet_remove_tcp_invalid_handle_iff.mp ran
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call (by
    simp [PublicCall.TcpCallsOf, tcpRemoveTcpCalls, refused, core.result.Result.Insts.CoreOpsTry.branch])
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  have same : g = told := told_.2.2.symm
  subst same
  have t : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  subst t
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

theorem keepsProgram_releaseTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨refused, rfl⟩ := socketSet_release_tcp_invalid_handle_readback ran
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call (by
    simp [PublicCall.TcpCallsOf, tcpReleaseTcpCalls, refused, core.result.Result.Insts.CoreOpsTry.branch])
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  have same : g = told := told_.2.2.symm
  subst same
  have t : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  subst t
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

theorem keepsProgram_abortTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next)) :
    KeepsProgram o s (PublicCall.abortTcp (p := p) (before := before) handle minted (.Err e) next ran) := by
  obtain ⟨refused, rfl⟩ := tcpSockets_abort_err_spec ran
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call (by
    simp [PublicCall.TcpCallsOf, tcpAbortCalls, refused, core.result.Result.Insts.CoreOpsTry.branch])
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  have same : g = told := told_.2.2.symm
  subst same
  have t : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  subst t
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

theorem keepsProgram_setTcpOptions_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.tcp.TcpOptions) (e : sockets.tcp.OptionsError) (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (.Err e, next)) :
    KeepsProgram o s
      (PublicCall.setTcpOptions (p := p) (before := before) handle minted options (.Err e) next ran) := by
  have why := tcpSockets_set_options_err_spec ran
  obtain rfl := tcpSockets_set_options_err_eq ran
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_no_call (by
    rcases why with ⟨-, refused⟩ | ⟨-, zero⟩
    · simp [PublicCall.TcpCallsOf, tcpSetOptionsCalls, refused]
    · rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, entry, at_⟩
      · simp [PublicCall.TcpCallsOf, tcpSetOptionsCalls, refused]
      · simp [PublicCall.TcpCallsOf, tcpSetOptionsCalls, at_.selected, zero])
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  have same : g = told := told_.2.1.symm
  subst same
  have t : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  subst t
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

#print axioms keepsProgram_removeTcp_refused
#print axioms keepsProgram_releaseTcp_refused
#print axioms keepsProgram_abortTcp_refused
#print axioms keepsProgram_setTcpOptions_refused

end StackAccept
