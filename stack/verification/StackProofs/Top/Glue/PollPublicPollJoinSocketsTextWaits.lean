import StackProofs.Top.Glue.PollPublicPollJoinSocketsSweep
import TcpLayer.Top.Calls.HeldTextWaits
import TcpLayer.Top.Wake.HeldText

/-! # The wait of the text TCP holds back when the device is full

The call hands TCP nothing and TCP answers nothing: its log goes on at the clock of the stack, and the history stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem public_text_waits_law (p : PublicProfile) : PublicTextWaitsLaw p := by
  intro before host run m at_ synced
  have live := at_.tcpLive synced
  obtain ⟨_, _, ran, -, after, timed, onTime⟩ := TcpTop.held_text_waits_step live.1 before.ifaceState.stack.last_now
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  obtain ⟨_, _, top, _⟩ := id after
  exact (at_.tcpStep (next := { before.sockets.tcp with host }) top.clock_inv.device_mtu_eq (items := []) nofun nofun
    ⟨by rwa [List.append_nil], by rw [List.append_nil]; exact live.2.append_log⟩
    ((Stamped.refl _ _).grow timed onTime) (·.resolve_right nofun) (.of_entries rfl)
    (.of_synced synced top.clock_inv.device_mtu_eq ((TcpTop.TextStood.of_call
      (fun _ timed => timed.of_held_text_waits p.storage.tcpLayer run) fun _ _ from_ =>
      from_.of_held_text_waits p.storage.tcpLayer run).later _))).weaken (fun _ h => h)
    fun _ base _ h => ⟨by unfold PublicSynced; rw [base]; exact ⟨top.clock_inv.device_mtu_eq, synced.2⟩, h.2.1⟩

#print axioms public_text_waits_law

end StackGlue.Poll
