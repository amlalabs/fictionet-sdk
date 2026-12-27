import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollReturnsTcpTable
import TcpLayer.Top.Calls.Sizes

/-! # The buffer sizes the TCP sockets tell are those TCP was made with

The socket set takes no other sizes when it is made, and no public call writes them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A new network tells the buffer sizes of its TCP configuration. -/
theorem PublicNetStart.tcp_sizes {state : p.State} (start : PublicNetStart p state) :
    state.sockets.tcp.receive_bytes = start.tcpCfg.receive_bytes ∧
      state.sockets.tcp.send_bytes = start.tcpCfg.send_bytes := by
  have told := (socket_set_new_fields start.socketsNew).tcpTold
  rw [TcpTop.installs_buffer_sizes start.installed, TcpTop.new_buffer_sizes start.tcpNew] at told
  injection Library.ok_inj told with receive send
  exact ⟨receive.symm, send.symm⟩

/-- The sockets tell the buffer sizes they told before. -/
structure TcpSizesKept (before after : p.TcpTable) : Prop where
  receive : after.receive_bytes = before.receive_bytes
  send : after.send_bytes = before.send_bytes

private theorem tcpSizesKept_frame (before : p.TcpTable) : TcpSettingsFrame p.tcp (TcpSizesKept before) where
  same kept same := ⟨same.receive.trans kept.receive, same.send.trans kept.send⟩
  forgot _ kept := ⟨kept.receive, kept.send⟩
  written kept _ _ := ⟨kept.receive, kept.send⟩

private theorem tcpSizesKept_set (before : p.TcpTable) : TcpSettingsSet p.tcp (TcpSizesKept before) := by
  intro table after handle options answer run kept
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact kept
  | Ok slot =>
    obtain ⟨⟨_, invalid⟩, _, run⟩ := Library.bind_ok_inv run
    cases invalid with
    | true => cases (Library.ok_pair_inj run).2; exact kept
    | false =>
      iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨socketName, _, run⟩ := Library.bind_ok_inv run
      cases socketName with
      | none => cases (Library.ok_pair_inj run).2; exact ⟨kept.receive, kept.send⟩
      | some _ =>
        obtain ⟨_, gave, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        have same := tcp_give_changed_keeps_entries gave
        exact ⟨same.receive.trans kept.receive, same.send.trans kept.send⟩

/-- No public call changes them. -/
theorem PublicCall.tcp_sizes_kept {before after : p.State} (call : PublicCall p before after) :
    TcpSizesKept before.sockets.tcp after.sockets.tcp :=
  (tcpSizesKept_frame _).step (tcpSizesKept_set _) call.socket_step ⟨rfl, rfl⟩

#print axioms PublicNetStart.tcp_sizes
#print axioms PublicCall.tcp_sizes_kept

end StackGlue.Poll
