import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Glue.PollTcpTableRanConnectEntries

/-! # The step law for `listen` and `connect` answering `Ok` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem keepsProgram_listen_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Ok ()) next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := (· = UScalar.cast .Usize handle.row)) (timed := true) p.storage.tcpLayer.rows (fun _ => tcp_row_of_slot) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨-, _, _, once, -, toldIs, runs⟩ := told_
  exact stands.keeps_listening reached named made shown tells clock rfl (.refl g) stands.program.tcpTable (.refl _ _)
    stands.reached.tcpLive minted ran named toldIs once runs

theorem keepsProgram_connect_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : sockets.Endpoint) (from_ : sockets.ListenEndpoint)
    (next : p.TcpTable) (cx' : iface.context.Context)
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx
      remote from_ = ok (.Ok (), next, cx')) :
    KeepsProgram codeOffsets s
      (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Ok ()) next cx' ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := (· = UScalar.cast .Usize handle.row)) (timed := true) p.storage.tcpLayer.rows
    stands.reached.lower.deviceMtu (fun _ => tcp_row_of_slot) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨-, -, -, -, epoch, slot, nm, source, drawn, port, es', pre, post, row, onRow, -, -, -, entries', length, here,
    others, split, first, given, -⟩ := public_tcp_connect_ok_entries p.storage.tcpEntries ran named entries
  obtain rfl := tcp_row_of_slot row
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries
    (set' := (before.withTcp next).sockets) minted row entries entries' length others epoch
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨-, _, _, _, _, once, -, -, toldIs, runs⟩ := told_
  exact stands.keeps_opened reached named made (stands.reached.tcpLive.heldBut_of made made.1.within) made.1.within shown tells clock rfl (.refl g)
    stands.program.tcpTable (.refl _ _) split rfl onRow
    (fun c mem => tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨_, e, is⟩ => ⟨_, e, rfl, is⟩))) given
    (written _ (here old was) rfl) toldIs once runs

#print axioms keepsProgram_listen_ok
#print axioms keepsProgram_connect_ok

end StackAccept
