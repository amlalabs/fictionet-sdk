import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsTcpUnopened

/-! # The step law for `listen` and `connect`, whatever they answer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

private theorem keepsProgram_listen_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Ok ()) next ran) := by
  rw [StackEffect.tcp_view_listen] at ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := (· = UScalar.cast .Usize handle.row)) p.storage.tcpLayer.rows (fun _ => tcp_row_of_slot) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨-, _, _, once, -, toldIs, runs⟩ := told_
  exact stands.keeps_listening reached (by exact named) made.grew shown tells clock rfl (.refl g) stands.program.tcpTable (.refl _ _)
    stands.tableFrom minted (early := []) rfl (List.forall_mem_nil _) (.refl (opens := fun _ => True) _) ran named toldIs once runs

private theorem keepsProgram_connect_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint)
    (next : p.TcpTable) (cx' : p.Iface)
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState
      remote from_ = ok (.Ok (), next, cx')) :
    KeepsProgram codeOffsets s
      (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Ok ()) next cx' ran) := by
  rw [StackEffect.tcp_view_connect] at ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := (· = UScalar.cast .Usize handle.row)) p.storage.tcpLayer.rows
    stands.reached.lower.deviceMtu (fun _ => tcp_row_of_slot) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨-, -, -, -, epoch, slot, nm, source, drawn, port, es', pre, post, row, onRow, -, -, -, entries', length, here,
    others, split, first, given, -⟩ := public_tcp_connect_ok_entries p.storage.tcpEntries ran named entries
  obtain rfl := tcp_row_of_slot row
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries
    (set' := (before.withTcp next).sockets) minted row entries entries' length others epoch
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨-, _, _, _, _, once, -, -, -, -, toldIs, runs⟩ := told_
  exact stands.keeps_opened (listens := none) reached (by exact named) made.grew stands.tableFrom made made.1.within shown tells clock rfl (.refl g)
    stands.program.tcpTable (.refl _ _) split rfl onRow
    (fun c mem => TcpUnopened.onRow <| tcpUnopened_iff.mpr <|
      (first c mem).imp_right (.imp_left fun ⟨_, e, is⟩ => ⟨_, e, rfl, is⟩)) given
    (written _ (here old was) rfl) toldIs once runs

private theorem keepsProgram_listen_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (e : sockets.tcp.ListenError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (.Err e, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Err e) next ran) := by
  rw [StackEffect.tcp_view_listen] at ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨_, _, entries, left, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries ran named
  have told_ := tells.1
  rw [shown.said] at told_
  exact stands.keeps_unopened reached (by exact named) made shown tells clock told_.2.2 rfl entries left fun c mem =>
    (unopened c mem).imp fun _ => And.right

private theorem keepsProgram_connect_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint) (e : sockets.tcp.ConnectError)
    (next : p.TcpTable) (cx' : p.Iface)
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState
      remote from_ = ok (.Err e, next, cx')) :
    KeepsProgram codeOffsets s
      (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Err e) next cx' ran) := by
  rw [StackEffect.tcp_view_connect] at ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows stands.reached.lower.deviceMtu
    (fun _ _ => trivial) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨_, _, entries, left, unopened⟩ := public_tcp_connect_err_calls p.storage.tcpEntries ran named
  have told_ := tells.1
  rw [shown.said] at told_
  exact stands.keeps_unopened reached (by exact named) made shown tells clock told_.2.1 rfl entries left fun c mem =>
    (unopened c mem).imp fun _ => And.right

/-- `listen`, whatever it answers. -/
theorem keepsProgram_listen (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (answer : core.result.Result Unit sockets.tcp.ListenError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.listen (p := p) (before := before) handle minted endpoint answer next ran) := by
  rw [StackEffect.tcp_view_listen] at ran
  cases answer with
  | Ok _ => exact keepsProgram_listen_ok handle minted endpoint next (StackEffect.tcp_view_listen _ ▸ ran)
  | Err e => exact keepsProgram_listen_refused handle minted endpoint e next (StackEffect.tcp_view_listen _ ▸ ran)

/-- `connect`, whatever it answers. -/
theorem keepsProgram_connect (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.tcp.ConnectError) (next : p.TcpTable) (cx' : p.Iface)
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState
      remote from_ = ok (answer, next, cx')) :
    KeepsProgram codeOffsets s
      (PublicCall.connect (p := p) (before := before) handle minted remote from_ answer next cx' ran) := by
  rw [StackEffect.tcp_view_connect] at ran
  cases answer with
  | Ok _ => exact keepsProgram_connect_ok handle minted remote from_ next cx' (StackEffect.tcp_view_connect _ ▸ ran)
  | Err e =>
    exact keepsProgram_connect_refused handle minted remote from_ e next cx' (StackEffect.tcp_view_connect _ ▸ ran)

#print axioms keepsProgram_listen
#print axioms keepsProgram_connect

end StackAccept
