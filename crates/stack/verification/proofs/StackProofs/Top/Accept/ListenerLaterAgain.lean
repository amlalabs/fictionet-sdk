import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollTcpListenHeld
import TcpLayer.Top.Calls.CantOpen

/-! # A closed socket that could not listen can't listen again

The list of a listener may hold one socket twice. Where its LISTEN was refused the first time,
`StandsWith.listen_refused_leaves`:
every row stays but for its reports, and the row of the socket can't be opened (`TcpTop.CantOpen`). This stays so over the
calls on the other sockets (`TcpTop.CantOpen.later`), and `tcp_listen_refused_again`: the second LISTEN is refused as well.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (CantOpen OpenKeeps RowStands SameButReports TcpRel)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

section

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {ts next : sockets.tcp.TcpSockets TM TE B G C O} {slot : Usize} {handle : sockets.TcpHandle}
  {endpoint : sockets.ListenEndpoint}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem open_passive_again {port bound answer} (cant : CantOpen laws ts.host slot)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts slot port bound = ok (answer, next)) :
    (∃ e, answer = .Err e) ∧ CantOpen laws next.host slot := by
  have clocked {host : fictionet_layer_tcp.Tcp TM B G C O} (cant : CantOpen laws host slot) (clock : U64) :
      CantOpen laws { host with clock } slot := cant.later (.of_row laws (fun counted => ⟨_, counted⟩) rfl) (.of_same rfl)
  obtain ⟨_, _, called, ⟨_, rfl, rest⟩ | ⟨other, -⟩⟩ := StackEffect.tcpSockets_open_passive_ran run
  · obtain ⟨-, rfl⟩ := cant.refused called
    rcases StackEffect.tcpSockets_open_refused_ran rest with ⟨-, rfl, rfl⟩ | ⟨-, _, _, pulled, ends⟩
    · exact ⟨⟨_, rfl⟩, clocked cant _⟩
    · have later := (StackEffect.reports_taken_keep (I := (CantOpen laws · slot))
        (fun held pull => held.later (.of_pull laws pull) (TcpTop.pull_owed_grows laws pull))
        (StackEffect.tcpSockets_pull_reports_taken pulled) (clocked cant _)).1
      rcases ends with ⟨-, rfl, rfl⟩ | ⟨-, _, _, called, rfl, rfl⟩
      · exact ⟨⟨_, rfl⟩, later⟩
      · obtain ⟨⟨_, rfl⟩, rfl⟩ := later.refused called
        exact ⟨⟨_, rfl⟩, clocked later _⟩
  · obtain ⟨⟨_, is⟩, -⟩ := cant.refused called
    exact (other _ is).elim

/-- A row that is CLOSED is not aborted to be asked again. -/
private theorem not_waiting {port bound answer} (closed : ∃ row, TcpLayerTopInv.SlotSome Mem ts.host slot row ∧
      row.incarnation.state = .Closed)
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts slot port bound = ok (answer, next)) :
    answer = .Err .InvalidState ∧ next = ts := by
  obtain ⟨row, there, closed⟩ := closed
  obtain ⟨_, read, ⟨-, is, same⟩ | ⟨waits, -⟩⟩ := StackEffect.tcpSockets_listen_after_time_wait_ran run
  · exact ⟨is, same⟩
  · exact nomatch closed.symm.trans ((tcp_row_state_time_wait there.choose_spec.2.2 read).mp waits)

theorem tcp_listen_refused_again {answer} (cant : CantOpen laws ts.host slot)
    (at_ : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot))
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle endpoint = ok (answer, next)) : ∃ e, answer = .Err e := by
  rcases StackEffect.tcpSockets_listen_ran run with ⟨refused, -⟩ | ⟨_, _, _, _, row, -, -, opened, ends⟩
  · exact refused
  cases Library.ok_inj (at_.symm.trans row)
  obtain ⟨⟨_, rfl⟩, row, there, closed, -⟩ := open_passive_again cant opened
  rcases ends with ⟨_, is, -⟩ | ⟨_, _, _, -, waited, ⟨refused, -⟩ | ⟨_, is, -⟩⟩
  · cases is
  · exact refused
  · cases is.symm.trans (not_waiting ⟨row, there, closed⟩ waited).1

theorem tcp_listen_refused_leaves {config key cookieKey mtu log events given} {nm : fictionet_interface_streams.tcp.TcpName}
    (rel : TcpRel Mem laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (at_ : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok nm.row)) (stands : RowStands Mem ts.host given nm .Closed)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle endpoint = ok (.Err .InvalidState, next)) :
    OpenKeeps Mem ts.host next.host ∧ CantOpen laws next.host nm.row := by
  have keeps : OpenKeeps Mem ts.host next.host := by
    cases listen_err_cases run with
    | refused row _ _ first second =>
      cases Library.ok_inj (at_.symm.trans row)
      obtain ⟨-, row, there, -, -, closed⟩ := tcp_open_passive_left rel stands first
      exact (not_waiting ⟨row, there, closed⟩ second).2 ▸ tcp_open_passive_keeps rel first
  obtain ⟨last, row, there, -, -, closed⟩ := stands.of_keeps keeps
  refine ⟨keeps, row, there, closed, ?_⟩
  rcases (tcp_listen_refused rel at_ stands run).resolve_right fun is => is.1 rfl with ⟨_, -, -, none_⟩ | names | held
  · exact .inl none_.2
  · exact .inr (.inl (last.trans names))
  · obtain ⟨_, there', -, owes, full⟩ := held
    cases TcpLayerTopJoin.SlotSome.unique there there'
    exact .inr (.inr ⟨owes, full⟩)

end

variable {p : PublicProfile} {a : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
  {h : sockets.TcpHandle} {slot : Usize}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem StandsWith.listen_refused_leaves {endpoint : sockets.ListenEndpoint} {next : p.TcpTable}
    (stands : StandsWith codeOffsets s n a m g r) (minted : h.tag ≠ 0#u64)
    (at_ : sockets.tcp.TcpSockets.row_of p.tcp a.sockets.tcp h = ok (.Ok slot))
    (closed : ∀ row, (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.sockets.tcp.host.rows slot =
      ok (some row) → row.incarnation.state = .Closed)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp a.sockets.tcp h endpoint = ok (.Err .InvalidState, next)) :
    (∀ other, SameButReports TcpMem other a.sockets.tcp.host next.host) ∧ CantOpen p.storage.tcpLayer next.host slot := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨row, read, owner⟩ := stands.row_at minted at_
  have there := TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer (TcpTop.rows_counted rel) read
  obtain ⟨keeps, cant⟩ := tcp_listen_refused_leaves (nm := ⟨slot, row.generation⟩) rel at_
    ⟨rfl, row, there, rfl, owner.elim (·.2.owned) (·.2.2), closed row read⟩ run
  exact ⟨fun _ => .of_rel p.storage.tcpLayer keeps.rows fun _ _ => id, cant⟩

end StackAccept
