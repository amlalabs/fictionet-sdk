import StackProofs.Top.Accept.TcpOpened
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Glue.PollTcpListenHeld
import TcpLayer.Top.Calls.StillOpen

/-! # What a refused open of a handle leaves on record

* `StandsWith.around_of_refused`: its calls, for `listen`, `connect` and `accept`.
* `StandsWith.listen_refused`: why the host refused the passive OPEN of `listen` (RFC 9293 3.10.1). No name is left; or
  the reset of the last connection has no place; or the socket has a connection that is not over. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r : Records} {handle : sockets.TcpHandle} {calls : List (TcpSettleCall × TcpSettleAnswer)}

/-- A refused open made OPENs that were refused, and an ABORT of the connection the handle had. -/
theorem StandsWith.around_of_refused {opens aborts : Usize → Prop} {next : p.TcpTable}
    (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls next)
    (unopened : ∀ c ∈ calls, ∃ slot, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot) ∧
      TcpUnopened (opensCall · = true) slot (aborts slot) c) :
    ∀ c ∈ userCalls (tcpHostEvents calls), AroundOpen (g.nm handle) none c := by
  cases calls with
  | nil => exact List.forall_mem_nil _
  | cons first rest =>
    obtain ⟨slot, row, -⟩ := unopened first (.head _)
    have here : ∀ c ∈ first :: rest, TcpUnopened (opensCall · = true) slot (aborts slot) c := fun c mem => by
      obtain ⟨_, again, is⟩ := unopened c mem
      cases Library.ok_inj (row.symm.trans again)
      exact is
    exact around_of_unopened here fun number taken => stands.program.tcpTable.abort_taken stands.reached.tcpLive
      stands.table.named minted row rfl (post := []) ((List.append_nil (first :: rest)).symm ▸ made)
      (fun c mem => (here c mem).numbers) taken

theorem StandsWith.listen_refused {endpoint : sockets.ListenEndpoint} {next : p.TcpTable} {more : Records}
    (stands : StandsWith codeOffsets s n before m g r) (minted : handle.tag ≠ 0#u64)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint =
      ok (.Err .InvalidState, next))
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu next.host s.mtu) (r.and more).tcpLog (r.and more).tcpEvents) :
    NamesUsed (r.and more) ∨ NoRoomForReset s (r.and more) g handle ∨
      HasConnection codeOffsets s (r.and more) g handle ∧ ∀ nm row, g.nm handle = some nm →
        fictionet_core.layer.Rows.row
          p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows nm.row = ok (some row) → row.incarnation.state ≠ .Closed := by
  cases listen_err_cases run with
  | @refused slot _ _ _ _ at_ =>
  have rel₀ := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨row, read, owner⟩ := stands.row_at minted at_
  have seat := TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer (related_counted rel₀) read
  have owned : row.orphaned = false := owner.elim (·.2.owned) (·.2.2)
  have found := tcp_listen_refused (nm := ⟨slot, row.generation⟩) rel₀ at_ ⟨rfl, row, seat, rfl, owned, rfl⟩ run
  rw [or_assoc] at found
  refine found.imp (fun last => (stands.counted.used stands.reached stands.records last).and _) fun found => ?_
  rcases owner with ⟨-, unopened⟩ | ⟨has, -, -⟩
  · rcases found with ⟨late, there, same, owes, -⟩ | ⟨open_, -⟩
    · exact absurd (rel.unopened slot late there (same.trans unopened.generation)).reset owes
    · exact absurd unopened.closed open_
  · rcases found with held | ⟨open_, -, late, there, same, -, is⟩
    · obtain ⟨st, state, aborts, full⟩ := TcpTop.ResetHeld.on_record (s := tcpAtMtu next.host s.mtu) held rel
      exact .inl ⟨_, st, has, state, aborts, full⟩
    · refine .inr ⟨⟨_, has, connectionNow_of_log ((TcpTop.open_row_live rel there.choose_spec.2.2 same
        (is ▸ open_)).mono fun _ _ is => ⟨is.1, is.2.1, trivial⟩)⟩, fun _ _ has' read' => ?_⟩
      cases has.symm.trans has'
      cases Library.ok_inj (read.symm.trans read')
      exact open_

#print axioms StandsWith.around_of_refused
#print axioms StandsWith.listen_refused

end StackAccept
