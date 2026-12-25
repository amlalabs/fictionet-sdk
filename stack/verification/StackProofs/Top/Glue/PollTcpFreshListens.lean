import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollPublicNetAcceptLaws
import StackProofs.Top.Glue.PollTcpListenHeld
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls
import StackProofs.Top.Glue.PollTcpSetsNamed
import TcpLayer.Top.Calls.NamesLeft

/-! # A new socket takes the LISTEN of a listener

`accept` does not look at what `set_options` and `listen` answer on its fresh row. Where the host has a name left, and
the listener a port and no hop limit of zero, both are taken: no OPEN named the row before, so it is CLOSED and owes no
reset. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {ss added : p.Sockets} {fresh : sockets.TcpHandle}
  {listener : sockets.listener.Listening} {table last : p.TcpTable}

theorem TcpTableLive.fresh_listens (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    (usable : ListenerUsable listener) {taken : core.result.Result Unit sockets.tcp.OptionsError}
    {listened : core.result.Result Unit sockets.tcp.ListenError}
    (left : fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh listener.options = ok (taken, table))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp table fresh listener.«local» = ok (listened, last)) :
    taken = .Ok () ∧ listened = .Ok () := by
  have entries := p.storage.tcpEntries
  obtain rfl := usable.set_on_fresh entries add set
  refine ⟨rfl, ?_⟩
  cases listened with
  | Ok u => rfl
  | Err _ =>
  exfalso
  obtain ⟨_, _, _, _, row⟩ := StackEffect.add_tcp_taken entries add
  have found := tcpSockets_row_of_of_entriesMetaEq (tcpSockets_set_options_metaEq entries set).2.2
    (tcpSockets_row_of_ok_iff.mpr ⟨_, _, row.left, rfl, row.now, rfl⟩)
  -- The row of the new socket is unopened, and `set_options` leaves the host.
  have new := live.numbered_add_tcp numbered add
  have live := live.ran (public_tcp_add_calls add).ran
  obtain ⟨held, there⟩ := new.seated _ row.left _ _ row.now
  have zero := (new.named _ row.left _ _ held row.now rfl there).generation
  have unopened := live.unopened _ held there (zero.trans (by rw [StackEffect.newTcpEntry, tcpEntry_empty_fields.1]; rfl))
  obtain ⟨_, named, made⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) set
  have host := (tcp_set_options_added entries add set named).2
  have stands : TcpTop.RowStands p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu added.tcp.host m.base.mtu)
      added.tcp.host.generation ⟨UScalar.cast .Usize fresh.row, held.generation⟩ .Closed :=
    ⟨rfl, held, there, rfl, unopened.owned, unopened.closed⟩
  rw [← host] at stands
  have live := live.ran made.ran
  have after := live.ran (public_tcp_listen_ran p.storage.tcpLayer.rows (fun _ _ => trivial) listen)
  cases listen_err_cases listen with
  | stale row => cases Library.ok_inj (row.symm.trans found)
  | port _ none_ => exact usable.1 none_
  | refused =>
    obtain ⟨_, _, rel⟩ := live
    rcases tcp_listen_refused rel found stands listen with (last | ⟨late, there, same, owes, -⟩) | ⟨open_, -⟩
    · obtain ⟨_, again, is⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
      cases Library.ok_inj (left.symm.trans again)
      exact is.mp rfl (host.trans (add_tcp_keeps_host add).2 ▸ last)
    · exact owes (after.unopened _ late there (same.trans unopened.generation)).reset
    · exact open_ rfl

#print axioms TcpTableLive.fresh_listens

end StackGlue.Poll
