import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollTcpListenHeld
import StackProofs.Top.Glue.PollTcpBareRow
import StackProofs.Top.Glue.PollTcpRowGiven
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls
import StackProofs.Top.Glue.PollTcpSetsNamed
import TcpLayer.Top.Calls.NamesLeft

/-! # A new socket takes the LISTEN of a listener

`listen` and `accept` do not look at what `set_options` and `listen` answer on a fresh row. Where the host has a name left,
and the listener a port and no hop limit of zero, both are taken: no OPEN named the row before, so it is CLOSED and owes no
reset, and it has memory. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {ss added : p.Sockets} {fresh : sockets.TcpHandle}
  {at_ : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions} {table last : p.TcpTable}

/-- A fresh socket takes all options but a hop limit of zero. -/
theorem tcp_set_options_on_fresh {TM TE UM UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (entries : Machines.Storage.SliceLawful
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (hop : options.hop_limit ≠ some 0#u8) {ss added : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {table : sockets.tcp.TcpSockets TM TE B G C O} {answer buffers}
    (add : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options tcp added.tcp fresh options = ok (answer, table)) : answer = .Ok () := by
  obtain ⟨-, _, _, left, now⟩ := StackEffect.add_tcp_named entries add
  have found := tcpSockets_row_of_ok_iff.mpr ⟨_, _, left, rfl, now, rfl⟩
  cases answer with
  | Ok _ => rfl
  | Err _ =>
    rcases tcpSockets_set_options_err_spec set with ⟨_, gone⟩ | ⟨_, zero⟩
    · cases Library.ok_inj (gone.symm.trans found)
    · exact (hop zero).elim

/-- And the host is asked nothing: a fresh socket has no connection to set them on. -/
theorem tcp_set_options_fresh_host {answer buffers}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh options = ok (answer, table)) :
    table.host = added.tcp.host := by
  cases answer with
  | Err _ => rw [tcpSockets_set_options_err_eq set]
  | Ok _ =>
    have entries := p.storage.tcpEntries
    obtain ⟨-, _, _, left, now⟩ := StackEffect.add_tcp_named entries add
    obtain ⟨_, named, -⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
      (opens := fun _ => True) set
    obtain ⟨-, -, -, -, -, _, _, _, at_, -, -, -, -, -, -, -, -, -, -, -, -, sets⟩ :=
      public_tcp_set_options_ok_entries entries set named left
    cases Library.ok_inj (at_.symm.trans (tcpSockets_row_of_ok_iff.mpr ⟨_, _, left, rfl, now, rfl⟩))
    have sets := sets _ now
    simp only [StackEffect.newTcpEntry, tcpEntry_empty_fields.1] at sets
    exact sets.2

/-- No OPEN named the row of a new socket yet. -/
theorem TcpTableLive.fresh_unopened (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp) {buffers}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok fresh, added)) :
    ∃ held, TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst added.tcp.host (.cast .Usize fresh.row) held ∧
      TcpEffect.Unopened held := by
  obtain ⟨-, _, _, left, now⟩ := StackEffect.add_tcp_named p.storage.tcpEntries add
  have new := live.numbered_add_tcp numbered add
  obtain ⟨held, there⟩ := new.seated.row _ left _ _ now
  have zero := (new.named _ left _ _ held now rfl there).generation
  exact ⟨held, there, (live.add_tcp add).unopened _ held there
    (zero.trans (by rw [StackEffect.newTcpEntry, tcpEntry_empty_fields.1]; rfl))⟩

theorem TcpTableLive.fresh_listens (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    (filled : p.tcp.AT_OPEN = ok false → ∀ (i : Usize) row,
      TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host i row →
        (TcpProtoSpec.HostCalls.rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host.rows i.val).HasMemory)
    (some_ : at_.port ≠ 0#u16) (hop : options.hop_limit ≠ some 0#u8) {taken : core.result.Result Unit sockets.tcp.OptionsError}
    {listened : core.result.Result Unit sockets.tcp.ListenError}
    (left : fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
    {buffers} (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh options = ok (taken, table))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp table fresh at_ = ok (listened, last)) :
    taken = .Ok () ∧ listened = .Ok () := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  obtain rfl := tcp_set_options_on_fresh entries hop add set
  refine ⟨rfl, ?_⟩
  cases listened with
  | Ok u => rfl
  | Err _ =>
  exfalso
  obtain ⟨larger, fitted, looked, is, _, _, _, _, row⟩ :=
    StackEffect.add_tcp_taken laws memory entries numbered.seated.sized add
  obtain ⟨_, grown, given, open_⟩ := looked.took laws memory numbered.seated.sized
  have larger_ := live.grown grown
  have numbered_ := numbered.grown laws entries grown
  have host : added.tcp.host = fitted.host := congrArg (·.tcp.host) is
  have found := tcpSockets_row_of_of_entriesMetaEq (tcpSockets_set_options_metaEq entries set).2.2
    (tcpSockets_row_of_ok_iff.mpr ⟨_, _, row.left, rfl, row.now, rfl⟩)
  -- The row of the new socket is unopened and has memory, and `set_options` leaves the host.
  obtain ⟨held, there, unopened⟩ := live.fresh_unopened numbered add
  have live := live.add_tcp add
  have filled := given.has_memory larger_ numbered_ (open_ _ rfl) fun keeps => by
    rw [looked.keeps keeps]; exact filled keeps
  obtain ⟨_, -, made⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) set
  have still := tcp_set_options_fresh_host add set
  rw [← host, ← still] at filled
  have stands : TcpTop.RowStands p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu added.tcp.host m.base.mtu)
      added.tcp.host.generation ⟨UScalar.cast .Usize fresh.row, held.generation⟩ .Closed :=
    ⟨rfl, held, there, rfl, unopened.owned, unopened.closed⟩
  rw [← still] at stands there
  have live := live.ran made.ran
  obtain ⟨calls, asks, listens⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) laws.rows (fun _ _ => trivial) listen
  have after := live.ran listens.ran
  cases listen_err_cases listen with
  | stale row => cases Library.ok_inj (row.symm.trans found)
  | port _ none_ => exact some_ none_
  | refused =>
    obtain ⟨_, _, rel⟩ := live
    rcases tcp_listen_refused rel found stands listen with (bare | last | ⟨late, there, same, owes, -⟩) | ⟨open_, -⟩
    · refine listens.1.bare_before rel (tcp_listen_bring_none entries listen asks) bare ?_
      rwa [TcpTop.row_places_of_rel rel there.choose_spec.2.2 unopened.owned] at filled
    · obtain ⟨_, again, no⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
      cases Library.ok_inj (left.symm.trans again)
      exact no.mp rfl ((congrArg (·.generation) grown.host).symm.trans <|
        (congrArg (·.generation) (given.only_rows larger_ numbered_)).symm.trans <| host ▸ still ▸ last)
    · exact owes (after.unopened _ late there (same.trans unopened.generation)).reset
    · exact open_ rfl

#print axioms TcpTableLive.fresh_listens

end StackGlue.Poll
