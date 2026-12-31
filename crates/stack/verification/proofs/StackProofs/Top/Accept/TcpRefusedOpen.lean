import StackProofs.Top.Accept.TcpOpened
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Glue.PollTcpBareRow
import StackProofs.Top.Glue.PollTcpListenHeld
import TcpLayer.Top.Calls.StillOpen

/-! # What a refused open of a handle leaves on record

* `StandsWith.around_of_refused`: its calls, for `listen`, `connect` and `accept`.
* `noRoomForReset_of_held`, `noRoomForResets_of_held`: the queue of resets has no place.
* `StandsWith.has_memory`: want of memory is no reason, since each socket has some.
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

/-- The row of a handle holds the reset of its connection, and the ring has no place for it. -/
theorem noRoomForReset_of_held {next : p.TcpTable} {slot : Usize} {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu next.host s.mtu) r.tcpLog r.tcpEvents)
    (owner : g.nm handle = none ∧ TcpEffect.Unopened row ∨
      g.nm handle = some ⟨slot, row.generation⟩ ∧ row.generation ≠ 0#u64 ∧ row.orphaned = false)
    (held : TcpTop.ResetHeld p.storage.tcpLayer next.host ⟨slot, row.generation⟩) : NoRoomForReset s r g handle := by
  rcases owner with ⟨-, unopened⟩ | ⟨has, -, -⟩
  · obtain ⟨late, there, same, owes, -⟩ := held
    exact absurd (rel.unopened slot late there (same.trans unopened.generation)).reset owes
  · obtain ⟨st, state, aborts, full⟩ := TcpTop.ResetHeld.on_record (s := tcpAtMtu next.host s.mtu) held rel
    exact ⟨_, st, has, state, aborts, full⟩

/-- A pair with these two sockets is between the port and `remote`. -/
theorem pairTo_of_sockets {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address} {source : AddressesRoutes.Address}
    {remote : addresses.Endpoint} {port : U16} (here : pair.localSocket = ⟨source, .ofNat port.val⟩)
    (there : pair.remoteSocket = ⟨TcpProtoSpec.HostCalls.tcpToAddr remote.address, .ofNat remote.port.val⟩) :
    PairTo pair remote port := by
  unfold PairTo
  rw [here, there]
  refine ⟨UInt16.toNat_ofNat_of_lt port.hBounds, UInt16.toNat_ofNat_of_lt remote.port.hBounds, ?_⟩
  cases remote.address <;> exact ⟨rfl, rfl⟩

/-- The ends of an open to `remote` are between the port and `remote`. -/
theorem pairTo_of_ends {source : addresses.Address} {remote : addresses.Endpoint} {port : U16}
    {net : fictionet_proto_tcp.segment.Network}
    (one : fictionet_layer_tcp.network_of source remote.address = ok (some net)) :
    PairTo (TcpLayerTopInv.endsToPair ⟨net, port, remote.port⟩) remote port :=
  have ⟨here, there, _⟩ := TcpLayerTopHandshakeOpen.network_of_facts port remote.port one
  pairTo_of_sockets here there

/-- The ring has no place for the resets that leave before a SYN from the port to `remote`. -/
theorem noRoomForResets_of_held {next : p.TcpTable} {slot : Usize} {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    {source : addresses.Address} {remote : addresses.Endpoint} {port : U16} {net : fictionet_proto_tcp.segment.Network}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu next.host s.mtu) r.tcpLog r.tcpEvents)
    (owner : g.nm handle = none ∧ TcpEffect.Unopened row ∨
      g.nm handle = some ⟨slot, row.generation⟩ ∧ row.generation ≠ 0#u64 ∧ row.orphaned = false)
    (one : fictionet_layer_tcp.network_of source remote.address = ok (some net))
    (held : TcpTop.ResetsHeld p.storage.tcpLayer next.host ⟨slot, row.generation⟩ ⟨net, port, remote.port⟩) :
    NoRoomForResets s r g handle remote port := by
  obtain ⟨st, state, first, sub, all, more⟩ := TcpTop.ResetsHeld.on_record (s := tcpAtMtu next.host s.mtu) held rel
  refine ⟨st, state, first, sub, fun a there => (all a there).imp ?_ (by rintro is; exact is ▸ pairTo_of_ends one), more⟩
  rintro ⟨named, late, there, same, owes⟩
  rcases owner with ⟨-, unopened⟩ | ⟨has, -, -⟩
  · exact absurd (rel.unopened slot late there (same.trans unopened.generation)).reset owes
  · exact ⟨_, has, named⟩

/-- The row of a socket has memory after calls that brought it none: it had some before them. -/
theorem StandsWith.has_memory {opens : Usize → Prop} {next : p.TcpTable} {slot : Usize}
    {row : fictionet_layer_tcp.conn.Conn p.B p.G} (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (at_ : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (owner : g.nm handle = none ∧ TcpEffect.Unopened row ∨
      g.nm handle = some ⟨slot, row.generation⟩ ∧ row.generation ≠ 0#u64 ∧ row.orphaned = false)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls next)
    (none_ : BringNone calls) :
    ¬ TcpTop.Bare p.tcp.fictionet_layer_tcpmemoryMemoryInst next.host ⟨slot, row.generation⟩ := by
  intro bare
  have without := (ran_at stands.holds made).bare_before (tcpRel_of_reached stands.reached stands.records stands.holds)
    none_ bare
  obtain ⟨_, _, -, -, held, -⟩ := stands.program.tcp_row minted at_
  refine absurd (stands.places.has handle held) ?_
  rw [← stands.memory_known handle held, Program.memory]
  rcases owner with ⟨unnamed, unopened⟩ | ⟨has, -⟩
  · obtain rfl := tcp_row_of_slot at_
    rw [unopened.generation, TcpProtoSpec.HostCalls.tcpNameId, u32_cast_usize_val] at without
    rw [unnamed]
    simp only [UScalar.ofNatCore_val_eq, Nat.add_zero] at without
    exact without
  · rw [has]
    exact without

theorem StandsWith.listen_refused {opens : Usize → Prop} {endpoint : sockets.ListenEndpoint} {next : p.TcpTable} {more : Records}
    (stands : StandsWith codeOffsets s n before m g r) (minted : handle.tag ≠ 0#u64)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint =
      ok (.Err .InvalidState, next))
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls next)
    (named : tcpListenCalls p.tcp before.sockets.tcp handle endpoint = ok calls)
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
  rw [or_assoc, or_assoc] at found
  have found := found.resolve_left (stands.has_memory minted at_ owner made (tcp_listen_bring_none p.storage.tcpEntries run named))
  refine found.imp (fun last => (stands.counted.used stands.reached stands.records last).and _) fun found => ?_
  rcases found with held | ⟨open_, -, late, there, same, -, is⟩
  · exact .inl (noRoomForReset_of_held rel owner held)
  · obtain ⟨-, unopened⟩ | ⟨has, -, -⟩ := owner
    · exact absurd unopened.closed open_
    · refine .inr ⟨⟨_, has, connectionNow_of_log ((TcpTop.open_row_live rel there.choose_spec.2.2 same
        (is ▸ open_)).mono fun _ _ is => ⟨is.1, is.2.1, trivial⟩)⟩, fun _ _ has' read' => ?_⟩
      cases has.symm.trans has'
      cases Library.ok_inj (read.symm.trans read')
      exact open_

#print axioms StandsWith.around_of_refused
#print axioms StandsWith.listen_refused

end StackAccept
