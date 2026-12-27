import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TellsTcpAdd
import StackProofs.Top.Glue.PollTcpFreshListens
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The row `accept` adds for its listener

`StandsWith.fresh_run`: it has no row, for want of a place or of a name, or one that listens. `fresh_row`: the ledger of
the table after `add_tcp` and `set_options`. `fresh_row_calls`: the host calls of the whole are those of the LISTEN that
follows. `StandsWith.fresh_row_apart`: they leave the row of every other socket to its connection.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {g : Program} {r : Records}
  {m : PublicModel p} {fresh : sockets.TcpHandle} {options : sockets.tcp.TcpOptions} {added : p.Sockets} {table : p.TcpTable}

/-- The table and its ledger after `accept` added the row `fresh` and gave it the options of the listener. The row has
no connection, so no SET was made. -/
theorem fresh_row (program : ProgramOf o s before g r) (live : TcpTableLive p m before.sockets.tcp)
    (holds : StackAcceptJoin.HoldsSettings s m)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh options = ok (.Ok (), table)) :
    fresh.tag ≠ 0#u64 ∧ fresh ∉ g.tcps ∧ (∀ k ∈ g.tcps, k.row ≠ fresh.row) ∧ g.nm fresh = none ∧
      added.udp = before.sockets.udp ∧ TcpTableLive p m table ∧
      tcpSetOptionsCalls p.tcp added.tcp fresh options = ok [] ∧
      TcpTableOf o s { added with tcp := table } { g.withoutTcp fresh with
        tcps := fresh :: g.tcps, tcpRows := fresh.row :: g.tcpRows
        options := put (g.withoutTcp fresh).options fresh options } r := by
  obtain ⟨new, apart, -, udp, -, of_⟩ := TcpTableOf.added program add
  have held : fresh ∈ fresh :: g.tcps := List.mem_cons_self ..
  obtain ⟨_, minted, -⟩ := (of_.tcps fresh).mp held
  obtain ⟨calls, named, made⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) set
  obtain ⟨old, settings, written, taken, sets⟩ := tcp_options_written minted set named
  have was := of_.tcp fresh old written.was
  have unnamed : (g.withoutTcp fresh).nm fresh = none := by simp [Program.withoutTcp, put]
  obtain rfl : calls = [] := List.eq_nil_iff_forall_not_mem.2 fun c mem => by
    obtain ⟨_, _, _, opened, -⟩ := sets c mem
    have nm := unnamed.symm.trans was.nm
    rw [opened] at nm
    cases nm
  have live := live.ran (public_tcp_add_calls add).ran
  refine ⟨minted, new, apart, program.unheld fresh new, udp, live.ran (public_tcp_set_options_ran set), named, ?_⟩
  refine (Program.reported_nothing _).subst (motive := (TcpTableOf o s _ · r)) ?_
  refine of_.written written (live.heldBut_of made (List.forall_mem_nil _))
    (of_.tcpPlaces.ran made (written.places of_.tcpPlaces)) ?_ rfl of_.tcpOnce
    { kept := fun _ => ⟨written.was.2.2, was.with_options written.epoch taken⟩
      gone := fun not_ => (not_ held).elim
      unreported := fun _ _ => rfl
      over := of_.over fresh _
      shown := of_.shown fresh
      ahead := fun _ has => nomatch unnamed.symm.trans has
      runs := fun _ has => nomatch unnamed.symm.trans has }
    (List.append_nil _).symm (List.forall_mem_nil _) (fun k nm _ => of_.over k nm)
    (fun k _ => of_.shown k) fun k e nm _ named has =>
      (of_.ahead k e nm named has).ran live holds made List.prefix_rfl (by rintro _ _ _ _ ⟨⟩)
  constructor <;> intro k ne <;> simp_all [put]

theorem fresh_row_calls {endpoint : sockets.ListenEndpoint}
    {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)} (program : ProgramOf o s before g r)
    (live : TcpTableLive p m before.sockets.tcp) (holds : StackAcceptJoin.HoldsSettings s m)
    (left : fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host = ok true)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh options = ok (.Ok (), table))
    (named : tcpListenFreshCalls p.tcp p.udp before.sockets endpoint options = ok calls) :
    tcpListenCalls p.tcp table fresh endpoint = ok calls := by
  obtain ⟨-, -, -, -, -, -, noSets, -⟩ := fresh_row program live holds add set
  simp only [tcpListenFreshCalls, left, add, noSets, set, Std.bind_ok, ↓reduceIte] at named
  obtain ⟨_, listened, is⟩ := Library.bind_ok_inv named
  cases Library.ok_inj is
  exact listened

/-- What the listener has after `accept` looked for a fresh row: none, as no place or no name is left, or one whose
LISTEN was taken. -/
theorem StandsWith.fresh_run {listener : sockets.listener.Listening} {row : Option sockets.TcpHandle} {last : p.Sockets}
    (stands : StandsWith o s n before m g r) (usable : ListenerUsable listener)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options row last) :
    (row = none ∧ tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok [] ∧
      last.udp = before.sockets.udp ∧ last.tcp.now = before.sockets.tcp.now ∧ TcpTableOf o s last g r ∧
      (NoTcpPlace s g ∨ NamesUsed r)) ∨
    ∃ fresh added table next, row = some fresh ∧ last = { added with tcp := next } ∧
      fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host =
        ok true ∧
      sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, added) ∧
      sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh listener.options = ok (.Ok (), table) ∧
      sockets.tcp_calls.TcpSockets.listen p.tcp table fresh listener.«local» = ok (.Ok (), next) := by
  cases arm with
  | noName none_ =>
    obtain ⟨_, again, is⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
    cases Library.ok_inj (none_.symm.trans again)
    exact .inl ⟨rfl, (ListenFreshRun.noName none_).no_calls, rfl, rfl, stands.program.tcpTable,
      .inr (stands.counted.used stands.reached stands.records (UScalar.eq_of_val_eq (by simpa using is)))⟩
  | full left add =>
    obtain ⟨udp, now, table⟩ := TcpTableOf.not_added stands.program add
    exact .inl ⟨rfl, (ListenFreshRun.full left add).no_calls, udp, now, table,
      .inl (no_place_of_refused stands.program stands.table add)⟩
  | listening left add set listen =>
    obtain ⟨rfl, rfl⟩ := stands.reached.tcpLive.fresh_listens stands.table.toTcpRowsNumbered usable left add set listen
    exact .inr ⟨_, _, _, _, rfl, rfl, left, add, set, listen⟩

/-- The host calls for the listener's fresh row, where it has one or found none. -/
theorem StandsWith.fresh_row_apart {listener : sockets.listener.Listening} {row : Option sockets.TcpHandle}
    {last : p.Sockets} {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
    (stands : StandsWith o s n before m g r) (usable : ListenerUsable listener)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options row last)
    (named : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls)
    {h : sockets.TcpHandle} (held : h ∈ g.tcps) :
    ∀ c ∈ calls, TcpLayerTopJoin.NumbersWithin (· ≠ UScalar.cast .Usize h.row) c.1 c.2 := by
  rcases stands.fresh_run usable arm with ⟨-, none_, -⟩ | ⟨fresh, _, _, _, -, -, left, add, set, listen⟩
  · cases Library.ok_inj (none_.symm.trans named)
    exact List.forall_mem_nil _
  · have live := stands.reached.tcpLive
    obtain ⟨-, -, apart, -⟩ := fresh_row stands.program live stands.holds add set
    obtain ⟨_, again, listened⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := (· = UScalar.cast .Usize fresh.row)) p.storage.tcpLayer.rows (fun _ => tcp_row_of_slot)
      listen
    cases Library.ok_inj ((fresh_row_calls stands.program live stands.holds left add set named).symm.trans again)
    refine fun c mem => (listened.1.within c mem).mono (more := (· ≠ UScalar.cast .Usize h.row)) fun _ is same =>
      apart h held (UScalar.eq_of_val_eq ?_)
    rw [← u32_cast_usize_val, ← u32_cast_usize_val fresh.row, ← same, is]

#print axioms fresh_row
#print axioms fresh_row_calls
#print axioms StandsWith.fresh_run
#print axioms StandsWith.fresh_row_apart

end StackAccept
