import NetProofs.Acceptance.ConnectionsGrow
import NetProofs.Lemmas.Calls.HeapOnward
import NetProofs.Top.Calls.Accept
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen
import NetProofs.Top.ListenRefused
import NetProofs.Top.OpenFull
import StackProofs.Top.Accept.TcpWaitingBare

/-! # The table of the TCP sockets grows until the heap refuses, and a row that needs no memory has none

Each call that finds no place asked `add_tcp` for a socket and was refused. The steps before and after that one call keep
what is counted (`HeapOnward`), so what it left says why. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {later : fictionet_net.iface.heap.Heap G A}
  {grows : Grows later} {n left : NetOf (heapOf acquire driver grows)}

local notation "Here" => heapOf acquire driver grows

/-- What `ListenerNames` asks of a socket set between two steps. -/
private theorem names : ListenerNames (Here).tcp (Here).udp (·.tag ≠ 0#u64) fun ss => TcpNamedTagged (Here).tcp ss.tcp :=
  tcpNamedTagged_names (Here).storage.tcpEntries (Here).storage.tcpLayer (Here).storage.tcpMemory

/-- A host with no name left has none after the steps that follow. -/
private theorem HeapOnward.no_names {one two : (Here).TcpTable} (onward : HeapOnward one two)
    (none_ : fictionet_layer_tcp.stream.Tcp.names_left (Here).tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok false) :
    fictionet_layer_tcp.stream.Tcp.names_left (Here).tcp.fictionet_layer_tcpmemoryMemoryInst two.host = ok false := by
  obtain ⟨_, was, is⟩ := TcpTop.names_left_spec (Here).tcp.fictionet_layer_tcpmemoryMemoryInst one.host
  obtain ⟨_, now, is'⟩ := TcpTop.names_left_spec (Here).tcp.fictionet_layer_tcpmemoryMemoryInst two.host
  cases Library.ok_inj (none_.symm.trans was)
  have last : one.host.generation = core.num.U64.MAX := not_ne_iff.mp fun more => nomatch is.mpr more
  have later := onward.names
  have most : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; rfl
  rw [last] at later
  exact now.trans (congrArg ok (Bool.eq_false_iff.mpr fun yes => is'.mp yes (UScalar.eq_of_val_eq (by scalar_tac))))

/-- One socket that was refused, `first` steps after `n` and with more steps to `left`, is why there is no place. -/
private theorem refused_place {dev : D} {m : PublicModel Here} {mid after : (Here).Sockets} {buffers} {room : Prop}
    (first : HeapOnward n.sockets.tcp mid.tcp) (stands : Between ((stateOf n dev).withSockets mid) m) (fits : ¬ TcpMisfit buffers)
    (add : sockets.SocketSet.add_tcp (Here).tcp (Here).udp mid buffers = ok (.Err (), after))
    (last : HeapOnward after.tcp left.sockets.tcp) (none_ : later.LATER = ok false → ¬ room) : NoPlaceOnHeap n left room where
  gives gives _ counts := (stands.add_no_place gives counts fits add).imp
    (fun more => ((first.refused counts).trans_lt more).trans_le (last.refused counts))
    (.imp (·.trans_le last.rows) (·.trans last.rows))
  fixed keeps := ⟨none_ keeps, ((first.trans (stands.onward (.add add))).trans last).stays keeps⟩

/-- A fill that ends short of the backlog was refused a socket, or TCP had no name left for it. -/
private theorem short_fill {dev : D} {m : PublicModel Here} (stands : Between (stateOf n dev) m) {ss last : (Here).Sockets}
    {listener kept : sockets.listener.Listening}
    (first : ListenerSteps (Here).tcp (Here).udp (·.tag ≠ 0#u64) n.sockets ss)
    (fill : FillRun (Here).tcp (Here).udp ss listener last kept) (short : kept.held < listener.backlog) :
    NoNames (withSockets n last) ∨ ∃ mid m, HeapOnward n.sockets.tcp mid.tcp ∧ Between ((stateOf n dev).withSockets mid) m ∧
      sockets.SocketSet.add_tcp (Here).tcp (Here).udp mid listener.buffers = ok (.Err (), last) := by
  obtain ⟨_, _, more, buffers, fresh⟩ := names.fill_short fill (names.steps first stands.table.tagged) short
  obtain ⟨_, stands', onward⟩ := stands.steps_onward (first.trans more)
  cases fresh with
  | noName none_ => exact .inl none_
  | full _ add => exact .inr ⟨_, _, onward, stands', buffers ▸ add⟩

/-- `accept` hands a connection over, or none, and then fills the listener up from what it was given. -/
private theorem accept_no_place {dev : D} {m : PublicModel Here} (stands : Between (stateOf n dev) m) {ss last : (Here).Sockets}
    {listener kept : sockets.listener.Listening} (fits : ¬ TcpMisfit listener.buffers)
    (first : ListenerSteps (Here).tcp (Here).udp (·.tag ≠ 0#u64) n.sockets ss)
    (fill : FillRun (Here).tcp (Here).udp ss listener last kept) (short : kept.held < listener.backlog) :
    NoPlaceOnHeap n (withSockets n last) (TcpRoom (withSockets n last) listener.buffers 1) ∨ NoNames (withSockets n last) := by
  obtain none_ | ⟨mid, _, onward, stands', add⟩ := short_fill stands first fill short
  · exact .inr none_
  refine .inl (refused_place onward stands' fits add (.refl _) ?_)
  rintro keeps ⟨rows, -, length, suits⟩
  obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp length
  have same : last.tcp = mid.tcp := stands'.refused_stays ((owned_tcp_at_open later).trans keeps) add
  refine stands'.no_room (n := withSockets n mid) add row ?_
  simpa only [TcpSuits, TcpEntries, tcpMemoryOf, withSockets, same] using suits row (List.mem_singleton.mpr rfl)

theorem connections_grow : ConnectionsGrow nativeOpens where
  listen {A G D T acquire driver later grows into n left at_ backlog buffers options} reached ran := by
    by_cases none_ : NoNames left
    · exact .inr none_
    have room := (((listen_freed reached ran).2 rfl).2).resolve_right none_
    obtain ⟨_, _, stands⟩ := reached.between
    rw [listen_eq] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨given, ss⟩, run, rest⟩ := Library.bind_ok_inv ran
    obtain ⟨full, rfl⟩ := Library.ok_pair_inj rest
    cases listen_run run with
    | invalid | port | opened => cases full
    | full _ fits _ _ fill short back =>
      obtain ⟨_, again, is⟩ := tcp_fits_spec buffers
      cases Library.ok_inj (fits.symm.trans again)
      have tagged := stands.table.tagged
      obtain ⟨filled, first⟩ := names.fill fill tagged
      obtain ⟨_, there, -⟩ := stands.steps_onward filled
      obtain ⟨_, -, onward⟩ := there.steps_onward (names.give_up back (names.steps filled tagged) (first nofun))
      obtain gone | ⟨_, _, before, stands', add⟩ := short_fill stands .refl fill short
      · exact (none_ (onward.no_names gone)).elim
      · exact .inl (refused_place before stands' (is.mp rfl) add onward fun _ => room)
  connect {A G D T S acquire driver later grows toRemote toLocal n left to_ from_ buffers options} reached ran := by
    have room := connect_full reached ran rfl
    obtain ⟨dev, _, stands⟩ := reached.between
    obtain ⟨_, _, -, -, made⟩ := connect (dev := dev) ran
    split at made
    · cases made.1
    next fits =>
    obtain ⟨calls, made⟩ := made
    generalize after : stateOf left dev = last at calls made
    have same : left.sockets = last.sockets := by rw [← after]; rfl
    generalize full : (.Err .Full : SocketAnswer TcpStream ConnectError) = answer at made
    cases made with
    | full next added =>
      have same : left.sockets = next := same
      exact refused_place (.refl _) stands fits added (same ▸ .refl _) fun _ => room
    | refusedOptions | noPort | taken => cases full
    | refused _ _ _ _ _ _ _ _ why => cases why <;> cases full
  accept {A G D acquire driver later grows n left listener kept answer} reached minted ran short := by
    obtain ⟨_, _, stands⟩ := reached.between
    rw [show nativeOpens.accept _ n listener = _ from accept_eq n listener] at ran
    obtain ⟨⟨given, ss, listening⟩, run, rest⟩ := Library.bind_ok_inv ran
    obtain ⟨took, rfl, rfl⟩ := by simpa only [ok.injEq, Prod.mk.injEq] using rest
    have tagged := stands.table.tagged
    cases accept_run run with
    | refused => cases took
    | none made fill => exact accept_no_place stands minted.buffers (names.made made tagged minted.first) fill short
    | @client _ _ _ less _ _ _ made unlink fill =>
      have first := names.made made tagged minted.first
      obtain ⟨buffers, backlog⟩ : less.buffers = listener.listening.buffers ∧ less.backlog = listener.listening.backlog := by
        cases unlink; exact ⟨rfl, rfl⟩
      exact buffers ▸ accept_no_place stands (buffers ▸ minted.buffers)
        (first.trans (names.unlink unlink (names.steps first tagged))) fill (backlog ▸ short)

theorem memory_goes_back : MemoryGoesBack := by
  intro A G D acquire driver later grows n row entry gives ⟨_, _, ⟨start⟩, ⟨calls⟩⟩ here free
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have most := n.sockets.tcp.entries.written.slice.property
  obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = row := ⟨.ofNatCore row (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
  exact public_net_free_rows_bare start calls ((owned_tcp_at_open later).trans gives) (table_as_ref _)
    ((slice_getElem?_eq_val _ _).trans here) free

theorem waiting_has_no_memory : WaitingHasNoMemory := by
  intro A G D acquire driver later grows n row entry gives ⟨_, _, ⟨start⟩, ⟨calls⟩⟩ here left waits
  exact public_net_waiting_rows_bare start calls ((owned_tcp_at_open later).trans gives) (table_as_ref _)
    ((slice_getElem?_eq_val _ _).trans here) left waits

end NetAccept
