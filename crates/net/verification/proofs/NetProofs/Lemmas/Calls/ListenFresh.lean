import NetProofs.Lemmas.Calls.RowsPassed
import NetProofs.Lemmas.Calls.TcpEntriesTo
import NetProofs.Lemmas.Calls.TcpNames
import NetProofs.Lemmas.Calls.TcpSuits
import StackProofs.Top.Accept.TcpOptionsBack
import StackProofs.Top.Glue.PollPublicTcpListenStatus
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsData
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollTcpFreshListens
import StackProofs.Top.Glue.PollTcpOtherRows
import StackProofs.Top.Glue.PollTcpUnopenedResets

/-! # One new socket of a listener

What the socket is once it was told to listen (`Listens`), and what the calls that make it leave of all else
(`listen_fresh`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {m : PublicModel p} {ss last : p.Sockets} {h : sockets.TcpHandle}

local notation "Entries" => p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref

/-- `h` is a socket in LISTEN on `at_`, with memory for `buffers`, and it reads `options` back. -/
structure Listens (n : NetOf p) (at_ : ListenEnd) (buffers : TcpBuffers) (options : TcpOptions) (h : sockets.TcpHandle)
    (ss : p.Sockets) : Prop where
  tag : h.tag ≠ 0#u64
  row : sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok (UScalar.cast .Usize h.row))
  state : sockets.tcp.TcpSockets.state_at p.tcp ss.tcp (UScalar.cast .Usize h.row) = ok .Listen
  status : TcpIs (withSockets n ss) h fun s => s.state = .Listen ∧ s.listen = at_
  has : TcpHas (withSockets n ss) h.row.val buffers
  reads : TcpReads (withSockets n ss) h options

theorem Listens.still {at_ buffers options} (listens : Listens n at_ buffers options h ss)
    (still : TcpSocketStill p.tcp p.udp h ss last) : Listens n at_ buffers options h last where
  tag := listens.tag
  row := still.row_of.trans listens.row
  state := (still.state_at listens.row).trans listens.state
  status := have ⟨status, told, is⟩ := listens.status; ⟨status, still.status.trans told, is⟩
  has := listens.has.kept (by rw [← handleRow_val]; exact still.places listens.row)
  reads := have ⟨read, told, is⟩ := listens.reads; ⟨read, still.options.trans told, is⟩

/-- The calls on the new socket `h`, seen from the sockets `ss` before them. -/
structure FreshSocket (n : NetOf p) (dev : p.D) (listener : sockets.listener.Listening) (h : sockets.TcpHandle)
    (ss last : p.Sockets) : Prop where
  stands : ∃ next, Between (stateOf (withSockets n last) dev) next
  passed : Passed (TcpEntryInUse p.tcp ss.tcp) ss last
  entries : EntriesTo ss.tcp last.tcp fun r old new => if r = h.row.val then EntryTaken old new else EntryStays old new
  listens : Listens n listener.«local» listener.buffers listener.options h last
  alone : sockets.tcp_calls.TcpSockets.next_of p.tcp last.tcp h = ok none
  picked : TcpPicked (withSockets n ss) listener.buffers [h.row.val]
  others : ∀ k slot, sockets.tcp.TcpSockets.row_of p.tcp ss.tcp k = ok (.Ok slot) → TcpEntryInUse p.tcp ss.tcp slot →
    TcpSocketSame p.tcp p.udp k ss last

/-- `add_tcp` leaves the sockets that are there, taken or refused. -/
theorem Between.add_passed (stands : Between (stateOf (withSockets n ss) dev) m) {buffers answer}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (answer, last)) :
    Passed (TcpEntryInUse p.tcp ss.tcp) ss last where
  onlyTcp := by rw [(add_tcp_iff.mp add).2]
  clock := ((Kept.add_tcp_leaves (.refl _)).of_run add).clock
  owed := (stands.add_tcp_host add).1
  others _ used := socketSet_add_tcp_frame p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries stands.table.seated.sized
    used add
  memory := (stands.step (.add add)).2

theorem listen_fresh (stands : Between (stateOf (withSockets n ss) dev) m) {listener : sockets.listener.Listening}
    (port : listener.«local».port ≠ 0#u16) (hop : listener.options.hop_limit ≠ some 0#u8)
    (fresh : ListenFreshRun p.tcp p.udp ss listener (some h) last) : FreshSocket n dev listener h ss last := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have entries := p.storage.tcpEntries
  have sized := stands.table.seated.sized
  cases fresh with
  | @listening _ added set_ last _ _ left add set listen =>
  obtain ⟨rfl, rfl⟩ := stands.reached.tcpLive.fresh_listens stands.table.toTcpRowsNumbered stands.filled port hop left add set listen
  obtain ⟨minted, _, _, read, here⟩ := add_tcp_named entries add
  obtain ⟨⟨_, first⟩, -⟩ := stands.step (.add add)
  obtain ⟨⟨_, second⟩, stays'⟩ := first.step (.setOptions minted set)
  obtain ⟨⟨_, third⟩, stays''⟩ := second.step (.listen minted listen)
  have same := (tcpSockets_set_options_metaEq entries set).2.2
  have same' := (tcpSockets_listen_metaEq entries listen).2.2
  have row := tcpSockets_row_of_ok_iff.mpr ⟨_, _, read, rfl, here, rfl⟩
  have rowSet := tcpSockets_row_of_of_entriesMetaEq same row
  have rowLast := tcpSockets_row_of_of_entriesMetaEq same' rowSet
  have other {i : Usize} (used : TcpEntryInUse p.tcp ss.tcp i) : i ≠ UScalar.cast .Usize h.row := by
    rintro rfl
    obtain ⟨es, _, was, -⟩ := entries ss.tcp.entries
    obtain ⟨_, there, inUse⟩ := used es was
    exact inUse ((add_tcp_free laws memory entries sized add).free was there)
  -- The entry of the new socket, call by call.
  obtain ⟨_, asked, -⟩ := public_tcp_set_options_calls (laws := laws) (mtu := 0#u32) (opens := fun _ => True) set
  obtain ⟨-, -, -, -, -, _, _, _, again, readSet, -, -, -, -, -, -, -, -, -, wrote, -⟩ :=
    public_tcp_set_options_ok_entries entries set asked read
  cases Library.ok_inj (row.symm.trans again)
  have hereSet := wrote _ here
  obtain ⟨_, asked, -⟩ := public_tcp_listen_calls (laws := laws) (mtu := 0#u32) (opens := fun _ => True) laws.rows
    (fun _ _ => trivial) listen
  obtain ⟨-, -, -, -, _, _, _, _, _, _, again, -, -, -, readLast, -, wrote, -⟩ :=
    public_tcp_listen_ok_entries entries listen asked readSet
  cases Library.ok_inj (rowSet.symm.trans again)
  have hereLast := wrote _ hereSet
  have stay (r : Nat) (old mid new : sockets.TcpEntry) (taken : if r = h.row.val then EntryTaken old mid else EntryStays old mid)
      (stays : EntryStays mid new) : if r = h.row.val then EntryTaken old new else EntryStays old new := by
    by_cases own : r = h.row.val
    · rw [ite_eq_left own] at taken ⊢; exact taken.stays stays
    · rw [ite_eq_right own] at taken ⊢; exact taken.trans stays
  refine
    { stands := ⟨_, third⟩
      passed := (stands.add_passed add).trans
        { onlyTcp := rfl
          clock := ((Kept.listen_leaves ((Kept.set_options_leaves (.refl _)).of_run set)).of_run listen).clock
          owed := ?_
          others := fun i used => (tcpSockets_set_options_frame laws entries i set).trans
            (tcpSockets_listen_other laws memory entries
              (fun _ found => by cases Library.ok_inj (rowSet.symm.trans found); exact other used) listen)
          memory := stays'.trans stays'' }
      entries := ((add_tcp_to stands.table add).stays same stay).stays same' stay
      listens := ?_
      alone := ?_
      picked := (add_tcp_picks stands.reached stands.table stands.filled add).1
      others := fun k slot found used => ?_ }
  · refine (second.reached.tcpLive.owed_len_listen second.table.named second.table.seated listen rowSet readSet hereSet rfl
      tcpEntry_empty_fields.1).trans ?_
    rw [tcp_set_options_fresh_host add set]
  · obtain ⟨-, state, status⟩ := tcp_listen_status third.reached.tcpLive listen rowLast
    obtain ⟨_, settings, of⟩ := tcp_options_settings minted set
    obtain ⟨_, slot⟩ := first.table.seated.row _ read _ _ here
    have kept := first.reached.tcp_memory_kept first.table (.setTcpOptions h minted _ _ _ (tcp_view_set_options p.tcp ▸ set)) rfl
      rfl slot fun _ _ => by rintro (is | is) <;> cases is
    obtain ⟨_, slot⟩ := second.table.seated.row _ readSet _ _ hereSet
    have kept' := second.reached.tcp_memory_kept second.table (.listen h minted _ _ _ (tcp_view_listen p.tcp ▸ listen)) rfl rfl slot
      fun _ _ => by rintro (is | is) <;> cases is
    exact
      { tag := minted, row := rowLast, state, status
        has := (add_tcp_picks stands.reached stands.table stands.filled add).2.kept (by
          rw [handleRow_val] at kept kept'
          exact kept'.trans kept)
        reads := tcp_options_back third.table.fit rowLast ((tcpSettingsAt_frame entries).listen
          (fun _ _ _ => tcpSettingsAt_opens entries) listen settings) of }
  · simp only [sockets.tcp_calls.TcpSockets.next_of, rowLast, readLast, Std.bind_ok, core.slice.Slice.get, hereLast]
    exact congrArg ok tcpEntry_empty_fields.2.2.2.2.2.1
  · have one := socketSet_add_tcp_others (udp := p.udp) laws memory entries sized found used add
    have two := tcpSockets_set_options_others (udp := p.udp) laws memory entries first.table.seated.sized (one.row_of.trans found)
      (fun _ again => by cases Library.ok_inj (row.symm.trans again); exact other used) set
    exact (one.trans two).trans (tcpSockets_listen_others (before := { added with tcp := set_ }) laws memory entries
      second.table.seated.sized (two.row_of.trans (one.row_of.trans found))
      (fun _ again => by cases Library.ok_inj (rowSet.symm.trans again); exact other used) listen)

end NetAccept
