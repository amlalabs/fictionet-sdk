import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpNamed
import StackProofs.Top.Glue.PollTcpRowGiven
import StackProofs.Top.Glue.PollTcpTableGrown
import StackProofs.Top.Glue.PollTcpTableRanAdd
import TcpLayer.Top.Wake.IdleGrown
import TcpLayer.Top.Wake.ReachedRow

/-! # `add_tcp` keeps the TCP table ready

It tags one free entry and counts it. Where it refuses, a row that came or that got memory has nothing to do. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect (TcpRowGiven TcpRowTaken TcpTableGrown TcpTableSized)
open StackEffect.StorageSliceVec (TcpMemoryLaws)
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpTop (TcpClockHigh TcpHostRest TcpHostSound tcpRowsDeferred tcp_wake_max_iff)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A host at rest stays so when each of its rows is one it had, or is clear. -/
theorem _root_.TcpTop.TcpHostRest.clears {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {host next : fictionet_layer_tcp.Tcp TM B G C O} (rest : TcpHostRest mem host)
    (rows : ∀ i row, SlotSome mem next i row → TcpTop.RowClear row ∨ SlotSome mem host i row)
    (owed : next.owed_len = host.owed_len := by rfl) (mask : next.deferred_mask = host.deferred_mask := by rfl)
    (clock : next.clock = host.clock := by rfl) : TcpHostRest mem next where
  owed := owed.trans rest.owed
  rows count i row counted inside read := by
    rw [tcpRowsDeferred, mask, TcpClockHigh, clock]
    refine (rows i row ⟨count, counted, inside, read⟩).elim (fun clear => ?_)
      fun ⟨n, counted, inside, read⟩ => rest.rows n i row counted inside read
    exact ⟨⟨by rw [clear.timers, fictionet_layer_tcp.conn.Timers.NONE_eq], fun _ => by
        rw [clear.unmarked, fictionet_layer_tcp.conn.COLD_DEFERRED]; decide,
      fun owes => nomatch clear.owes.symm.trans owes⟩, fun _ => .inl clear.closed⟩

/-- A row that gets memory was free, and has nothing to do after it. -/
theorem _root_.StackEffect.TcpRowGiven.rest {larger fitted : sockets.tcp.TcpSockets TM TE B G C O} {buffers found}
    (given : TcpRowGiven tcp larger buffers found fitted) (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count larger.host.rows = ok n)
    (owes : ∀ i row, SlotSome Mem larger.host i row → row.reset ≠ .None → row.owes = true)
    (shut : ∀ at_ row, sockets.tcp.TcpSockets.free tcp larger at_ = ok true → SlotSome Mem larger.host at_ row →
      row.incarnation.state = .Closed)
    (rest : TcpHostRest Mem larger.host) : TcpHostRest Mem fitted.host := by
  cases given with
  | kept | full => exact rest
  | @fitted at_ places _ _ _ free _ fit =>
    obtain ⟨_, rows', brought, same, -⟩ := memory.rowMemory larger.host.rows places
    have back i row : SlotSome Mem { larger.host with rows := rows' } i row → SlotSome Mem larger.host i row :=
      fun ⟨n, counted, inside, read⟩ => ⟨n, same.count.symm.trans counted, inside, (same.row i).symm.trans read⟩
    have rested : TcpHostRest Mem { larger.host with rows := rows' } := rest.clears fun i row slot => .inr (back i row slot)
    cases fit with
    | refused refused => cases Library.ok_inj (brought.symm.trans refused); exact rested
    | @fits new _ _ _ came refit =>
      cases Library.ok_inj (brought.symm.trans came)
      obtain ⟨⟨_, _, rfl⟩, -, cleared⟩ := TcpTop.settle_clears laws (memoryOf := fun _ => some new)
        (sizes := some (StackEffect.StorageSliceVec.memoryPlaces places)) (counted.imp fun _ => same.count.trans)
        (fun row slot _ => .inl <| by_contra fun some_ => by
          obtain ⟨_, counted, inside, read⟩ := id slot
          exact some_ ((rested.rows _ _ _ counted inside read).1.owes (owes _ _ (back _ _ slot) some_)).1) refit
      refine rested.clears fun i row slot => (cleared i row slot).imp_right ?_
      rintro ⟨old, prior, rfl | ⟨rfl, rests, -⟩⟩
      · exact prior
      · cases (shut _ old free (back _ _ prior)).symm.trans rests.2

/-- An empty entry has no tag, so a table that grew counts as before. -/
theorem TcpEntriesCounted.grown {table larger : sockets.tcp.TcpSockets TM TE B G C O} {more : Bool}
    (counted : TcpEntriesCounted tcp table)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (grown : TcpTableGrown tcp table larger more) : TcpEntriesCounted tcp larger := by
  have empty : (sockets.TcpEntry.EMPTY).tag = 0#u64 := by rw [sockets.TcpEntry.EMPTY]
  obtain ⟨was, read, counts, others⟩ := counted.read
  obtain ⟨now, left, is⟩ := grown.storage.entries _ read
  refine ⟨now, left, ?_, fun i e here unnamed => ?_⟩
  · rw [congrArg (·.count) grown.fields, is, tcpTagged, List.countP_append, List.countP_replicate, empty]
    exact counts
  · rcases grown.entry entriesLaw left ((slice_getElem?_eq_val _ _).symm.trans here) with
      ⟨_, again, old⟩ | rfl
    · cases Library.ok_inj (again.symm.trans read)
      exact others i e ((slice_getElem?_eq_val _ _).trans old) unnamed
    · exact empty

theorem TcpEntriesCounted.taken {larger left : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {entries final old generation}
    (counted : TcpEntriesCounted tcp larger) (taken : TcpRowTaken tcp larger left h entries final old generation) :
    TcpEntriesCounted tcp left := by
  obtain ⟨_, read, counts, others⟩ := counted.read
  cases Library.ok_inj (read.symm.trans taken.read)
  refine ⟨final, taken.left, ?_, fun i e here unnamed => ?_⟩
  · obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans taken.was)
    have moved := tcpTagged_set entries.val inside (StackEffect.newTcpEntry generation h.tag)
    rw [is, ite_eq_left (others _ old taken.was (by rw [taken.free]; exact nofun)),
      ite_eq_right (show ¬ (StackEffect.newTcpEntry generation h.tag).tag = 0#u64 from taken.tag)] at moved
    rw [taken.wrote, taken.counted, counts]
    exact moved.symm
  · by_cases at_ : i = UScalar.cast .Usize h.row
    · subst at_
      cases here.symm.trans taken.now
      exact absurd rfl unnamed
    · exact others i e ((taken.others i at_).symm.trans here) unnamed

/-- `add_tcp` counts the entry it tags, and no other. -/
theorem TcpEntriesCounted.add_tcp {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (counted : TcpEntriesCounted tcp ss.tcp)
    (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (sized : TcpTableSized tcp ss.tcp) {answer}
    {buffers} (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) : TcpEntriesCounted tcp after.tcp := by
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, looked, -, _, _, _, _, taken⟩ := StackEffect.add_tcp_taken laws memory entriesLaw sized run
    obtain ⟨_, grown, -⟩ := looked.took laws memory sized
    exact (counted.grown entriesLaw grown).taken taken
  | Err _ =>
    obtain ⟨_, looked⟩ := StackEffect.add_tcp_refused laws memory entriesLaw sized run
    obtain ⟨_, grown, given, -⟩ := looked.took laws memory sized
    obtain ⟨es, read, counts, others⟩ := (counted.grown entriesLaw grown).read
    exact ⟨es, given.entries ▸ read, given.count ▸ counts, others⟩

end

variable {p : PublicProfile} {m : PublicModel p} {ss after : p.Sockets}

theorem TcpTableLive.sound {table : p.TcpTable} (live : TcpTableLive p m table) :
    TcpHostSound p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host := by
  obtain ⟨_, _, related⟩ := live
  exact { TcpTop.host_sound related with }

/-- `add_tcp` keeps the TCP table ready, whether it answers a handle or refuses. -/
theorem TcpTableLive.ready_add_tcp (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    (ready : TcpTableReady p.tcp ss.tcp) {answer}
    {buffers} (run : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (answer, after)) : TcpTableReady p.tcp after.tcp := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have sized := numbered.seated.sized
  refine ⟨ready.entries.add_tcp laws memory p.storage.tcpEntries sized run, fun none quiet => ?_⟩
  cases answer with
  | Ok h =>
    obtain ⟨_, _, -, -, _, _, _, _, taken⟩ := StackEffect.add_tcp_taken laws memory p.storage.tcpEntries sized run
    have := taken.counted
    rw [none] at this
    exact absurd this (Nat.succ_ne_zero _).symm
  | Err _ =>
    obtain ⟨larger, looked⟩ := StackEffect.add_tcp_refused laws memory p.storage.tcpEntries sized run
    obtain ⟨_, grown, given, -⟩ := looked.took laws memory sized
    have fields := grown.fields
    have pending : after.tcp.pending = larger.pending := by
      generalize after.tcp = left at given
      cases given <;> rfl
    have rested := (tcp_wake_max_iff _ laws.rows live.sound).1 (ready.resting
      ((congrArg (·.count) fields).symm.trans (given.count.symm.trans none))
      ((congrArg (·.pending) fields).symm.trans (pending.symm.trans quiet)))
    have later := live.grown grown
    obtain ⟨_, _, related⟩ := id later
    refine (tcp_wake_max_iff _ laws.rows (live.add_tcp run).sound).2 ?_
    refine given.rest laws memory later.sound.counted (fun i row slot => TcpTop.TcpRel.owes_reset related slot)
      (fun at_ row free slot => ?_) ?_
    · obtain ⟨_, held, unopened⟩ := free_row_unopened later (numbered.grown laws p.storage.tcpEntries grown) free
      exact TcpLayerTopJoin.SlotSome.unique held slot ▸ unopened.closed
    rw [grown.host]
    exact rested.clears fun i row slot =>
      (grown.row laws live.sound.counted (grown.host ▸ slot)).symm.imp_left (·.clear laws)

end StackGlue.Poll
