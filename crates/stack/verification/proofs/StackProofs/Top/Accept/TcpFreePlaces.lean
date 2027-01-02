import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.TcpRowAdded
import StackProofs.Top.Glue.PollTcpMemoryCame
import StackProofs.Top.Glue.PollTcpPlaceSizes
import StackProofs.Top.Glue.PollTcpRowGiven

/-! # The places for a new TCP socket

`StandsWith.new_memory`: the place of a new socket is one the records tell of, with memory that a new socket may have. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer TcpSettleEv)
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r more : Records} {added : p.Sockets} {h : sockets.TcpHandle} {row : U32} {memory : RowPlaces}
  {buffers : sockets.layout.TcpBuffers}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The sizes of a place, as `buffer_sizes` tells them, are those of its memory on record. -/
theorem StandsWith.place_sizes (stands : StandsWith o s n before m g r) {es : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (inside : row.val < es.length) :
    sockets.tcp.TcpSockets.buffer_sizes p.tcp before.sockets.tcp (UScalar.cast .Usize row) =
        ok ⟨(placeMemory s r row).receive_bytes, (placeMemory s r row).send_bytes, (placeMemory s r row).early_runs⟩ ∧
      (placeMemory s r row).receive_bytes.val + (placeMemory s r row).send_bytes.val < Usize.max := by
  rw [← u32_cast_usize_val row] at inside
  have here := (slice_getElem?_eq_val es _).trans (List.getElem?_eq_getElem inside)
  obtain ⟨_, _, _, _, there⟩ := stands.table.seated.row es read _ _ here
  have place : TcpProtoSpec.HostCalls.tcpNameId ⟨UScalar.cast .Usize row, 0#u64⟩ = row.val * 2 ^ 64 := by
    simp [TcpProtoSpec.HostCalls.tcpNameId]
  rw [← show rowPlaces Mem before.sockets.tcp.host.rows (UScalar.cast .Usize row).val = placeMemory s r row from
    (TcpTop.row_places_unnumbered (tcpRel_of_reached stands.reached stands.records stands.holds) there).trans
      (congrArg _ place)]
  exact stands.reached.tcp_place_sizes stands.table.seated read here

/-- A new socket has a place that the records tell of, and memory that a new one may have. -/
theorem StandsWith.new_memory {call : PublicCall p before after} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    {steps : List TcpSettleEv} (stands : StandsWith o s n before m g r) (has : call.TcpCallsOf calls)
    (onRecord : TcpTop.CallsOnRecord m.tcpLog calls steps) (made : (shownBy call).newTcp = some h) (log : more.tcpLog = steps)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Ok h, added)) :
    h.row.val < tcpPlacesNow s (r.and more) ∧ ∃ memory, TcpMemoryAt s (r.and more) h.row buffers memory := by
  subst log
  have laws := p.storage.tcpLayer
  have sized := stands.table.seated.sized
  have atOpen_ := stands.places.atOpen
  unfold TcpMemoryAt
  cases atOpen : s.tcpAtOpen with
  | true =>
    rw [atOpen] at atOpen_
    obtain ⟨memory, came⟩ := has.brings sized atOpen_ made
    obtain ⟨e, member, fitted⟩ := onRecord.fits _ _ came
    obtain ⟨_, _, places, -⟩ := StackEffect.tcpPlaces_at_open buffers
    exact ⟨fitted_inside (List.mem_append_right _ member) (u32_cast_usize_val h.row ▸ fitted), _, _, places, rfl⟩
  | false =>
    rw [atOpen] at atOpen_
    obtain ⟨_, _, looked, -⟩ := StackEffect.add_tcp_taken laws p.storage.tcpMemory p.storage.tcpEntries sized add
    have quiet : ∀ e ∈ more.tcpLog, e.fitted h.row.val = none := fun e member =>
      Option.eq_none_iff_forall_ne_some.mpr fun _ fitted =>
        have ⟨_, _, came⟩ := onRecord.fitted e member _ _ fitted
        nomatch Library.ok_inj (atOpen_.symm.trans (has.came sized came).1)
    obtain ⟨rows, es, counted, read, length, -⟩ := sized
    generalize is : some _ = found at looked
    cases looked with
    | free gives | full gives | made gives => cases Library.ok_inj (atOpen_.symm.trans gives)
    | kept _ free =>
      subst is
      have counted := (StackEffect.tcpSockets_rows_eq ..).trans counted
      obtain ⟨_, again, picked⟩ := StackEffect.tcpSockets_free_row_spec laws counted read _
      cases Library.ok_inj (free.symm.trans again)
      obtain ⟨_, suits, -⟩ := picked
      obtain ⟨_, again, inside⟩ := suits.inside
      cases Library.ok_inj (counted.symm.trans again)
      rw [u32_cast_usize_val, ← length] at inside
      cases Library.ok_inj ((stands.place_sizes read inside).1.symm.trans suits.has)
      refine ⟨(inside.trans_eq ((stands.places.reaches es read).2 atOpen)).trans_le tcpPlacesNow_mono, placeMemory s (r.and more) h.row, ?_⟩
      rw [placeMemory_quiet quiet]
      exact ⟨rfl, tcpHolds_iff.mpr suits.enough⟩

/-- A place of the table is taken, or its row is free. -/
theorem StandsWith.taken_or_free (stands : StandsWith o s n before m g r) {es : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (inside : row.val < es.length) :
    TcpPlaceTaken g row ∨
      sockets.tcp.TcpSockets.free p.tcp before.sockets.tcp (UScalar.cast .Usize row) = ok true := by
  obtain ⟨entry, found⟩ : ∃ entry, es.val[row.val]? = some entry := ⟨_, List.getElem?_eq_getElem inside⟩
  have at_ : TcpEntryAt before.sockets row entry := ⟨es, read, found⟩
  have program := stands.program
  cases state : entry.state with
  | Named =>
    exact .inl (.inl ⟨⟨entry.tag, row⟩, (program.tcps _).2
      ⟨entry, (stands.table.tagged.each es read row.val entry found).tag state, at_, rfl⟩, rfl⟩)
  | Leaving => exact .inl (.inr (.inl ((program.leaving row entry at_ state).imp fun _ x => ⟨x.1, x.2.1⟩)))
  | Free =>
    by_cases spent : U32.max ≤ entry.generation.val
    · exact .inl (.inr (.inr (program.tcpRows row entry at_ ▸ spent)))
    · obtain ⟨_, free, whether⟩ := StackEffect.tcpSockets_free_iff (at_ := UScalar.cast .Usize row) read
      refine .inr (free.trans (congrArg ok (whether.mpr ⟨entry, ?_, state, ?_⟩)))
      · rw [slice_getElem?_eq_val, u32_cast_usize_val]; exact found
      · exact Nat.lt_of_not_le (u32_max_val ▸ spent)

/-- A place that is taken is one that the records tell of. -/
theorem StandsWith.taken_inside (stands : StandsWith o s n before m g r) (taken : TcpPlaceTaken g row) :
    row.val < tcpPlacesNow s r := by
  refine stands.places.given row ?_
  simp only [Program.tcpGiven, List.mem_append, List.mem_map]
  rcases taken with held | left | spent
  · exact .inl (.inl held)
  · exact .inl (.inr left)
  · exact .inr (List.count_pos_iff.mp ((by simp [U32.max, U32.numBits] : 0 < U32.max).trans_le spent))

end StackAccept
