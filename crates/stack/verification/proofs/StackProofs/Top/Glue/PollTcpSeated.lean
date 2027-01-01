import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Sockets.TcpGrow
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollTcpRowsFrame
import TcpLayer.Top.Join.FreshRows
import TcpLayer.Top.Join.SeatsKept

/-! # The place of every TCP entry has a row

`Tcp::new` refuses a table with an empty place, `SocketSet::new` takes as many entries as the table has
places, and no step takes a row out or changes the number of entries. A settlement answers for a row, so
`remove` frees the entry of a socket that holds no connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect (TcpTableGrown TcpTableSized)
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (SeatsKept settle_seats)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two three : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

structure TcpSeated (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop where
  row : ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∀ (i : Usize) e, es[i]? = some e → ∃ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ts.host i row
  sized : TcpTableSized tcp ts

/-- The table has as many entries as before. -/
def TcpPlacesKept (tcp : sockets.TcpMemory TM TE B G C O) (one two : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es →
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' ∧ es'.length = es.length

/-- The frame. -/
theorem TcpSeated.step (seated : TcpSeated tcp one)
    (seats : SeatsKept tcp.fictionet_layer_tcpmemoryMemoryInst one.host two.host) (places : TcpPlacesKept tcp one two) :
    TcpSeated tcp two := by
  obtain ⟨rows, es, counted, read, size, most⟩ := seated.sized
  obtain ⟨es', read', length⟩ := places es read
  refine ⟨fun _ again i e' here' => ?_, rows, es', seats.count _ counted, read', length.trans size, most⟩
  cases Library.ok_inj (again.symm.trans read')
  have inside : i.val < es.val.length := by
    have : i.val < es'.val.length := (List.getElem?_eq_some_iff.mp here').1
    have : es'.val.length = es.val.length := length
    omega
  obtain ⟨row, held⟩ := seated.row es read i (es.val[i.val]'inside)
    (by rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem inside)
  exact seats.row i row held

theorem TcpSeated.same (seated : TcpSeated tcp one) (host : two.host = one.host) (entries : two.entries = one.entries) :
    TcpSeated tcp two :=
  ⟨by rw [host, entries]; exact seated.row, by unfold TcpTableSized; rw [host, entries]; exact seated.sized⟩

/-- A table that grew has a row for the new entry. -/
theorem TcpSeated.grown (seated : TcpSeated tcp one) {more : Bool} (grown : TcpTableGrown tcp one two more) :
    TcpSeated tcp two := by
  obtain ⟨rows, es, counted, read, size, most⟩ := id seated.sized
  obtain ⟨added, some_, longer, -⟩ := grown.storage.rows
  obtain ⟨larger, now, many, reads⟩ := longer rows counted
  refine ⟨fun es' read' i e here => ?_, grown.sized seated.sized⟩
  obtain ⟨_, again, is⟩ := grown.storage.entries _ read
  cases Library.ok_inj (read'.symm.trans again)
  have inside : i.val < larger.val := by
    have := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1
    rw [is, List.length_append, List.length_replicate] at this
    rw [many, some_, ← size]
    exact this
  by_cases old : i.val < rows.val
  · obtain ⟨row, _, _, _, held⟩ := seated.row es read i (es.val[i.val]'(old.trans_eq size.symm))
      (by rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem _)
    exact ⟨row, larger, now, inside, by rw [reads, ite_eq_left old]; exact held⟩
  · exact ⟨added[i.val - rows.val]'(by omega), larger, now, inside, by
      rw [reads, ite_eq_right old, List.getElem?_eq_getElem]⟩

theorem TcpPlacesKept.of_entries (entries : two.entries = one.entries) : TcpPlacesKept tcp one two :=
  fun es read => ⟨es, entries ▸ read, rfl⟩

theorem TcpPlacesKept.trans (first : TcpPlacesKept tcp one two) (second : TcpPlacesKept tcp two three) :
    TcpPlacesKept tcp one three := fun es read => by
  obtain ⟨mid, readMid, early⟩ := first es read
  obtain ⟨last, readLast, late⟩ := second mid readMid
  exact ⟨last, readLast, late.trans early⟩

section

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

omit tcpEntries in
theorem TcpPlacesKept.of_meta (same : TcpEntriesMetaEq tcp one two) : TcpPlacesKept tcp one two := by
  intro es read
  obtain ⟨es', read', length, _⟩ := same es read
  exact ⟨es', read', length⟩

private theorem TcpPlacesKept.written {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {at_ : Usize}
    {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ next)) : TcpPlacesKept tcp one two := by
  intro es read
  obtain ⟨esRef, back0, again, lent0, view⟩ := tcpEntries one.entries
  obtain rfl := Library.ok_inj (again.symm.trans read)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent0.symm.trans lent)
  have length : (esRef.set_opt at_ next).length = esRef.length := by simp [Slice.length]
  exact ⟨_, wrote ▸ view _ length, length⟩

theorem tcpPlacesKept_frame (one : TcpSocks) : TcpEntryFrame tcp (TcpPlacesKept tcp one) where
  same kept same := kept.trans (.of_entries same)
  forgot rooms kept := kept.trans (.of_meta (roomsForgot_metaEq tcpEntries rooms))
  written kept lent _ := kept.trans (.written tcpEntries lent rfl)

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

/-- A poll keeps it. -/
theorem tcpSeated_frame {start : Nat} (memory : StackEffect.StorageSliceVec.TcpMemoryLaws tcp) : TcpRowsFrame tcp start (TcpSeated tcp) where
  phase held _ entries seated := seated.step held.holders.seats (.of_meta entries)
  settled := by
    rintro _ _ _ ⟨_, settled, ⟨_, entries⟩ | ⟨_, _, _, lent, wrote⟩⟩ seated
    · exact seated.step (settled.seats laws memory) (.of_entries entries)
    · exact seated.step (settled.seats laws memory) (.written tcpEntries lent wrote)

end

/-- A socket set on a TCP layer that `Tcp::new` made. -/
theorem tcpSeated_of_new (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {id : U32} {config : fictionet_layer_tcp.memory.Config} {arenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {fresh host : fictionet_layer_tcp.Tcp TM B G C O}
    {entries : TE} {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (start : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst fresh host cookieKey)
    (new : sockets.SocketSet.new tcp udp id (host, entries) (udpLayer, udpEntries) = ok (.Ok ss)) :
    TcpSeated tcp ss.tcp := by
  have same := (socket_set_new_fields new).tcpHostEq
  obtain ⟨_, _, _, _, tcpRows, top, _, _, made, madeU, reset, _, again, width, _, _, _, _, _, _, rfl⟩ :=
    StackEffect.socketSet_new_ok_iff.mp new
  obtain ⟨_, places, readFresh, counted, length, _⟩ := StackEffect.tcpSockets_entries_match_true tcpEntries reset
  obtain rfl : tcpRows = places := Library.ok_inj (again.symm.trans counted)
  rw [StackEffect.tcpSockets_rows_eq] at counted
  refine ⟨fun es read i _ here => ?_, tcpRows, _, counted, readFresh, length, ?_⟩
  swap
  · rw [row_u32_cast_back width, U32.cast_Usize_val_eq]
    exact Nat.le_of_lt top.hBounds
  obtain rfl := Library.ok_inj (read.symm.trans readFresh)
  dsimp only at same ⊢
  rw [same] at counted ⊢
  refine TcpLayerTopJoin.fresh_rows_seated rows start installed counted ?_
  rw [← length]
  exact (List.getElem?_eq_some_iff.mp here).1

end StackGlue.Poll
