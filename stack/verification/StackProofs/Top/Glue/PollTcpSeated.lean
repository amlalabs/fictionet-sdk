import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollTcpFreeUnnamedPolls
import TcpLayer.Top.Join.FreshRows
import TcpLayer.Top.Join.SeatsKept

/-! # The place of every TCP entry has a row

`Tcp::new` refuses a table with an empty place, `SocketSet::new` takes as many entries as the table has
places, and no step takes a row out or changes the number of entries. A settlement answers for a row, so
`remove` frees the entry of a socket that holds no connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (SeatsKept settle_seats)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two three : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

def TcpSeated (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∀ (i : Usize) e, es[i]? = some e → ∃ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ts.host i row

/-- The table has as many entries as before. -/
def TcpPlacesKept (tcp : sockets.TcpMemory TM TE B G C O) (one two : TcpSocks) : Prop :=
  ∀ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' →
    ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es ∧ es'.length = es.length

/-- The frame. -/
theorem TcpSeated.step (seated : TcpSeated tcp one)
    (seats : SeatsKept tcp.fictionet_layer_tcpmemoryMemoryInst one.host two.host) (places : TcpPlacesKept tcp one two) :
    TcpSeated tcp two := by
  intro es' read' i e' here'
  obtain ⟨es, read, length⟩ := places es' read'
  have inside : i.val < es.val.length := by
    have : i.val < es'.val.length := (List.getElem?_eq_some_iff.mp here').1
    have : es'.val.length = es.val.length := length
    omega
  obtain ⟨row, held⟩ := seated es read i (es.val[i.val]'inside)
    (by rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem inside)
  exact seats i row held

theorem TcpSeated.same (seated : TcpSeated tcp one) (host : two.host = one.host) (entries : two.entries = one.entries) :
    TcpSeated tcp two := by
  unfold TcpSeated
  rw [host, entries]
  exact seated

theorem TcpPlacesKept.of_entries (entries : two.entries = one.entries) : TcpPlacesKept tcp one two :=
  fun es read => ⟨es, entries ▸ read, rfl⟩

theorem TcpPlacesKept.trans (first : TcpPlacesKept tcp one two) (second : TcpPlacesKept tcp two three) :
    TcpPlacesKept tcp one three := fun es read => by
  obtain ⟨mid, readMid, late⟩ := second es read
  obtain ⟨start, readStart, early⟩ := first mid readMid
  exact ⟨start, readStart, late.trans early⟩

section

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem TcpPlacesKept.of_meta (same : TcpEntriesMetaEq tcp one two) : TcpPlacesKept tcp one two := by
  intro es' read'
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨es'', read'', length, _⟩ := same es read
  obtain rfl := Library.ok_inj (read''.symm.trans read')
  exact ⟨es, read, length⟩

private theorem TcpPlacesKept.written {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {at_ : Usize}
    {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ next)) : TcpPlacesKept tcp one two := by
  intro es' read'
  obtain ⟨esRef, back0, read, lent0, view⟩ := tcpEntries one.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent0.symm.trans lent)
  have length : (esRef.set_opt at_ next).length = esRef.length := by simp [Slice.length]
  rw [wrote, view _ length] at read'
  obtain rfl := Library.ok_inj read'
  exact ⟨esRef, read, length⟩

theorem tcpPlacesKept_frame (one : TcpSocks) : TcpSettingsFrame tcp (TcpPlacesKept tcp one) where
  same kept entries := kept.trans (.of_entries entries)
  written kept lent wrote _ := kept.trans (.written tcpEntries lent wrote)

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

private theorem TcpSeated.pull_reports (seated : TcpSeated tcp one) {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two)) : TcpSeated tcp two :=
  seated.step (tcp_pull_reports_numbered laws run).seats (.of_meta tcpEntries (tcpSockets_pull_reports_metaEq tcpEntries run).2.2)

private theorem TcpSeated.walk {rows i : Usize} (walk : StackEffect.Swept tcp rows i one two)
    (seated : TcpSeated tcp one) : TcpSeated tcp two := by
  induction walk with
  | over => exact seated
  | stays _ _ _ _ ih => exact ih seated
  | owes _ _ _ settle _ ih => exact ih (seated.step (settle_seats laws settle) (.of_entries rfl))
  | frees _ _ _ settle lent _ ih => exact ih (seated.step (settle_seats laws settle) (.written tcpEntries lent rfl))

private theorem TcpSeated.settle_pending {reported : Bool} (seated : TcpSeated tcp one)
    (run : sockets.tcp.TcpSockets.settle_pending tcp one = ok (reported, two)) : TcpSeated tcp two := by
  obtain ⟨_, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  have seated := TcpSeated.walk tcpEntries laws walk (seated.pull_reports tcpEntries laws pull)
  rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact seated.same rfl rfl

/-- A poll keeps it. -/
theorem TcpTablePolled.seated {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after) (seated : TcpSeated tcp one) : TcpSeated tcp after.tcp := by
  have phases {two} (kept : TcpSocketsPolled tcp reads one two) : TcpSeated tcp two :=
    seated.step (kept.numbers laws).seats (.of_meta tcpEntries kept.entries)
  cases moved with
  | polled kept => exact phases kept
  | swept kept sweep =>
    rcases finish_egress_poll_tcp sweep with ⟨host, entries⟩ | ⟨_, host, entries, _, settle⟩
    · exact (phases kept).same host entries
    · exact ((phases kept).same host entries).settle_pending tcpEntries laws settle

end

/-- A socket set on a TCP layer that `Tcp::new` made. -/
theorem tcpSeated_of_new (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {id : U32} {config : fictionet_layer_tcp.memory.Config} {arenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {fresh host : fictionet_layer_tcp.Tcp TM B G C O}
    {entries : TE} {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (start : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst fresh host cookieKey)
    (new : sockets.SocketSet.new tcp udp id (host, entries) (udpLayer, udpEntries) caps = ok (.Ok ss)) :
    TcpSeated tcp ss.tcp := by
  have same := (socket_set_new_fields new).tcpHostEq
  obtain ⟨_, _, _, _, _, _, _, _, made, madeU, reset, _, _, _, _, _, _, _, rfl⟩ := StackEffect.socketSet_new_ok_iff.mp new
  obtain ⟨_, places, readFresh, counted, length, _⟩ := StackEffect.tcpSockets_entries_match_true tcpEntries reset
  intro es read i _ here
  obtain rfl := Library.ok_inj (read.symm.trans readFresh)
  rw [StackEffect.tcpSockets_rows_eq] at counted
  dsimp only at same ⊢
  rw [same] at counted ⊢
  refine TcpLayerTopJoin.fresh_rows_seated rows start installed counted ?_
  rw [← length]
  exact (List.getElem?_eq_some_iff.mp here).1

end StackGlue.Poll
