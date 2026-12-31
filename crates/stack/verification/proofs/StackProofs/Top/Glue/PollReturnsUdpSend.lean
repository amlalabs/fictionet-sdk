import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollReaches
import StackProofs.Top.Glue.PollReturnsPathMtu
import StackProofs.Top.Glue.PollReturnsUdpReceive
import StackProofs.Top.Glue.PollPublicUdpSplitSendBytes
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.UdpStackHoldsRead

/-! # The three sends of a UDP socket return

`send_slice`, `send_room` and `send_written`, with any length, `usize::MAX` too: a length that the
queue cannot hold has no place, and the call answers so. A place that the queue gives lies in its
storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Queue

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- A well-formed queue answers for every length. -/
private theorem place_returns {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View refM refP q es met pay) (len : Usize) :
    ∃ place, Queue.place refM mutM refP mutP q len = ok place := by
  have first : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro some_
    have held : 0 < es.length := by have := view.len; omega
    have start := view.start (view.entries held)
    refine ⟨start, fun m at_ => ?_⟩
    have slot := view.slots 0 held
    rw [Nat.add_zero, Nat.mod_eq_of_lt start, Option.mem_def] at *
    rw [at_, Option.some.injEq] at slot
    have := UdpRing.layout_bounds view.layout (UdpQueue.run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst slot
    simp only [UdpQueue.run] at this
    omega
  obtain ⟨place, run, _⟩ := UdpLayerRfc.place_spec refM mutM refP mutP q len met pay view.hmeta view.hpay
    view.room first (UdpQueue.layout_tail view.layout)
  exact ⟨place, run⟩

private theorem source_of_returns (row : Socket M P) (address : addresses.Address) (source4 : U32)
    (source6 : U128) : ∃ check, Socket.source_of refM mutM refP mutP row address source4 source6 = ok check := by
  have bound := fun a => UdpEffect.bound_to_eq (some a) address
  unfold Socket.source_of
  cases address with
  | V6 _ =>
    cases row.bootstrap <;> cases at_ : row.address <;>
      simp only [bound, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, interface_source, lift] <;> split <;> exact ⟨_, rfl⟩
  | V4 a =>
    by_cases none_ : core.num.U32.from_be_bytes a = 0#u32 <;> cases row.bootstrap <;> cases at_ : row.address <;>
      simp only [bound, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, interface_source, lift, none_] <;>
      first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)

private theorem ends_of_returns (row : Socket M P) (to_ : sockets.udp.UdpTo) (size : Usize) (limits : Usize × Usize)
    (sources : U32 × U128) :
    ∃ ends, sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits sources = ok ends := by
  have source := source_of_returns (refM := refM) (mutM := mutM) (refP := refP) (mutP := mutP) row
  obtain ⟨limit4, limit6⟩ := limits
  obtain ⟨source4, source6⟩ := sources
  unfold sockets.udp_calls.ends_of
  split
  · exact ⟨_, rfl⟩
  cases to_.remote.address with
  | V4 r | V6 r =>
    simp only [lift, Std.bind_ok, uncurry_apply_pair]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    cases to_.local with
    | none =>
      cases row.address with
      | none => exact ⟨_, rfl⟩
      | some a => cases a <;> exact ⟨_, rfl⟩
    | some a =>
      obtain ⟨_, check⟩ := source a source4 source6
      cases a <;> first | exact ⟨_, rfl⟩ | (simp only [check, Std.bind_ok]; exact ⟨_, rfl⟩)

end Queue

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `ends_now` returns where the limits, the source check and the search for a way do. -/
private theorem ends_now_returns (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) (table : UdpSocks)
    (slot : Usize) (mode : fictionet_interface_datagrams.DfMode) (to_ : sockets.udp.UdpTo) (len : Usize)
    {im : IpMemory} {st : stackOn! lm im}
    (limited : ∃ limits, sockets.udp_calls.limits_to lm.mem im.mem st mode to_.remote.address len = ok limits)
    (source : ∀ loc, ∃ u, sockets.udp_calls.unheld lm.mem im.mem st loc = ok u)
    (way : ∀ loc remote, ∃ reaches, Stack.reaches lm.mem im.mem st loc remote = ok reaches)
    (configured : st.ip.host.six.len.val ≤ 8) :
    ∃ answer, UdpEndsNow udp table st slot mode to_ len answer := by
  obtain ⟨limits, limitsAt⟩ := limited
  obtain ⟨found, _, read, _⟩ := storage.rows.1 table.udp.rows slot
  cases found with
  | none => exact ⟨_, .noRow limitsAt read⟩
  | some row =>
    obtain ⟨given, sourced⟩ := sourced_returns configured row.address row.bootstrap to_
    obtain ⟨ends, run⟩ := ends_of_returns
      (refM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst)
      (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
      (refP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst)
      (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) row
      { to_ with «local» := given } len limits (table.udp.source4, table.udp.source6)
    have found : udpSendEnds udp table st mode row to_ len = ok ends := by
      unfold udpSendEnds udpEndsFrom
      rw [limitsAt, Std.bind_ok, sourced, Std.bind_ok]
      exact run
    cases ends with
    | Err _ => exact ⟨_, .ends read found⟩
    | Ok ends =>
      obtain ⟨goes, judged⟩ := udpMayGo_returns (bootstrap := row.bootstrap) (source ends.1) (way ends.1 _)
      cases goes with
      | false => exact ⟨_, .source read found judged⟩
      | true => exact ⟨_, .taken read found judged⟩

theorem udpSockets_send_slice_returns {im : IpMemory} (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) (data : Slice U8)
    (to_ : sockets.udp.UdpTo) (i : ifaceOn! lm im)
    (limited : ∀ mode remote len, ∃ limits, sockets.udp_calls.limits_to lm.mem im.mem i.stack mode remote len = ok limits)
    (source : ∀ loc, ∃ u, sockets.udp_calls.unheld lm.mem im.mem i.stack loc = ok u)
    (way : ∀ loc remote, ∃ reaches, Stack.reaches lm.mem im.mem i.stack loc remote = ok reaches)
    (configured : i.stack.ip.host.six.len.val ≤ 8) :
    ∃ answer, sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem table i handle data to_ = ok answer := by
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, named, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · exact ⟨_, udpSockets_send_slice_of_stale refused⟩
  obtain ⟨entries, _, readEs, mutEs, _⟩ := entriesLaw table.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  obtain ⟨_, readEs', here⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  obtain ⟨judged, now⟩ := ends_now_returns storage table slot entry.df_mode to_ (Slice.len data) (limited ..) source way configured
  cases judged with
  | Err _ => exact ⟨_, udpSockets_send_slice_of_refused named mutEs here now⟩
  | Ok ends =>
    obtain ⟨loc, check⟩ := ends
    cases now with
    | @taken row _ read found goes =>
      obtain ⟨_, _, readRow, mutRow⟩ := storage.rows.1 table.udp.rows slot
      obtain rfl := Library.ok_inj (read.symm.trans readRow)
      obtain ⟨_, _, _, _, view⟩ := queues slot row read
      obtain ⟨_, _, ran, _⟩ := UdpLayerTop.push_joins _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
        (UdpLayerRfc.Lawful.of_chain storage.payload) view loc
        to_.remote.address to_.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data
      exact ⟨_, udpSockets_send_slice_of_push named mutEs here (.taken read found goes) mutRow ran⟩

theorem udpSockets_send_room_returns {im : IpMemory} (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) (len : Usize)
    (to_ : sockets.udp.UdpTo) (i : ifaceOn! lm im)
    (limited : ∀ mode remote len, ∃ limits, sockets.udp_calls.limits_to lm.mem im.mem i.stack mode remote len = ok limits)
    (source : ∀ loc, ∃ u, sockets.udp_calls.unheld lm.mem im.mem i.stack loc = ok u)
    (way : ∀ loc remote, ∃ reaches, Stack.reaches lm.mem im.mem i.stack loc remote = ok reaches)
    (configured : i.stack.ip.host.six.len.val ≤ 8) :
    ∃ answer, sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem table i handle len to_ = ok answer := by
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, named, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · obtain ⟨_, run, _⟩ := udpSockets_send_room_of_stale (i := i) (len := len) (to_ := to_) refused
    exact ⟨_, run⟩
  obtain ⟨entries, _, readEs, _, _⟩ := entriesLaw table.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  obtain ⟨judged, now⟩ := ends_now_returns storage table slot entry.df_mode to_ len (limited ..) source way configured
  cases judged with
  | Err _ =>
    obtain ⟨_, run⟩ := udpSockets_send_room_of_refused entriesLaw selected now
    exact ⟨_, run⟩
  | Ok ends =>
    cases now with
    | @taken row _ read found goes =>
      obtain ⟨_, es, met, octets, view⟩ := queues slot row read
      obtain ⟨room, placed⟩ := place_returns
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) view len
      cases room with
      | none =>
        obtain ⟨_, run⟩ := udpSockets_send_room_of_full storage.rows entriesLaw selected read (.taken read found goes) placed
        exact ⟨_, run⟩
      | some _ =>
        obtain ⟨_, _, run⟩ := udpSockets_send_room_of_fits storage entriesLaw read view selected found goes placed
        exact ⟨_, run⟩

theorem udpSockets_send_written_returns {im : IpMemory} (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle)
    (i : ifaceOn! lm im)
    (limited : ∀ mode remote len, ∃ limits, sockets.udp_calls.limits_to lm.mem im.mem i.stack mode remote len = ok limits)
    (source : ∀ loc, ∃ u, sockets.udp_calls.unheld lm.mem im.mem i.stack loc = ok u)
    (way : ∀ loc remote, ∃ reaches, Stack.reaches lm.mem im.mem i.stack loc remote = ok reaches)
    (configured : i.stack.ip.host.six.len.val ≤ 8) :
    ∃ answer, sockets.udp_calls.UdpSockets.send_written udp lm.mem im.mem table i handle = ok answer := by
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, named, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · exact ⟨_, udpSockets_send_written_of_stale refused⟩
  obtain ⟨entries, _, readEs, _, _⟩ := entriesLaw table.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  by_cases reserved : entry.pending.len = core.num.Usize.MAX
  · obtain ⟨_, run⟩ := udpSockets_send_written_of_none (i := i) entriesLaw selected reserved
    exact ⟨_, run⟩
  obtain ⟨found, _, read, _⟩ := storage.rows.1 table.udp.rows slot
  cases found with
  | none =>
    obtain ⟨_, run⟩ := udpSockets_send_written_of_noRow (i := i) entriesLaw selected reserved read
    exact ⟨_, run⟩
  | some row =>
    obtain ⟨_, es, met, octets, view⟩ := queues slot row read
    obtain ⟨room, placed⟩ := place_returns
      (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
      (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) view entry.pending.len
    by_cases stands : room = some entry.pending.place
    · subst stands
      obtain ⟨judged, now⟩ := ends_now_returns storage table slot entry.df_mode entry.pending.to entry.pending.len
        (limited ..) source way configured
      cases judged with
      | Err _ =>
        obtain ⟨_, run⟩ := udpSockets_send_written_of_refused entriesLaw selected reserved read placed now
        exact ⟨_, run⟩
      | Ok ends =>
        obtain ⟨loc, check⟩ := ends
        have allowed := match now with | .taken _ found _ => udpSplitEnds_allowed (udpSendEnds_taken found)
        obtain ⟨_, taken⟩ := udpQueue_reserve_of_view storage.metas storage.payload view placed loc
          entry.pending.to.remote.address entry.pending.to.remote.port
          (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) allowed
        obtain ⟨_, run⟩ := udpSockets_send_written_of_reserve storage entriesLaw selected reserved read placed now taken
        exact ⟨_, run⟩
    · obtain ⟨_, run⟩ := udpSockets_send_written_of_moved (i := i) entriesLaw selected reserved read placed stands
      exact ⟨_, run⟩

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

private theorem PublicReached.limits_returns (reached : PublicReached p before model)
    (mode : fictionet_interface_datagrams.DfMode) (remote : addresses.Address) (len : Usize) :
    ∃ limits, sockets.udp_calls.limits_to p.link.mem p.ip.mem before.ifaceState.stack mode remote len = ok limits :=
  have home := reached.turnsBack_returns remote _
  limits_to_returns mode len (path_mtu_returns reached.ipRead _) home (max_sizes_returns reached.ipRead _ _ _ home)

theorem PublicReached.udpSendSlice_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (data : Slice U8) (to_ : sockets.udp.UdpTo) :
    (PublicAsk.udpSendSlice handle minted data to_ : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_send_slice]
  obtain ⟨⟨answer, next⟩, run⟩ :=
    udpSockets_send_slice_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle data to_
      before.ifaceState reached.limits_returns (unheld_returns reached.ipRead)
      (fun _ _ => ⟨_, reached.reaches_eq ..⟩)
      reached.ipRead.bounds.sixLen
  exact ⟨answer, next, run⟩

/-- For every length. -/
theorem PublicReached.udpSendRoom_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (len : Usize) (to_ : sockets.udp.UdpTo) :
    (PublicAsk.udpSendRoom handle minted len to_ : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_send_room]
  obtain ⟨⟨answer, back⟩, run⟩ :=
    udpSockets_send_room_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle len to_
      before.ifaceState reached.limits_returns (unheld_returns reached.ipRead)
      (fun _ _ => ⟨_, reached.reaches_eq ..⟩)
      reached.ipRead.bounds.sixLen
  exact ⟨answer, back, run⟩

theorem PublicReached.udpSendWritten_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.udpSendWritten handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.udp_view_send_written]
  obtain ⟨⟨answer, next⟩, run⟩ :=
    udpSockets_send_written_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle
      before.ifaceState reached.limits_returns (unheld_returns reached.ipRead)
      (fun _ _ => ⟨_, reached.reaches_eq ..⟩)
      reached.ipRead.bounds.sixLen
  exact ⟨answer, next, run⟩

#print axioms PublicReached.udpSendSlice_returns
#print axioms PublicReached.udpSendRoom_returns
#print axioms PublicReached.udpSendWritten_returns

end StackGlue.Poll
