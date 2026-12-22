import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollReturnsPathMtu
import StackProofs.Top.Glue.PollReturnsUdpReceive
import StackProofs.Top.Glue.PollPublicUdpSplitSendBytes
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.UdpStackHoldsRead

/-! # The three sends of a UDP socket return

`send_slice`, `send_room` and `send_written`, with any length, `usize::MAX` too: a length that the
queue cannot hold has no place, and the call answers so. A place that the queue gives lies in its
storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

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
    refine ⟨view.start, fun m at_ => ?_⟩
    have held : 0 < es.length := by have := view.len; omega
    have slot := view.slots 0 held
    rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, Option.mem_def] at *
    rw [at_, Option.some.injEq] at slot
    have := UdpRing.layout_bounds view.layout (UdpQueue.run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst slot
    simp only [UdpQueue.run] at this
    omega
  obtain ⟨place, run, _⟩ := UdpLayerRfc.place_spec refM mutM refP mutP q len met pay view.hmeta view.hpay
    view.room first (UdpQueue.layout_tail view.layout)
  exact ⟨place, run⟩

private theorem source_of_returns (row : Socket M P) (address : addresses.Address) :
    ∃ check, Socket.source_of refM mutM refP mutP row address = ok check := by
  have bound := fun a => UdpEffect.bound_to_eq (some a) address
  obtain ⟨zero, unspecified⟩ : ∃ b, fictionet_layer_udp.unspecified address = ok b := by
    unfold fictionet_layer_udp.unspecified
    cases address <;> (simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩)
  unfold Socket.source_of
  cases address with
  | V6 _ =>
    cases row.bootstrap <;> cases at_ : row.address <;>
      simp only [unspecified, bound, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> split <;> exact ⟨_, rfl⟩
  | V4 a =>
    by_cases none_ : core.num.U32.from_be_bytes a = 0#u32 <;> cases row.bootstrap <;> cases at_ : row.address <;>
      simp only [unspecified, bound, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lift, none_] <;>
      first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)

private theorem ends_of_returns (row : Socket M P) (to_ : sockets.udp.UdpTo) (size : Usize) (limits : Usize × Usize) :
    ∃ ends, sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits = ok ends := by
  have source := source_of_returns (refM := refM) (mutM := mutM) (refP := refP) (mutP := mutP) row
  obtain ⟨limit4, limit6⟩ := limits
  unfold sockets.udp_calls.ends_of
  split
  · exact ⟨_, rfl⟩
  cases to_.remote.address with
  | V4 r | V6 r =>
    simp only [lift, Std.bind_ok]
    split
    · exact ⟨_, rfl⟩
    simp only [uncurry_apply_pair]
    split
    · exact ⟨_, rfl⟩
    cases to_.local with
    | none =>
      cases row.address with
      | none => exact ⟨_, rfl⟩
      | some a => cases a <;> exact ⟨_, rfl⟩
    | some a =>
      obtain ⟨_, check⟩ := source a
      cases a <;> first | exact ⟨_, rfl⟩ | (simp only [check, Std.bind_ok]; exact ⟨_, rfl⟩)

end Queue

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The send check returns where `holds_source` does. -/
private theorem unheld_returns {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (source : ∀ loc, ∃ held, Stack.holds_source st loc = ok held) (loc : addresses.Address) :
    ∃ u, sockets.udp_calls.unheld st loc = ok u := by
  obtain ⟨held, run⟩ := source loc
  unfold sockets.udp_calls.unheld
  rw [unspecified_eq, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · rw [run, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem udpSockets_send_slice_returns (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) (data : Slice U8)
    (to_ : sockets.udp.UdpTo) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (path : ∃ mtu, Stack.path_mtu st to_.remote.address = ok mtu)
    (source : ∀ loc, ∃ held, Stack.holds_source st loc = ok held) :
    ∃ answer, sockets.udp_calls.UdpSockets.send_slice udp table st handle data to_ = ok answer := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, selected, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · simp [refused]
  obtain ⟨entries, _, _, borrow, _⟩ := entriesLaw table.entries
  obtain ⟨found, _, rowAt, place⟩ := storage.rows.1 table.udp.rows slot
  simp only [selected, Std.bind_ok, borrow, uncurry_apply_pair, core.slice.Slice.get_mut]
  cases entries[slot]? with
  | none => exact ⟨_, rfl⟩
  | some entry =>
    obtain ⟨limits, limitsAt⟩ := limits_to_returns (udp := udp) table entry.df_mode path
    have limitsAt' : ∀ t, sockets.udp_calls.UdpSockets.limits_to udp { table with entries := t } st entry.df_mode
        to_.remote.address = ok limits := by
      intro t
      generalize entry.df_mode = mode at limitsAt ⊢
      cases mode <;> exact limitsAt
    simp only [limitsAt', place, Std.bind_ok, uncurry_apply_pair]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some row =>
      obtain ⟨_, _, _, _, view⟩ := queues slot row rowAt
      obtain ⟨ends, run⟩ := ends_of_returns
        (refM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst)
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (refP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst)
        row to_ (Slice.len data) limits
      simp only [run, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases ends with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      | Ok ends =>
        obtain ⟨loc, rem, check⟩ := ends
        obtain ⟨queued, _, push⟩ := UdpQueue.push_tx_view _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
          (UdpLayerRfc.Lawful.of_chain storage.payload) view loc rem
          to_.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data
        obtain ⟨u, unheldRun⟩ := unheld_returns source loc
        simp only [push.call, unheldRun, Std.bind_ok, uncurry_apply_pair]
        split <;> (try simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]) <;> cases u <;> cases queued <;>
          (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> exact ⟨_, rfl⟩

theorem udpSockets_send_room_returns (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) (len : Usize)
    (to_ : sockets.udp.UdpTo) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (path : ∃ mtu, Stack.path_mtu st to_.remote.address = ok mtu)
    (source : ∀ loc, ∃ held, Stack.holds_source st loc = ok held) :
    ∃ answer, sockets.udp_calls.UdpSockets.send_room udp table st handle len to_ = ok answer := by
  unfold sockets.udp_calls.UdpSockets.send_room
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, selected, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · simp [refused]
  obtain ⟨entries, _, read, borrow, _⟩ := entriesLaw table.entries
  obtain ⟨found, _, rowAt, place⟩ := storage.rows.1 table.udp.rows slot
  simp only [selected, Std.bind_ok, read, core.slice.Slice.get]
  cases entries[slot]? with
  | none => exact ⟨_, rfl⟩
  | some entry =>
    obtain ⟨limits, limitsAt⟩ := limits_to_returns (udp := udp) table entry.df_mode path
    simp only [limitsAt, Std.bind_ok, place, uncurry_apply_pair]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some row =>
      obtain ⟨_, es, met, octets, view⟩ := queues slot row rowAt
      obtain ⟨ends, run⟩ := ends_of_returns
        (refM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst)
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (refP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst)
        row to_ len limits
      simp only [run, Std.bind_ok]
      cases ends with
      | Err _ => exact ⟨_, rfl⟩
      | Ok ends =>
        obtain ⟨loc, rem, check⟩ := ends
        obtain ⟨u, unheldRun⟩ := unheld_returns source loc
        simp only [uncurry_apply_pair]
        split <;> (try simp only [unheldRun, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]) <;> cases u <;>
          (try simp only [Bool.false_eq_true, ↓reduceIte])
        all_goals try exact ⟨_, rfl⟩
        all_goals
          obtain ⟨room, placed⟩ := place_returns
            (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
            (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) view len
          simp only [placed, Std.bind_ok]
          cases room with
          | none => exact ⟨_, rfl⟩
          | some at_ =>
            have fits := (udpPlace_placement view placed).fits
            obtain ⟨last, ends_, lastVal⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := len)
              (by have := view.fitsP; omega))
            obtain ⟨first, _, cut, _⟩ := UdpLayerRfc.range_mut_spec
              ({ start := at_, «end» := last } : core.ops.range.Range Usize) octets
              (by show at_.val ≤ last.val; omega) (by show last.val ≤ octets.length; omega)
            obtain ⟨old, _, readOld, mutOld, _⟩ := storage.payload row.tx.payload
            obtain rfl := Library.ok_inj (view.hpay.symm.trans readOld)
            simp only [borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
            cases entries[slot]? <;>
              simp only [Std.bind_ok, ends_, mutOld, uncurry_apply_pair, Slice.index_mut_SliceIndexRangeUsizeSliceInst, cut] <;>
              exact ⟨_, rfl⟩

theorem udpSockets_send_written_returns (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) :
    ∃ answer, sockets.udp_calls.UdpSockets.send_written udp table handle = ok answer := by
  unfold sockets.udp_calls.UdpSockets.send_written
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨slot, _, selected, _⟩⟩ := udpSockets_lookup entriesLaw table handle
  · simp [refused]
  obtain ⟨entries, back, _, borrow, _⟩ := entriesLaw table.entries
  simp only [selected, Std.bind_ok, borrow, uncurry_apply_pair, core.slice.Slice.get_mut]
  generalize entries[slot]? = entry
  rcases entry with _ | entry
  all_goals simp only [Std.bind_ok, uncurry_apply_pair]
  on_goal 1 => obtain ⟨pending, same⟩ : ∃ pending, pending = sockets.udp.Pending.NONE := ⟨_, rfl⟩
  on_goal 2 => obtain ⟨pending, same⟩ : ∃ pending, pending = entry.pending := ⟨_, rfl⟩
  all_goals
    rw [← same]
    generalize back _ = kept
    split
    · exact ⟨_, rfl⟩
    obtain ⟨found, rowBack, rowAt, place⟩ := storage.rows.1 table.udp.rows slot
    obtain ⟨seen, _, readSeen, _⟩ := entriesLaw kept
    obtain ⟨entry, outbound⟩ : ∃ entry, sockets.udp_calls.UdpSockets.outbound udp { table with entries := kept }
        slot pending.source = ok entry := by
      unfold sockets.udp_calls.UdpSockets.outbound
      simp only [rowAt, readSeen, Std.bind_ok, core.slice.Slice.get]
      repeat' split
      all_goals exact ⟨_, rfl⟩
    simp only [outbound, Std.bind_ok, place, uncurry_apply_pair]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some row =>
      obtain ⟨_, es, met, octets, view⟩ := queues slot row rowAt
      obtain ⟨room, placed⟩ := place_returns
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) view pending.len
      dsimp only
      rw [placed, Std.bind_ok]
      cases room with
      | none => simp
      | some at_ =>
        by_cases stands : at_ = pending.place
        · obtain ⟨_, reserved⟩ := udpQueue_reserve_of_view storage.metas view placed pending.local pending.remote
            pending.port entry
          simp only [stands, ↓reduceIte, Std.bind_ok, reserved, uncurry_apply_pair]
          exact ⟨_, rfl⟩
        · simp only [stands, ↓reduceIte, Std.bind_ok, Bool.false_eq_true]
          exact ⟨_, rfl⟩

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicReached.udpSendSlice_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (data : Slice U8) (to_ : sockets.udp.UdpTo) :
    (PublicAsk.udpSendSlice handle minted data to_ : PublicAsk p).Returns before := by
  obtain ⟨⟨answer, next⟩, run⟩ :=
    udpSockets_send_slice_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle data to_
      before.ifaceState.stack (path_mtu_returns reached.ipRead _) (holds_source_returns reached.ipRead)
  exact ⟨answer, next, run⟩

/-- For every length. -/
theorem PublicReached.udpSendRoom_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (len : Usize) (to_ : sockets.udp.UdpTo) :
    (PublicAsk.udpSendRoom handle minted len to_ : PublicAsk p).Returns before := by
  obtain ⟨⟨answer, back⟩, run⟩ :=
    udpSockets_send_room_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle len to_
      before.ifaceState.stack (path_mtu_returns reached.ipRead _) (holds_source_returns reached.ipRead)
  exact ⟨answer, back, run⟩

theorem PublicReached.udpSendWritten_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.udpSendWritten handle minted : PublicAsk p).Returns before := by
  obtain ⟨⟨answer, next⟩, run⟩ :=
    udpSockets_send_written_returns p.storage.udpLayer p.storage.udpEntries reached.udpQueuesRead handle
  exact ⟨answer, next, run⟩

#print axioms PublicReached.udpSendSlice_returns
#print axioms PublicReached.udpSendRoom_returns
#print axioms PublicReached.udpSendWritten_returns

end StackGlue.Poll
