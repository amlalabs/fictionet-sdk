import UdpLayer.Top.QueueRoom
import UdpLayer.Top.QueueSizesKept
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource
import UdpLayer.Top.SendQueue

/-! # What `UdpSockets.send_slice` does

A call that finds its socket takes the socket's reservation away, whatever it then answers. The
datagram is judged by `ends_now`, and pushed to the row's send queue when it may go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- The entry once `send_slice` took its reservation away. -/
abbrev udpEntryGivenUp (entry : sockets.UdpEntry) : sockets.UdpEntry :=
  udpEntryReserved entry { entry.pending with len := core.num.Usize.MAX }

/-- The options of a datagram that has none. -/
abbrev noOptions : Slice U8 := Array.to_slice (Std.Array.empty U8)

/-- `Queue.push` of `data` on the row's send queue, for a datagram without options to `to_` from `loc`. -/
abbrev udpSlicePush (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) (entry : sockets.UdpEntry)
    (to_ : sockets.udp.UdpTo) (loc : addresses.Address) (check : SourceCheck) (data : Slice U8) :
    Result (Bool × Queue U P) :=
  Queue.push (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.tx loc to_.remote.address to_.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode .NONE)
    noOptions data

/-- What one `send_slice` answered, and the table it left. A call that finds its socket takes the socket's
reservation away, whatever it then answers. -/
inductive UdpSendSliceCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    {im : IpMemory} (st : stackOn! lm im) (handle : sockets.UdpHandle) (data : Slice U8)
    (to_ : sockets.udp.UdpTo) : core.result.Result Unit sockets.udp.UdpSendError → UdpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
      UdpSendSliceCall udp before st handle data to_ (.Err .InvalidHandle) before
  /-- Native code refuses the datagram now. No row changes. -/
  | refused {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {pending : sockets.udp.Pending}
      {why : sockets.udp.UdpSendError} (selected : UdpSplitEntryAt udp before handle slot entry)
      (now : UdpSendRefused udp before st slot entry to_ (Slice.len data) why)
      (none_ : pending.len = core.num.Usize.MAX)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry (udpEntryReserved entry pending))
      (kept : UdpRoomRefused udp { before with entries := after.entries } after) :
      UdpSendSliceCall udp before st handle data to_ (.Err why) after
  /-- The send queue has no run for the octets, or no entry, free. No row changes. -/
  | full {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {pending : sockets.udp.Pending}
      {row : Socket U P} {ends : addresses.Address × SourceCheck} {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (found : udpSendEnds udp before st entry.df_mode row to_ (udpWhole entry (Slice.len data)) = ok (.Ok ends))
      (full : udpSplitPlace udp row (udpWhole entry (Slice.len data)) = ok none)
      (none_ : pending.len = core.num.Usize.MAX)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry (udpEntryReserved entry pending))
      (kept : UdpRoomRefused udp { before with entries := after.entries } after)
      (room : udpNoRoom udp row.tx (udpWhole entry (Slice.len data)) = ok why) :
      UdpSendSliceCall udp before st handle data to_ (.Err why) after
  /-- The datagram is queued, last in its row, with the socket's options for this remote and behind them the octets
  of `data`. No other field of the row changes. -/
  | queued {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {pending : sockets.udp.Pending}
      {row : Socket U P} {tx : Queue U P} {loc : addresses.Address} {check : SourceCheck}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (found : udpSendEnds udp before st entry.df_mode row to_ (udpWhole entry (Slice.len data)) =
        ok (.Ok (loc, check)))
      (goes : udpMayGo st row.bootstrap to_.remote.address (loc, check) = ok true)
      (front : (udpFront entry.ip_options entry.ip_options.count).length = entry.ip_options.count.len.val)
      (pushed : ∀ {es met pay}, UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
        UdpLayerTop.SendOut (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es pay loc to_.remote.address to_.remote.port
          (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode entry.ip_options.count)
          (udpWhole entry (Slice.len data))
          (udpFront entry.ip_options entry.ip_options.count ++ data.val) true tx)
      (sizes : UdpQueue.SameSizes (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx)
      (rows : UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx })
      (none_ : pending.len = core.num.Usize.MAX)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry (udpEntryReserved entry pending))
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries })
      (go : UdpOptionsGo entry.ip_options to_.remote.address) :
      UdpSendSliceCall udp before st handle data to_ (.Ok ()) after

private theorem count_zero (count : U8) : (UScalar.cast .Usize count != 0#usize) = !decide (count = 0#u8) := by
  by_cases none_ : count = 0#u8
  · simp [none_, show UScalar.cast .Usize 0#u8 = 0#usize by scalar_tac]
  · simp [none_, show UScalar.cast .Usize count ≠ 0#usize by scalar_tac]

section Runs

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo} {im : IpMemory} {i : ifaceOn! lm im}

/-- A handle that names no socket changes nothing. -/
theorem udpSockets_send_slice_of_stale
    (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
    sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ =
      ok (.Err .InvalidHandle, before) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  rw [refused, Std.bind_ok]

variable {slot : Usize} {entry : sockets.UdpEntry} {es : Slice sockets.UdpEntry}
  {entriesBack : Slice sockets.UdpEntry → UE}

/-- A datagram without options that native code refuses now writes the entry alone. -/
theorem udpSockets_send_slice_of_refused {why : sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (mutEs : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (es, entriesBack))
    (here : es[slot]? = some entry) (plain : entry.ip_options.count.len = 0#u8)
    (now : UdpEndsNow udp before i.stack slot entry.df_mode to_ (Slice.len data) (.Err why)) :
    sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ =
      ok (.Err why, { before with entries := entriesBack (es.set_opt slot (some (udpEntryGivenUp entry))) }) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  simp only [named, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, fictionet_layer_ip.options4.SendOptions.impl.count,
    fictionet_interface_datagrams.Leading.octets, count_zero, plain, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ends_now_entries, ends_now_iff.2 now, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    Std.bind_tc_ok]
  rfl

variable {row : Socket U P} {rowBack : Option (Socket U P) → Rows} {loc : addresses.Address} {check : SourceCheck} {tx : Queue U P}

/-- A datagram without options that may go is pushed. -/
theorem udpSockets_send_slice_of_push
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (mutEs : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (es, entriesBack))
    (here : es[slot]? = some entry) (plain : entry.ip_options.count.len = 0#u8)
    (now : UdpEndsNow udp before i.stack slot entry.df_mode to_ (Slice.len data) (.Ok (loc, check)))
    (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
    (push : udpSlicePush udp row entry to_ loc check data = ok (true, tx)) :
    sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ =
      ok (.Ok (), { before with
        udp := { before.udp with rows := rowBack (some { row with tx := tx }) },
        entries := entriesBack (es.set_opt slot (some (udpEntryGivenUp entry))) }) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  simp only [named, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, fictionet_layer_ip.options4.SendOptions.impl.count,
    fictionet_interface_datagrams.Leading.octets, count_zero, plain, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ends_now_entries, ends_now_iff.2 now, core.result.Result.Insts.CoreOpsTry.branch, mutRow,
    lift, push]
  rfl

/-- When the queue takes none, it says why. -/
theorem udpSockets_send_slice_of_full {why : sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (mutEs : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (es, entriesBack))
    (here : es[slot]? = some entry) (plain : entry.ip_options.count.len = 0#u8)
    (now : UdpEndsNow udp before i.stack slot entry.df_mode to_ (Slice.len data) (.Ok (loc, check)))
    (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
    (push : udpSlicePush udp row entry to_ loc check data = ok (false, row.tx))
    (room : udpNoRoom udp row.tx (Slice.len data) = ok why) :
    sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ =
      ok (.Err why, { before with
        udp := { before.udp with rows := rowBack (some row) },
        entries := entriesBack (es.set_opt slot (some (udpEntryGivenUp entry))) }) := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  simp only [named, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, fictionet_layer_ip.options4.SendOptions.impl.count,
    fictionet_interface_datagrams.Leading.octets, count_zero, plain, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ends_now_entries, ends_now_iff.2 now, core.result.Result.Insts.CoreOpsTry.branch, mutRow,
    lift, push, room]
  rfl

/-- The datagram of a socket with options is the one of `send_room` and `send_written`. -/
theorem udpSockets_send_slice_of_options
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (mutEs : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (es, entriesBack))
    (here : es[slot]? = some entry) (some_ : entry.ip_options.count.len ≠ 0#u8) :
    sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ =
      sockets.udp_calls.UdpSockets.send_through_room udp lm.mem im.mem
        { before with entries := entriesBack (es.set_opt slot (some (udpEntryGivenUp entry))) } i handle data to_ := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  simp only [named, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, fictionet_layer_ip.options4.SendOptions.impl.count,
    fictionet_interface_datagrams.Leading.octets, count_zero, some_, decide_false, Bool.not_false, ↓reduceIte]
  rfl

end Runs

/-- A socket without options puts none in front of a datagram. -/
theorem udp_plain {entry : sockets.UdpEntry} (plain : entry.ip_options.count.len = 0#u8) (len : Usize) :
    entry.ip_options.count = .NONE ∧ udpWhole entry len = len := by
  have none_ : entry.ip_options.count = .NONE := by
    rw [fictionet_interface_datagrams.Leading.mk.injEq, plain, DatagramsEffect.none_len]
  refine ⟨none_, UScalar.eq_of_val_eq ?_⟩
  unfold udpWhole
  rw [none_, DatagramsEffect.none_len, Library.usize_sat_add_val]
  scalar_tac

section Options

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {im : IpMemory} {i : ifaceOn! lm im} {st : stackOn! lm im}
  {before mid after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle} {data : Slice U8}
  {to_ : sockets.udp.UdpTo} {slot : Usize} {entry next last : sockets.UdpEntry} {row : Socket U P} {tx : Queue U P}

private theorem UdpSplitEntryWritten.again {first second third : UE}
    (one : UdpSplitEntryWritten udp first second slot entry next)
    (two : UdpSplitEntryWritten udp second third slot next last) :
    UdpSplitEntryWritten udp first third slot entry last := by
  obtain ⟨old, new, readOld, readNew, at_, isNew⟩ := one
  obtain ⟨new', end_, readNew', readEnd, _, isEnd⟩ := two
  obtain rfl := Library.ok_inj (readNew.symm.trans readNew')
  exact ⟨old, end_, readOld, readEnd, at_, by rw [isEnd, isNew, List.set_set]⟩

private theorem UdpSplitRowWritten.again {first second third : Rows} {other : Socket U P}
    (one : UdpSplitRowWritten udp first second slot row other) {last : Socket U P}
    (two : UdpSplitRowWritten udp second third slot other last) : UdpSplitRowWritten udp first third slot row last :=
  ⟨one.read, two.wrote, two.count.trans one.count, fun j ne => (two.other j ne).trans (one.other j ne)⟩

/-- What a queue does with a run that is filled and then reserved. -/
private theorem reserved_joined (storage : UdpStorageLaws (memOf udp)) {filled : Queue U P} {place len : Usize}
    {unit : Slice U8} {loc rem : addresses.Address} {port : U16} {out : Entry} {es : List Meta} {met : Slice Meta}
    {pay : Slice U8} (fill : UdpRoomFilled (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx filled place unit)
    (length : unit.length = len.val) (placed : udpSplitPlace udp row len = ok (some place))
    (ran : Queue.reserve (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst filled loc rem port out len = ok (some place, tx))
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay) :
    UdpLayerTop.SendOut (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es pay loc rem port out len unit.val true tx := by
  obtain ⟨pay', view', keeps⟩ := fill.keeps length view placed
  obtain ⟨size, _⟩ := fill.outside view.hpay view'.hpay
  obtain ⟨_, _, call, _, places, joined⟩ := UdpLayerTop.reserve_joins _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
    (UdpLayerRfc.Lawful.of_chain storage.payload) view' loc rem port out len
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (call.symm.trans ran))
  obtain ⟨old, met', pay'', joined⟩ := joined place rfl
  have octets : udpRunAt pay'.val place.val unit.length = unit.val := (fill.inside view'.hpay).2
  refine ⟨nofun, fun m read => places m (by rw [fill.queue]; exact read), fun _ => ⟨place, old, met', pay'', ?_⟩⟩
  exact { joined with
    pay_len := joined.pay_len.trans size
    older := joined.older.trans (List.map_congr_left fun e here => by
      unfold UdpLayerTop.waitingOf; rw [keeps e here])
    newest := by rw [joined.newest, ← length]; exact octets
    packed := size ▸ joined.packed }

/-- What a refused call and a queued one left stands also from the entry as it was before its reservation went. -/
private theorem UdpSendSliceCall.after_give_up {answer : core.result.Result Unit sockets.udp.UdpSendError} {entries : UE}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (gone : UdpSplitEntryWritten udp before.entries entries slot entry (udpEntryGivenUp entry))
    (call : UdpSendSliceCall udp { before with entries := entries } st handle data to_ answer after) :
    UdpSendSliceCall udp before st handle data to_ answer after := by
  have named : UdpSplitEntryAt udp { before with entries := entries } handle slot (udpEntryGivenUp entry) :=
    gone.selects (after := { before with entries := entries }) selected rfl
  cases call with
  | invalidHandle refused => cases Library.ok_inj (refused.symm.trans named.selected)
  | refused selected' now none_ wrote kept =>
    obtain ⟨rfl, rfl⟩ := selected'.unique named
    refine .refused selected ?_ none_ (gone.again wrote) kept
    cases now with
    | options stay => exact .options stay
    | ends go now => exact .ends go (ends_now_iff.mp (by rw [← ends_now_entries entries]; exact ends_now_iff.mpr now))
  | full selected' read found full none_ wrote kept room =>
    obtain ⟨rfl, rfl⟩ := selected'.unique named
    exact .full selected read found full none_ (gone.again wrote) kept room
  | queued selected' found goes front pushed sizes rows none_ wrote frame go =>
    obtain ⟨rfl, rfl⟩ := selected'.unique named
    exact .queued selected found goes front pushed sizes rows none_ (gone.again wrote) frame go

/-- The path of a socket with options: `send_room`, the copy and `send_written`. The octets lie in the run that
`send_room` gave, and nothing else came between, so `send_written` queues them. -/
private theorem send_through_room_call (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (selected : UdpSplitEntryAt udp before handle slot entry) (none_ : entry.pending.len = core.num.Usize.MAX)
    (ran : sockets.udp_calls.UdpSockets.send_through_room udp lm.mem im.mem before i handle data to_ = ok (answer, after)) :
    UdpSendSliceCall udp before i.stack handle data to_ answer after := by
  have stays : UdpSplitEntryWritten udp before.entries before.entries slot entry (udpEntryReserved entry entry.pending) := by
    obtain ⟨es, read, here⟩ := selected.read
    exact ⟨es, es, read, read, here, by
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.1 here
      exact is ▸ (List.set_getElem_self inside).symm⟩
  unfold sockets.udp_calls.UdpSockets.send_through_room at ran
  obtain ⟨⟨room, back⟩, given, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases room with
  | Err why =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    have call := udpSockets_send_room_call storage entriesLaw given data nofun
    change UdpSendRoomCall _ _ _ _ _ _ _ _ (back (.Err why)) at call
    generalize back (.Err why) = after at call ⊢
    cases call with
    | invalidHandle refused => exact .invalidHandle refused
    | refused selected' now kept =>
      obtain ⟨rfl, rfl⟩ := selected'.unique selected
      have same_ : after.entries = before.entries := by rw [kept.frame]
      exact .refused selected now none_ (same_ ▸ stays) (same_ ▸ kept)
    | full selected' read found full kept room =>
      obtain ⟨rfl, rfl⟩ := selected'.unique selected
      have same_ : after.entries = before.entries := by rw [kept.frame]
      exact .full selected read found full none_ (same_ ▸ stays) (same_ ▸ kept) room
  | Ok room =>
    obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨length, same_⟩ := copied_eq copied
    rw [same_] at ran
    have call := udpSockets_send_room_call storage entriesLaw given data fun _ is => by
      cases is; exact length.symm
    change UdpSendRoomCall _ _ _ _ _ _ _ _ (back (.Ok data)) at call
    generalize back (.Ok data) = mid at call ran
    cases call with
    | @room _ _ _ row filled loc check place _ _ unit selected' found placed _ _ octets front fill rows entries frame goes go =>
      obtain ⟨rfl, rfl⟩ := selected'.unique selected
      have whole := udpWhole_val found
      have size : unit.length = (udpWhole entry (Slice.len data)).val := by
        rw [Slice.length, octets, List.length_append, front, whole, Slice.len_val]; exact Nat.add_comm _ _
      have next := entries.selects (after := mid) selected rfl
      have still : udpSplitPlace udp { row with tx := filled } (udpWhole entry (Slice.len data)) = ok (some place) :=
        (fill.place _).trans placed
      have may : UdpEndsNow udp mid i.stack slot entry.df_mode to_ (udpWhole entry (Slice.len data)) (.Ok (loc, check)) :=
        .taken rows.wrote (by rw [frame]; exact found) goes
      cases udpSockets_send_written_call storage entriesLaw ran with
      | invalidHandle refused => cases Library.ok_inj (refused.symm.trans next.selected)
      | noRoom selected'' spent =>
        obtain ⟨rfl, rfl⟩ := selected''.unique next
        exact absurd spent (udpEnds_counted found)
      | noRow selected'' _ missing =>
        obtain ⟨rfl, rfl⟩ := selected''.unique next
        cases Library.ok_inj (missing.symm.trans rows.wrote)
      | moved selected'' _ read now elsewhere =>
        obtain ⟨rfl, rfl⟩ := selected''.unique next
        cases Library.ok_inj (read.symm.trans rows.wrote)
        exact absurd (Library.ok_inj (now.symm.trans still)) elsewhere
      | refused selected'' _ _ _ now =>
        obtain ⟨rfl, rfl⟩ := selected''.unique next
        cases Library.ok_inj ((ends_now_iff.mpr now).symm.trans (ends_now_iff.mpr may))
      | queued selected'' _ _ reserved _ rows' entries' frame' found' =>
        obtain ⟨rfl, rfl⟩ := selected''.unique next
        cases Library.ok_inj (rows'.read.symm.trans rows.wrote)
        cases Library.ok_inj (found'.symm.trans (by rw [frame]; exact found))
        exact .queued selected found goes front
          (fun view => octets ▸ reserved_joined storage fill size placed reserved view)
          (fill.sizes.trans (UdpLayerTop.reserve_keeps_sizes (.of_chain storage.metas) (.of_chain storage.payload) reserved))
          (rows.again rows') (by simp only [sockets.udp.Pending.NONE]) (entries.again entries')
          (by rw [frame', frame]) go

end Options

theorem udpSockets_send_slice_call {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (answer, after)) :
    UdpSendSliceCall udp before i.stack handle data to_ answer after := by
  have ran' := ran
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named
  | Ok slot =>
    obtain ⟨es, _, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    have entries := udpSplitEntryWritten_of_back readEs keepEs at_ (udpEntryGivenUp entry)
    by_cases plain : entry.ip_options.count.len = 0#u8
    swap
    · rw [udpSockets_send_slice_of_options named mutEs here plain] at ran'
      exact .after_give_up selected entries (send_through_room_call storage entriesLaw
        (entries.selects (after := { before with entries := _ }) selected rfl) rfl ran')
    obtain ⟨count, whole⟩ := udp_plain plain (Slice.len data)
    have go : UdpOptionsGo entry.ip_options to_.remote.address := fun _ _ => plain
    simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here,
      fictionet_layer_ip.options4.SendOptions.impl.count, fictionet_interface_datagrams.Leading.octets, count_zero,
      plain, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ends_now_entries] at ran
    obtain ⟨judged, now, ran⟩ := Library.bind_ok_inv ran
    have now := ends_now_iff.1 now
    cases judged with
    | Err why =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj
        (ran'.symm.trans (udpSockets_send_slice_of_refused named mutEs here plain now)))
      exact .refused selected (.ends go (whole.symm ▸ now)) rfl entries ⟨rfl, rfl, fun _ => rfl⟩
    | Ok ends =>
      obtain ⟨loc, check⟩ := ends
      cases now with
      | @taken row _ read found goes =>
        obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
        obtain rfl := Library.ok_inj (read.symm.trans readRow)
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, mutRow, uncurry_apply_pair, lift] at ran
        obtain ⟨⟨taken, tx⟩, push, ran⟩ := Library.bind_ok_inv ran
        cases taken with
        | false =>
          obtain rfl := UdpLayerTop.push_refused _ _ _ _ push
          obtain ⟨_, room, _⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans
            (udpSockets_send_slice_of_full named mutEs here plain (.taken read found goes) mutRow push room)))
          have full := UdpLayerTop.push_none (unit := data) rfl (udpSplitEnds_allowed (udpSendEnds_taken found)) push
          exact .full selected read (whole.symm ▸ found) (whole.symm ▸ full) rfl entries
            ⟨rfl, udpSplitRowsSame_of_back storage.rows mutRow⟩ (whole.symm ▸ room)
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran'.symm.trans
            (udpSockets_send_slice_of_push named mutEs here plain (.taken read found goes) mutRow push)))
          have none_ : udpFront entry.ip_options entry.ip_options.count = [] := by
            rw [count]; exact ite_eq_left DatagramsEffect.none_len
          refine .queued selected (whole.symm ▸ found) goes (by rw [none_, count, DatagramsEffect.none_len]; rfl)
            (fun view => ?_) (UdpLayerTop.push_keeps_sizes (.of_chain storage.metas) (.of_chain storage.payload) push)
            (udpSplitRowWritten_of_back storage.rows mutRow _) rfl entries rfl go
          obtain ⟨_, _, again, out⟩ := UdpLayerTop.push_joins _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
            (UdpLayerRfc.Lawful.of_chain storage.payload) view loc to_.remote.address to_.remote.port
            (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode .NONE) (options := noOptions) (data := data) (unit := data) rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (again.symm.trans push))
          rw [none_, count, whole, List.nil_append]
          exact out

end StackGlue.Poll
