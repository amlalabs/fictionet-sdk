import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # The native results of `send_room`

Each literal call, with the octets its caller left in the run, is one that
`UdpSendRoomCall` describes. The body of `send_room` is read here only. -/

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

/-- What goes back to the run when the loan ends with `returned`: the octets the caller left
there, or the ones `first` that were shown. -/
private def udpRoomLeft (first : Slice U8) : core.result.Result (Slice U8) sockets.udp.UdpSendError → Slice U8
  | .Ok written => written
  | .Err _ => first

/-- The native run of `send_room`, with the table for whatever goes back when the loan ends. -/
private inductive UdpSendRoomRun (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    {im : IpMemory} (st : stackOn! lm im) (handle : sockets.UdpHandle) (len : Usize)
    (to_ : sockets.udp.UdpTo) (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks) :
    core.result.Result (Slice U8) sockets.udp.UdpSendError → Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ()))
      (after : ∀ returned, back returned = before) :
      UdpSendRoomRun udp before st handle len to_ back (.Err .InvalidHandle)
  | refused {slot : Usize} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (now : UdpSendRefused udp before st slot entry to_ len why)
      (after : ∀ returned, back returned = before) :
      UdpSendRoomRun udp before st handle len to_ back (.Err why)
  | full {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      {ends : addresses.Address × SourceCheck} {rowBack : Option (Socket U P) → Rows}
      {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (found : udpSendEnds udp before st entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends))
      (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
      (none_ : udpSplitPlace udp row (udpWhole entry len) = ok none)
      (after : ∀ returned, back returned =
        { before with udp := { before.udp with rows := rowBack (some row) } })
      (room : udpNoRoom udp row.tx (udpWhole entry len) = ok why) :
      UdpSendRoomRun udp before st handle len to_ back (.Err why)
  | room {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {loc : addresses.Address}
      {check : SourceCheck} {rowBack : Option (Socket U P) → Rows} {place start last : Usize}
      {old head front mid first : Slice U8} {octetsBack midBack : Slice U8 → P} {putHead put : Slice U8 → Slice U8}
      {entries : UE}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (found : udpSendEnds udp before st entry.df_mode row to_ (udpWhole entry len) = ok (.Ok (loc, check)))
      (goes : udpMayGo st row.bootstrap to_.remote.address (loc, check) = ok true)
      (mutRow : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, rowBack))
      (placed : udpSplitPlace udp row (udpWhole entry len) = ok (some place))
      (starts : place + UScalar.cast .Usize entry.ip_options.count.len = ok start)
      (ends : place + udpWhole entry len = ok last)
      (mutOld : (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst.as_mut row.tx.payload = ok (old, octetsBack))
      (cutHead : core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := place, «end» := start } old =
        ok (head, putHead))
      (options : front.val = udpFront entry.ip_options entry.ip_options.count) (fills : head.length = front.length)
      (mutMid : (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst.as_mut (octetsBack (putHead front)) =
        ok (mid, midBack))
      (cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := start, «end» := last } mid =
        ok (first, put))
      (wrote : UdpSplitEntryWritten udp before.entries entries slot entry
        (udpEntryReserved entry ⟨to_, place, udpWhole entry len, entry.ip_options.count⟩))
      (after : ∀ returned, back returned = { before with
        udp := { before.udp with rows := rowBack (some { row with
          tx := { row.tx with payload := midBack (put (udpRoomLeft first returned)) } }) }, entries := entries })
      (go : UdpOptionsGo entry.ip_options to_.remote.address) :
      UdpSendRoomRun udp before st handle len to_ back (.Ok first)

/-- A copy that returns gave the octets it was given, and there was room for just these. -/
theorem copied_eq {out front copied : Slice U8}
    (ran : core.slice.Slice.copy_from_slice core.marker.CopyU8 out front = ok copied) :
    out.length = front.length ∧ copied = front := by
  unfold core.slice.Slice.copy_from_slice at ran
  split at ran
  · rename_i same_
    exact ⟨by simpa using congrArg UScalar.val same_, (Library.ok_inj ran).symm⟩
  · simp at ran

/-- Two runs written one behind the other are one run. -/
private theorem setSlice_behind {octets front rest : List U8} {place : Nat}
    (fits : place + (front ++ rest).length ≤ octets.length) :
    (octets.setSlice! place front).setSlice! (place + front.length) rest = octets.setSlice! place (front ++ rest) ∧
      (octets.setSlice! place front).drop (place + front.length) = octets.drop (place + front.length) := by
  rw [List.length_append] at fits
  have head : (octets.take place ++ front).length = place + front.length := by simp; omega
  have behind : (octets.setSlice! place front).drop (place + front.length) = octets.drop (place + front.length) := by
    rw [UdpLayerRfc.setSlice_eq _ _ _ (by omega)]
    exact List.drop_left' head
  refine ⟨?_, behind⟩
  rw [UdpLayerRfc.setSlice_eq _ _ _ (by rw [List.length_setSlice!]; omega), ← List.drop_drop, behind,
    UdpLayerRfc.setSlice_eq _ _ _ (by omega), List.take_left' head, UdpLayerRfc.setSlice_eq _ _ _ (by simpa using fits)]
  simp [List.drop_drop, Nat.add_assoc]

/-- What an accepted range of a slice gives, and what goes back. -/
private theorem range_inv {start last : Usize} {octets out : Slice U8} {put : Slice U8 → Slice U8}
    (cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := start, «end» := last } octets =
      ok (out, put)) :
    last.val ≤ octets.length ∧ out.val = octets.val.slice start.val last.val ∧ out.length = last.val - start.val ∧
      ∀ written : Slice U8, (put written).val = octets.val.setSlice! start.val written.val := by
  have within : start ≤ last ∧ last.val ≤ octets.length := by
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
    split at cut
    · rename_i h; exact h
    · simp at cut
  obtain ⟨out', put', cut', shape⟩ := UdpLayerRfc.range_mut_spec
    ({ start := start, «end» := last } : core.ops.range.Range Usize) octets within.1 within.2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (cut'.symm.trans cut))
  exact ⟨within.2, shape.val, shape.length, fun written => by rw [shape.write, Slice.setSlice!_val]⟩

private theorem send_room_run {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem before i handle len to_ = ok (answer, back)) :
    UdpSendRoomRun udp before i.stack handle len to_ back answer := by
  unfold sockets.udp_calls.UdpSockets.send_room at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named fun _ => rfl
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    by_cases go : UdpOptionsGo entry.ip_options to_.remote.address
    swap
    · simp only [readEs, Std.bind_ok, core.slice.Slice.get, here, options_to_none go] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact .refused selected (.options go) fun _ => rfl
    simp only [readEs, Std.bind_ok, core.slice.Slice.get, here, options_to_go go,
      fictionet_interface_datagrams.Leading.octets, lift] at ran
    obtain ⟨judged, now, ran⟩ := Library.bind_ok_inv ran
    have now := ends_now_iff.1 now
    cases judged with
    | Err why =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact .refused selected (.ends go now) fun _ => rfl
    | Ok ends =>
      obtain ⟨loc, check⟩ := ends
      cases now with
      | @taken row _ read found goes =>
        obtain ⟨o, rowBack, readRow, mutRow⟩ := rows.1 before.udp.rows slot
        obtain rfl := Library.ok_inj (read.symm.trans readRow)
        simp only [mutRow, Std.bind_ok, uncurry_apply_pair] at ran
        obtain ⟨placed, place_, ran⟩ := Library.bind_ok_inv ran
        cases placed with
        | none =>
          obtain ⟨_, room, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact .full selected read found mutRow place_ (fun _ => rfl) room
        | some place =>
          dsimp only at ran
          obtain ⟨start, starts, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨old, octetsBack⟩, mutOld, ran⟩ := Library.bind_ok_inv ran
          simp only [uncurry_apply_pair] at ran
          obtain ⟨⟨head, putHead⟩, cutHead, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨front, isFront, options⟩ := options_of_eq readEs here entry.ip_options.count
          simp only [uncurry_apply_pair, isFront, Std.bind_ok] at ran
          obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨fills, same_⟩ := copied_eq copied
          simp only [same_, mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
          obtain ⟨last, ends, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨mid, midBack⟩, mutMid, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨first, put⟩, cut, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at cutHead cut
          exact .room selected found goes mutRow place_ starts ends mutOld cutHead options fills mutMid cut
            (udpSplitEntryWritten_of_back readEs keepEs at_ _) (fun returned => by cases returned <;> rfl) go

theorem udpSockets_send_room_call {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem before i handle len to_ = ok (answer, back))
    (written : Slice U8) (length : ∀ first, answer = .Ok first → written.length = first.length) :
    UdpSendRoomCall udp before i.stack handle len to_ written answer (back (udpRoomReturned answer written)) := by
  have same_ : UdpRoomRefused udp before before := ⟨rfl, rfl, fun _ => rfl⟩
  cases send_room_run storage.rows entriesLaw ran with
  | invalidHandle refused after => rw [after]; exact .invalidHandle refused
  | refused selected now after => rw [after]; exact .refused selected now same_
  | full selected read found mutRow none_ after room =>
    rw [after]
    exact .full selected read found none_ ⟨rfl, udpSplitRowsSame_of_back storage.rows mutRow⟩ room
  | @room slot entry row loc check rowBack place start last old head front mid first octetsBack midBack putHead put entries
      selected found goes mutRow placed starts ends mutOld cutHead options fills mutMid cut wrote after go =>
    rw [after]
    obtain ⟨old', octetsBack', readOld, mutOld', keepOld⟩ := storage.payload row.tx.payload
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutOld.symm.trans mutOld'))
    have count := Library.add_val starts
    have whole := Library.add_val ends
    rw [U8.cast_Usize_val_eq] at count
    rw [udpWhole_val found] at whole
    obtain ⟨_, _, headLen, headPut⟩ := range_inv cutHead
    have frontLen : front.val.length = entry.ip_options.count.len.val := by
      have : head.length = front.val.length := fills
      omega
    have midLen : (putHead front).length = old.length := by
      show (putHead front).val.length = old.val.length
      rw [headPut, List.length_setSlice!]
    obtain ⟨mid', midBack', readMid, mutMid', keepMid⟩ := storage.payload (octetsBack (putHead front))
    obtain rfl := Library.ok_inj (readMid.symm.trans (keepOld _ midLen))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutMid.symm.trans mutMid'))
    obtain ⟨inside, firstVal, firstLen, firstPut⟩ := range_inv cut
    have size : first.length = len.val := by omega
    have size' : written.val.length = len.val := (length _ rfl).trans size
    rw [midLen] at inside
    have fits : place.val + (front.val ++ written.val).length ≤ old.val.length := by
      rw [List.length_append]
      have : old.length = old.val.length := rfl
      omega
    obtain ⟨both, behind⟩ := setSlice_behind fits
    rw [frontLen, ← count] at both behind
    let unit : Slice U8 := .from (front.val ++ written.val) (by have := old.property; omega)
    have isUnit : unit.val = front.val ++ written.val := Slice.from_val ..
    have written_ : (put written).val = old.val.setSlice! place.val unit.val := by
      rw [firstPut, headPut, both, isUnit]
    exact .room (unit := unit) selected found placed readOld
      ⟨by rw [firstVal, List.slice, headPut, behind, count, whole]; unfold udpRunAt; congr 1; omega, size⟩
      (by rw [isUnit, options]) (by rw [← options, frontLen])
      ⟨rfl, old, put written, readOld, keepMid (put written)
          (by show (put written).val.length = (putHead front).val.length; rw [firstPut, List.length_setSlice!]),
        by show place.val + unit.val.length ≤ old.val.length; rw [isUnit]; exact fits, written_⟩
      (udpSplitRowWritten_of_back storage.rows mutRow _) wrote rfl goes go

/-- A handle that names no socket gets no run, and the table stays. -/
theorem udpSockets_send_room_of_stale {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {i : ifaceOn! lm im}
    (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
    ∃ back, sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem before i handle len to_ = ok (.Err .InvalidHandle, back) ∧
      ∀ returned, back returned = before := by
  refine ⟨fun _ => before, ?_, fun _ => rfl⟩
  unfold sockets.udp_calls.UdpSockets.send_room
  rw [refused, Std.bind_ok]

/-- A datagram native code refuses now gets no run. -/
theorem udpSockets_send_room_of_refused {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp)
    {before : UdpSocks} {handle : sockets.UdpHandle} {slot len : Usize} {to_ : sockets.udp.UdpTo}
    {i : ifaceOn! lm im} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (now : UdpSendRefused udp before i.stack slot entry to_ len why) :
    ∃ back, sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem before i handle len to_ = ok (.Err why, back) := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  unfold sockets.udp_calls.UdpSockets.send_room
  cases now with
  | options stay =>
    simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here, options_to_none stay]
    exact ⟨_, rfl⟩
  | ends go now =>
    simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here, options_to_go go,
      fictionet_interface_datagrams.Leading.octets, lift, ends_now_iff.2 now]
    exact ⟨_, rfl⟩

/-- A datagram that may go gets no run when the queue has none. -/
theorem udpSockets_send_room_of_full {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (rowsOf udp))
    (entriesLaw : EntriesLaw udp) {before : UdpSocks} {handle : sockets.UdpHandle} {slot len : Usize}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {ends : addresses.Address × SourceCheck}
    {i : ifaceOn! lm im} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (go : UdpOptionsGo entry.ip_options to_.remote.address)
    (now : UdpEndsNow udp before i.stack slot entry.df_mode to_ (udpWhole entry len) (.Ok ends))
    (none_ : udpSplitPlace udp row (udpWhole entry len) = ok none)
    (room : udpNoRoom udp row.tx (udpWhole entry len) = ok why) :
    ∃ back, sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem before i handle len to_ = ok (.Err why, back) := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨o, rowBack, readRow, mutRow⟩ := rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  unfold sockets.udp_calls.UdpSockets.send_room
  simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here, options_to_go go, fictionet_interface_datagrams.Leading.octets,
    lift, ends_now_iff.2 now, mutRow, uncurry_apply_pair, none_, room]
  exact ⟨_, rfl⟩

/-- `send_room` gives a run whenever the addresses and the size are taken and the queue
has one, whatever was refused or reserved before. -/
theorem udpSockets_send_room_of_fits {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot place len : Usize} {row : Socket U P} {to_ : sockets.udp.UdpTo}
    {ends : addresses.Address × SourceCheck} {es : List Meta} {met : Slice Meta}
    {octets : Slice U8} (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met octets)
    {i : ifaceOn! lm im} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
    (go : UdpOptionsGo entry.ip_options to_.remote.address)
    (front : (udpFront entry.ip_options entry.ip_options.count).length = entry.ip_options.count.len.val)
    (found : udpSendEnds udp before i.stack entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends))
    (goes : udpMayGo i.stack row.bootstrap to_.remote.address ends = ok true)
    (placed : udpSplitPlace udp row (udpWhole entry len) = ok (some place)) :
    ∃ first back, sockets.udp_calls.UdpSockets.send_room udp lm.mem im.mem before i handle len to_ = ok (.Ok first, back) := by
  obtain ⟨es', entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es'[slot]? = some entry := at_
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  obtain ⟨old, octetsBack, readOld, mutOld, keepOld⟩ := storage.payload row.tx.payload
  obtain rfl := Library.ok_inj (view.hpay.symm.trans readOld)
  have fits := (udpPlace_placement view placed).fits
  have whole := udpWhole_val found
  have room := view.fitsP
  have count := U8.cast_Usize_val_eq entry.ip_options.count.len
  obtain ⟨start, starts, startVal⟩ := Library.ok_of_spec (Usize.add_spec (x := place)
    (y := UScalar.cast .Usize entry.ip_options.count.len) (by omega))
  obtain ⟨last, hlast, lastVal⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := udpWhole entry len)
    (by omega))
  obtain ⟨options, isOptions, optionsVal⟩ := options_of_eq readEs here entry.ip_options.count
  obtain ⟨head, putHead, cutHead, headShape⟩ := UdpLayerRfc.range_mut_spec
    ({ start := place, «end» := start } : core.ops.range.Range Usize) octets
    (by show place.val ≤ start.val; omega) (by show start.val ≤ octets.length; omega)
  obtain ⟨_, copied, same_⟩ := Library.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 head options
    (by rw [headShape.length, Slice.length, optionsVal, front]; show start.val - place.val = _; omega))
  rw [same_] at copied
  have midLen : (putHead options).length = octets.length := by
    show (putHead options).val.length = octets.val.length
    rw [headShape.write, Slice.setSlice!_val, List.length_setSlice!]
  obtain ⟨mid, midBack, readMid, mutMid, _⟩ := storage.payload (octetsBack (putHead options))
  obtain rfl := Library.ok_inj (readMid.symm.trans (keepOld _ midLen))
  obtain ⟨first, put_, cut, _⟩ := UdpLayerRfc.range_mut_spec
    ({ start := start, «end» := last } : core.ops.range.Range Usize) (putHead options)
    (by show start.val ≤ last.val; omega) (by show last.val ≤ _; omega)
  unfold sockets.udp_calls.UdpSockets.send_room
  simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, here, options_to_go go,
    fictionet_interface_datagrams.Leading.octets, lift, ends_now_iff.2 (.taken read found goes), mutRow,
    uncurry_apply_pair, placed, starts, mutOld, Slice.index_mut_SliceIndexRangeUsizeSliceInst, cutHead, isOptions,
    copied, mutEs, core.slice.Slice.get_mut, hlast, mutMid, cut]
  exact ⟨_, _, rfl⟩

end StackGlue.Poll
