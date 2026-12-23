import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import StackProofs.Top.Glue.PollTcpWriteInPlace
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice

/-! # `send_slice` as the host's SEND

The table writes the octets in the row's free room and counts them there, in one lookup. So
the call is a write in free room and then a SEND on the row (`TcpHostRan.sent`), with no
premise on the row's clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (RingWf bufLaw ringByteAt)
open TcpLayerTopDataRing (ring_write_spec ringBytes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- What `write_send_at` queued, as the octets written in free room and a SEND of them. -/
theorem tcp_write_ran {mem : memory.Memory TM B G C O} (laws : TcpLayerTopInv.TcpStorageLaws mem) {mtu : U32}
    {opens : Usize → Prop} (exact_ : BufferAsRefInjective mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    {host : Tcp TM B G C O} {at_ : Usize} {data : Slice U8} {row : conn.Conn B G}
    {back : Option (conn.Conn B G) → C} {buffer : ring.Ring B} {count : Usize}
    (place : layer.Rows.row_mut mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows at_ =
      ok (some row, back)) (owned : row.orphaned = false)
    (open_ : user.Conn.send_refusal row = ok none)
    (within : user.Conn.send_past_limit mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (written : ring.Ring.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer data = ok (count, buffer)) (some_ : 0 < count.val)
    (wf : RingWf (bufLaw laws) row.send_buffer) :
    ∃ calls, TcpHostRan mem laws mtu opens host calls
      { host with rows := back (some { row with owes := true, send_buffer := buffer }) } := by
  have law := laws.rows
  obtain ⟨_, _, _, _, mid, commit, size⟩ := ring_write_pos_eq_free_runs_commit (bufLaw laws) exact_ wf some_ written
  rw [mid] at commit
  generalize payloadIs : Slice.from (data.val.take count.val) _ = payload at size
  have payloadVal : payload.val = data.val.take count.val := by rw [← payloadIs]; exact Slice.from_val _ _
  obtain ⟨taken, buffer', again, wf', cap, takes, start, length, bytes, _⟩ :=
    ring_write_spec (bufLaw laws) row.send_buffer data wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans written)
  let rowMid : conn.Conn B G := { row with send_buffer := { row.send_buffer with storage := buffer'.storage } }
  let rowFinal : conn.Conn B G := { row with owes := true, send_buffer := buffer' }
  have counted (len : Usize) (is : len.val = row.send_buffer.len.val + taken.val) :
      ({ rowMid.send_buffer with len } : ring.Ring B) = buffer' := by
    have lens : len = buffer'.len := UScalar.eq_of_val_eq (is.trans length.symm)
    subst lens
    cases buffer'
    simp only [rowMid] at start ⊢
    rw [← start]
  have free : taken.val ≤ ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val := by omega
  have capacity : row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length := wf.2.1
  have stored : 0 < ((bufLaw laws).view row.send_buffer.storage).length := by omega
  have byte (k : Nat) (inside : k < row.send_buffer.len.val) :
      ringByteAt (bufLaw laws) rowMid.send_buffer k = ringByteAt (bufLaw laws) row.send_buffer k := by
    have here := (TcpLayerTopDataUserHelpers.ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) buffer' wf'
      (show k < buffer'.len.val by omega)).1
    have before := (TcpLayerTopDataUserHelpers.ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.send_buffer wf
      inside).1
    have same : ringByteAt (bufLaw laws) rowMid.send_buffer k = ringByteAt (bufLaw laws) buffer' k := by
      unfold ringByteAt
      simp only [rowMid, start]
    rw [same]
    rw [bytes, List.getElem?_append_left (by
      rw [TcpLayerTopDataRing.ringBytes, TcpLayerTopDataRing.ringSlice_length _ _ _ stored]; exact inside)] at here
    unfold ringByteAt
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg (fun octet : U8 => UInt8.ofNat octet.val) (Option.some.inj (here.symm.trans before))
  have held : TcpLayerTopFrameSendHeld.SendHeld (bufLaw laws) row rowMid := ⟨buffer'.storage, rfl, cap, byte⟩
  have read := rowsLawful_row_of_row_mut law place
  obtain ⟨countMid, placed⟩ := law.2.1 host.rows at_ row back place rowMid
  have room : TcpLayerTopFrameSendHeld.RowsHeld mem laws host (back (some rowMid)) := by
    refine ⟨countMid, fun i r there => ?_, fun i r there => ?_⟩
    · rw [placed i] at there
      split at there
      · rename_i here
        obtain rfl := Option.some.inj (Library.ok_inj there)
        exact ⟨row, by rw [here]; exact read, held⟩
      · exact ⟨r, there, .refl r⟩
    · rw [placed i]
      split
      · rename_i here
        rw [here] at there
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans there))
        exact ⟨rowMid, rfl, held⟩
      · exact ⟨r, there, .refl r⟩
  obtain ⟨found, back2, read2, place2⟩ := law.1 (back (some rowMid)) at_
  obtain rfl : found = some rowMid := Library.ok_inj (read2.symm.trans (by simpa using placed at_))
  have agree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      (back (some rowFinal)) (back2 (some rowFinal)) := by
    obtain ⟨count1, rows1⟩ := law.2.1 host.rows at_ row back place rowFinal
    obtain ⟨count2, rows2⟩ := law.2.1 (back (some rowMid)) at_ rowMid back2 place2 rowFinal
    refine ⟨count1.trans (countMid.symm.trans count2.symm), fun j => ?_⟩
    rw [rows1 j, rows2 j]
    by_cases here : j = at_
    · rw [ite_eq_left here, ite_eq_left here]
    · rw [ite_eq_right here, ite_eq_right here, placed j, ite_eq_right here]
  have ran : user.Conn.send_written_urgent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowMid (Slice.len payload) false = ok (.Ok (), rowFinal) := by
    have sameLen : Slice.len ((bufLaw laws).view buffer'.storage) = Slice.len ((bufLaw laws).view row.send_buffer.storage) :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val]; exact cap)
    have withinMid : user.Conn.send_past_limit mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst rowMid = ok false := by
      unfold user.Conn.send_past_limit ring.Ring.capacity at within ⊢
      rw [(bufLaw laws).as_ref buffer'.storage, Std.bind_ok, sameLen]
      rw [(bufLaw laws).as_ref row.send_buffer.storage, Std.bind_ok] at within
      exact within
    obtain ⟨room, roomRun, roomEnough⟩ : ∃ room, ring.Ring.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst rowMid.send_buffer = ok room ∧ ¬ taken > room := by
      unfold ring.Ring.room
      rw [(bufLaw laws).as_ref buffer'.storage, Std.bind_ok, sameLen]
      obtain ⟨room, run, value, _⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len ((bufLaw laws).view row.send_buffer.storage)) (y := row.send_buffer.len)
          (by rw [Slice.len_val]; exact wf.2.1))
      refine ⟨room, run, fun over => ?_⟩
      have : room.val < taken.val := over
      rw [value, Slice.len_val] at this
      omega
    have openMid : user.Conn.send_refusal rowMid = ok none := open_
    have commit' : ring.Ring.commit mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst rowMid.send_buffer taken = ok buffer' := commit
    rw [size]
    unfold user.Conn.send_written_urgent
    rw [openMid, Std.bind_ok, withinMid, Std.bind_ok, ite_eq_right (by decide), roomRun, Std.bind_ok,
      ite_eq_right roomEnough, commit', Std.bind_ok, ite_eq_right (by decide)]
    have owes : (rowMid.owes || decide (taken > 0#usize)) = true := by
      simp [show taken > 0#usize from some_]
    simp only [owes]
    rfl
  have midBytes : ringBytes (bufLaw laws) rowMid.send_buffer = ringBytes (bufLaw laws) row.send_buffer := by
    have cut := TcpLayerTopDataSendRoom.ringSlice_take ((bufLaw laws).view buffer'.storage).val buffer'.start.val
      row.send_buffer.len.val buffer'.len.val (by omega)
    have all : TcpLayerTopDataRing.ringSlice ((bufLaw laws).view buffer'.storage).val buffer'.start.val buffer'.len.val =
      ringBytes (bufLaw laws) row.send_buffer ++ data.val.take taken.val := bytes
    have size : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val :=
      TcpLayerTopDataRing.ringSlice_length _ _ _ stored
    rw [all, List.take_left' size, start] at cut
    exact cut.symm
  have payloadLength : payload.val.length = taken.val := by
    have := congrArg UScalar.val size
    rwa [Slice.len_val] at this
  refine ⟨_, .room room (.sent (nm := ⟨at_, row.generation⟩) (data := payload) place2 ⟨rfl, owned⟩ ran
    (fun len is => ?_) (.rows agree (.nil _)))⟩
  rw [counted len (by rw [is, payloadLength]), bytes, midBytes, payloadVal]

variable {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

/-- `send_slice` makes one SEND of the octets it took, or none when it took none. -/
theorem public_tcp_send_slice_ran
    (exact_ : BufferAsRefInjective tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {data : Slice U8}
    {result : core.result.Result Usize sockets.tcp.SendError}
    (ready : ∀ at_ row, layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer ∧ (user.Conn.send_refusal row = ok none → row.orphaned = false))
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (result, ts')) : TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Ok at_ =>
    dsimp only at run
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    have first : ts1.host = ts.host := by
      split at dropped
      · exact tcp_drop_room_host dropped
      · cases Library.ok_inj dropped; rfl
    obtain ⟨⟨said, t⟩, wrote, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have last : ts'.host = t := by
      cases said with
      | Err _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
      | Ok count =>
        dsimp only at run
        split at run
        · obtain ⟨ts2, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          simpa using tcp_mark_input_host mark
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
    rw [first] at wrote
    cases tcp_write_send_at_outcome laws.rows (bufLaw laws) exact_ (fun row there => (ready at_ row there).1) wrote with
    | kept rows _ same _ =>
      refine ⟨⟨[], ?_⟩, .inl (by rw [last])⟩
      rw [last]
      exact .rows (rows := rows) same (.nil _)
    | wrote row back buffer count place open_ within written some_ =>
      obtain ⟨wf, owned⟩ := ready at_ row (rowsLawful_row_of_row_mut laws.rows place)
      obtain ⟨calls, ran⟩ := tcp_write_ran (mtu := mtu) (opens := opens) laws exact_
        (host := tcpAtMtu ts.host mtu) place (owned open_) open_ within written some_ wf
      exact ⟨⟨calls, by rw [last]; exact ran⟩, .inl (by rw [last])⟩

#print axioms tcp_write_ran
#print axioms public_tcp_send_slice_ran

end StackGlue.Poll
