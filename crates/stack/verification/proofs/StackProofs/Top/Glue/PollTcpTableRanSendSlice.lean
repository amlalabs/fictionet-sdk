import TcpLayer.Top.Calls.WriteAsSend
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
open TcpLayerStepClock (effNow)
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- The first `count` octets of `data`. -/
def tcpTakenOctets (data : Slice U8) (count : Usize) : Slice U8 :=
  Slice.from (data.val.take count.val) (by
    have hd := data.property; simp only [List.length_take]; omega)

/-- The host calls of `write_send_at`, read off what it gave: none when it took no octet; else one SEND
of the octets it took, of the name of the row at the place. -/
def tcpWriteCalls (mem : memory.Memory TM B G C O) (host : Tcp TM B G C O) (now : U64) (at_ : Usize)
    (data : Slice U8) : Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let wrote ← stream.Tcp.write_send_at mem host now at_ data
  let place ← layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows at_
  match wrote.1 with
  | .Err _ => ok []
  | .Ok count =>
    if count = 0#usize then ok []
    else
      match place with
      | none => ok []
      | some row =>
        ok [(.inl (.SendWritten ⟨at_, row.generation⟩ (Slice.len (tcpTakenOctets data count)) false,
          tcpTakenOctets data count), .inl (.Taken, []))]

/-- What `write_send_at` queued, as the octets written in free room and a SEND of them. -/
theorem tcp_write_ran {mem : memory.Memory TM B G C O} (laws : TcpLayerTopInv.TcpStorageLaws mem) {mtu : U32}
    {opens : Usize → Prop} {now : U64} (exact_ : TcpTop.BufferAsRefInjective mem.coreconvertAsRefSelf_BufferSliceU8Inst)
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
    TcpHostRan mem laws mtu opens now host
      [(.inl (.SendWritten ⟨at_, row.generation⟩ (Slice.len (tcpTakenOctets data count)) false,
        tcpTakenOctets data count), .inl (.Taken, []))]
      (writtenHost host now (back (some (TcpEffect.plainRow row count buffer))) (TcpEffect.plainRow row count buffer)) := by
  have law := laws.rows
  let rowMid : conn.Conn B G := { row with send_buffer := { row.send_buffer with storage := buffer.storage } }
  let rowFinal : conn.Conn B G := TcpEffect.plainRow row count buffer
  obtain ⟨held, takes, ran, octets⟩ := TcpTop.write_as_send mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) exact_ (mid := rowMid) wf open_ within written some_ rfl
  have taken : (tcpTakenOctets data count).val = data.val.take count.val := Slice.from_val _ _
  have size : Slice.len (tcpTakenOctets data count) = count := UScalar.eq_of_val_eq (by
    rw [Slice.len_val, Slice.length, taken, List.length_take]; exact Nat.min_eq_left takes)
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
  refine .room room (.sent (nm := ⟨at_, row.generation⟩) (data := tcpTakenOctets data count) place2 ⟨rfl, owned⟩
    (by rw [size]; exact ran) (fun len is => ?_) (.rows agree (.nil _)))
  rw [taken]
  exact octets len (by rw [is]; exact congrArg (_ + ·) ((Slice.len_val _).symm.trans (congrArg UScalar.val size)))

variable {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

variable (tcp) in
/-- The host calls of `send_slice`, read off its own path: none for a handle the table does not hold;
else those of `write_send_at` at the handle's place, on the host as `drop_room` left it. -/
def tcpSendSliceCalls (ts : sockets.tcp.TcpSockets TM TE B G C O) (h : sockets.TcpHandle) (data : Slice U8) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let dropped ← if ts.room_given then sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ else ok ts
    tcpWriteCalls tcp.fictionet_layer_tcpmemoryMemoryInst dropped.host dropped.now at_ data

/-- `send_slice` makes the host calls `tcpSendSliceCalls` names. -/
theorem public_tcp_send_slice_calls
    (exact_ : TcpTop.BufferAsRefInjective tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {data : Slice U8}
    {result : core.result.Result Usize sockets.tcp.SendError}
    (ready : ∀ at_ row, layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) →
      (row.orphaned = false → RingWf (bufLaw laws) row.send_buffer) ∧
        (user.Conn.send_refusal row = ok none → row.orphaned = false))
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (result, ts')) :
    ∃ calls, tcpSendSliceCalls tcp ts h data = ok calls ∧ TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  have clock := ((StackEffect.Kept.send_slice_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, held, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpSendSliceCalls, held, Std.bind_ok], .refl _⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨first, still⟩ : ts1.host = ts.host ∧ ts1.now = ts.now := by
      split at dropped
      · exact ⟨tcp_drop_room_host dropped,
          (StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _) _ dropped).clock⟩
      · cases Library.ok_inj dropped; exact ⟨rfl, rfl⟩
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
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl)
    rw [first, still] at wrote
    suffices named : ∃ calls, tcpWriteCalls tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now at_ data = ok calls ∧
        TcpTableRanCalls tcp laws mtu opens ts calls ts' by
      obtain ⟨calls, is, ran⟩ := named
      exact ⟨calls, by simp only [tcpSendSliceCalls, held, Std.bind_ok, dropped, first, still, is], ran⟩
    cases tcp_write_send_at_outcome laws.rows (bufLaw laws) exact_ (fun row there => (ready at_ row there).1) wrote with
    | kept rows _ same none_ =>
      obtain ⟨found, _, there, _⟩ := laws.rows.1 ts.host.rows at_
      refine ⟨[], ?_, ?_, .inl (by rw [last]), clock⟩
      · cases said with
        | Err _ => simp only [tcpWriteCalls, wrote, there, Std.bind_ok]
        | Ok count =>
          obtain rfl := none_ count rfl
          simp only [tcpWriteCalls, wrote, there, Std.bind_ok, ↓reduceIte]
      · rw [last]
        exact .rows (rows := rows) same (.nil _)
    | wrote row back buffer count place open_ within written some_ =>
      have there := rowsLawful_row_of_row_mut laws.rows place
      obtain ⟨wf, owned⟩ := ready at_ row there
      have more : ¬ count = 0#usize := by
        intro none_
        rw [none_] at some_
        exact absurd some_ (by decide)
      have ran := tcp_write_ran (mtu := mtu) (opens := opens) (now := ts.now) laws exact_ (host := tcpAtMtu ts.host mtu)
        place (owned open_) open_ within written some_ (wf (owned open_))
      refine ⟨_, ?_, by rw [last]; exact ran, .inl (by rw [last]), clock⟩
      simp only [tcpWriteCalls, wrote, there, Std.bind_ok, eq_false more, ↓reduceIte]

/-- `send_slice` makes one SEND of the octets it took, or none when it took none. -/
theorem public_tcp_send_slice_ran
    (exact_ : TcpTop.BufferAsRefInjective tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {data : Slice U8}
    {result : core.result.Result Usize sockets.tcp.SendError}
    (ready : ∀ at_ row, layer.Rows.row
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        ts.host.rows at_ = ok (some row) →
      (row.orphaned = false → RingWf (bufLaw laws) row.send_buffer) ∧
        (user.Conn.send_refusal row = ok none → row.orphaned = false))
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (result, ts')) :
      TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_send_slice_calls (laws := laws) (mtu := mtu) exact_ ready run
  exact named.ran

#print axioms tcp_write_ran
#print axioms public_tcp_send_slice_ran
#print axioms public_tcp_send_slice_calls

end StackGlue.Poll
