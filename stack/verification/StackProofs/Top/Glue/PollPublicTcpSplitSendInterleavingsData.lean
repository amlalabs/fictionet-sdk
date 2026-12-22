import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOther
import StackProofs.Top.Glue.PollTcpRecvNone
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_consume
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_none
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

/-! # The calls that leave every room alone, and the data calls on another row

RECEIVE, SET and the two report reads keep the room of their own socket too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

theorem tcpSockets_consume_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {table after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} {answer}
    (ran : sockets.tcp_data.TcpSockets.consume tcp table handle count = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_data.TcpSockets.consume at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
  | Ok _ =>
    obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
    cases found with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact .refl slot _
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      split at ran
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
      · obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        split at ran
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
        · simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
          obtain ⟨⟨_, _⟩, called, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
          exact .of_host (tcpHostCall_receive laws slot called) rfl rfl id (fun _ => rfl)

theorem tcpSockets_recv_slice_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {table after : TcpSocks}
    {handle : sockets.TcpHandle} {out out' : Slice U8} {answer}
    (ran : sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (answer, after, out')) :
    TcpSlotFrame tcp slot table after := by
  have leave : ∀ {a b : core.result.Result Usize sockets.tcp.RecvError} {t t' : TcpSocks} {c c' : Slice U8},
      ok (a, t, c) = ok (b, t', c') → t = t' := fun same => (Prod.mk.inj (Library.ok_pair_inj same).2).1
  have into : ∀ {at_}, sockets.tcp_data.TcpSockets.read_into tcp table at_ out = ok (answer, after, out') →
      TcpSlotFrame tcp slot table after := by
    intro at_ run
    unfold sockets.tcp_data.TcpSockets.read_into at run
    obtain ⟨⟨said, host, _⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have kept := tcpReadRecvAt_kept laws slot read
    cases said with
    | Ok pair =>
      obtain ⟨_, owes⟩ := pair
      cases owes with
      | true =>
        simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at run
        exact leave run ▸ .of_host kept rfl rfl id (fun _ => rfl)
      | false => exact leave run ▸ .of_host kept rfl rfl id id
    | Err _ =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact leave run ▸ .of_host kept rfl rfl id id
  unfold sockets.tcp_data.TcpSockets.recv_slice at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => exact leave ran ▸ .refl slot _
  | Ok _ =>
    obtain ⟨ready, _, ran⟩ := Library.bind_ok_inv ran
    cases ready with
    | true => exact into ran
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨may, _, ran⟩ := Library.bind_ok_inv ran
      cases may with
      | true => exact leave ran ▸ .refl slot _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        rcases tcp_recv_none_cases ran with ⟨_, _, rfl, _⟩ | ⟨_, ran⟩
        · exact .refl slot _
        · exact into ran

theorem tcpSockets_set_options_frame (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {table after : TcpSocks} {handle : sockets.TcpHandle} {options} {answer}
    (ran : sockets.tcp.TcpSockets.set_options tcp table handle options = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.set_options at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
  | Ok at_ =>
    obtain ⟨⟨hop, invalid⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases invalid with
    | true => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨delay, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨timeout, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨alive, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
      obtain ⟨stored, wrote, ran⟩ := Library.bind_ok_inv ran
      have value : stored = back (entriesUpdated entries at_ fun e => { e with settings :=
          { ack_delay_ms := delay, timestamps := options.timestamps, nagle := options.nagle_enabled,
            hop_limit := hop, tos := options.tos, algorithm := options.congestion_control,
            user_timeout_ms := timeout, keep_alive_ms := alive } }) := by
        unfold entriesUpdated
        cases held : entries[at_]? <;> (rw [held] at wrote; exact (Library.ok_inj wrote).symm)
      have first : TcpSlotFrame tcp slot table { table with entries := stored } :=
        ⟨⟨.of_update law write value (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩), rfl, id, id⟩, .of_rows rfl⟩
      obtain ⟨opened, _, ran⟩ := Library.bind_ok_inv ran
      cases opened with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact first
      | some _ =>
        obtain ⟨_, changed, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
        exact first.trans (tcpSockets_give_changed_frame laws slot changed)

/-- One entry written over by `TcpEntryWritten`, with the fields a room rests on kept. -/
theorem TcpEntryWritten.frame_at {slot at_ : Usize} {before after : TcpSocks} {entry next : sockets.TcpEntry}
    (written : TcpEntryWritten tcp before after at_ entry next)
    (keep : slot = at_ → next.room = entry.room ∧ next.room_epoch = entry.room_epoch ∧ next.tag = entry.tag ∧
      next.opened = entry.opened) : TcpSlotFrame tcp slot before after := by
  obtain ⟨old, new, readOld, readNew, at_', value⟩ := written.table
  rw [written.frame]
  refine ⟨⟨?_, rfl, id, id⟩, .of_rows rfl⟩
  intro entries held read at_s
  obtain rfl := Library.ok_inj (readOld.symm.trans read)
  have inside : slot.val < old.val.length :=
    (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val old slot).symm.trans at_s)).1
  by_cases here : slot = at_
  · subst here
    obtain rfl := Option.some.inj (at_'.symm.trans at_s)
    refine ⟨new, next, readNew, ?_, keep rfl⟩
    rw [slice_getElem?_eq_val, value, List.getElem?_set_self inside]
  · refine ⟨new, held, readNew, ?_, rfl, rfl, rfl, rfl⟩
    have away : at_.val ≠ slot.val := fun same => here (UScalar.eq_of_val_eq same.symm)
    rw [slice_getElem?_eq_val, value, List.getElem?_set_ne away, ← slice_getElem?_eq_val]
    exact at_s

theorem TcpIcmpErrorRead.frame {slot : Usize} {before after : TcpSocks} {handle} {answer}
    (read : TcpIcmpErrorRead tcp before handle answer after) : TcpSlotFrame tcp slot before after := by
  cases read with
  | invalid _ => exact .refl slot _
  | empty _ _ written | report _ _ written => exact written.frame_at (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem TcpAbandonedRead.frame {slot : Usize} {before after : TcpSocks} {handle} {answer}
    (read : TcpAbandonedRead tcp before handle answer after) : TcpSlotFrame tcp slot before after := by
  cases read with
  | invalid _ => exact .refl slot _
  | zero _ _ written | count _ _ _ written => exact written.frame_at (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

/-! ### The data calls on another row -/

theorem tcpSockets_send_slice_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot : Usize} {table after : TcpSocks} {handle : sockets.TcpHandle} {data : Slice U8} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_) → slot ≠ at_)
    (ran : sockets.tcp_data.TcpSockets.send_slice tcp table handle data = ok (answer, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp_data.TcpSockets.send_slice at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl slot _
  | Ok at_ =>
    have other := other at_ lookup
    obtain ⟨ready, drop, ran⟩ := Library.bind_ok_inv ran
    have first : TcpSlotFrame tcp slot table ready := by
      split at drop
      · exact tcpSockets_drop_room_other law other drop
      · exact Library.ok_inj drop ▸ .refl slot _
    obtain ⟨⟨said, host⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    have kept := tcpWriteSendAt_other laws other wrote
    refine first.trans ?_
    cases said with
    | Ok count =>
      dsimp only at ran
      split at ran
      · simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
        exact .of_host kept rfl rfl id (fun _ => rfl)
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
        exact .of_host kept rfl rfl id id
    | Err _ =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact .of_host kept rfl rfl id id

theorem tcpSendRoom_kept (laws : TcpStorageLaws TcpMem) {slot : Usize} {host : Tcp TM B G C O}
    {named : fictionet_interface_streams.tcp.TcpName} {room} {back} (other : slot ≠ named.row)
    (lent : stream.Tcp.send_room TcpMem host named = ok (room, back)) (written) :
    TcpRowSendKept TcpMem slot host (back written) := by
  cases (TcpEffect.send_room_effect TcpMem host named room back).mp lent with
  | missing select => exact tcpNamedMut_kept laws select none (fun here => (other here).elim)
  | live select _ => exact tcpNamedMut_kept laws select _ (fun here => (other here).elim)

theorem TcpSendRoomCall.other (laws : TcpStorageLaws TcpMem) {slot : Usize} {before after : TcpSocks}
    {handle : sockets.TcpHandle} {written : Slice U8} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Ok at_) → slot ≠ at_)
    (call : TcpSendRoomCall tcp before handle written answer after) : TcpSlotFrame tcp slot before after := by
  cases call with
  | invalidHandle | noConnection | notSending => exact .refl slot _
  | full selected named _ lent _ =>
    have away := other _ selected.selected
    exact .of_host (tcpSendRoom_kept laws (by rw [named.row]; exact away) lent _) rfl rfl id id
  | room selected named _ lent _ left kept =>
    have away := other _ selected.selected
    have second := kept.frame_at (slot := slot) (fun here => (away here).elim)
    rw [left]
    exact ⟨⟨second.entry, rfl, fun _ => rfl, fun _ => rfl⟩,
      tcpSendRoom_kept laws (by rw [named.row]; exact away) lent _⟩

theorem TcpSendWrittenCall.other (laws : TcpStorageLaws TcpMem) {slot : Usize} {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} {answer}
    (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Ok at_) → slot ≠ at_)
    (call : TcpSendWrittenCall tcp before handle count answer after) : TcpSlotFrame tcp slot before after := by
  cases call with
  | invalidHandle => exact .refl slot _
  | zero selected _ cleared | invalidCount selected _ _ cleared | noConnection selected _ _ _ _ cleared =>
    have away := other _ selected.selected
    exact cleared.frame_at (fun here => (away here).elim)
  | called selected _ _ _ named ran left cleared =>
    have away := other _ selected.selected
    have second := cleared.frame_at (slot := slot) (fun here => (away here).elim)
    have row := tcpHostCall_other laws (slot := slot) (call := .SendWritten _ count false)
      (fun here => away (Eq.trans here named.row)) ran
    rw [left]
    exact ⟨⟨second.entry, rfl, id, fun _ => rfl⟩, row⟩

end StackGlue.Poll
