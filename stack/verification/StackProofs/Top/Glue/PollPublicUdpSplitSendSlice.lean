import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpSplitSendCommit
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # `send_written` and `send_slice`

A `send_slice` takes the socket's reservation away. And a `send_written` that queues
a datagram does what a `send_slice` of the octets in the run would do at that moment,
when the source check and the sizes found at `send_room` are still the ones native
code finds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- What any `send_slice` does to the reservations: none for a handle that names no
socket; else the socket's own is gone, whatever the answer, and no other entry or row
changes. -/
inductive UdpSendSliceGivesUp (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    (handle : sockets.UdpHandle) (after : UdpSocks) : Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) (same_ : after = before)
  | named {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry { entry.pending with len := core.num.Usize.MAX }))
      (rows : ∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j)

theorem udpSockets_send_slice_gives_up {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    UdpSendSliceGivesUp udp before handle after := by
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named rfl
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
    have entries := udpSplitEntryWritten_of_back readEs keepEs at_
      (udpEntryReserved entry { entry.pending with len := core.num.Usize.MAX })
    obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [mutRow, Std.bind_ok] at ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      rw [storage.rows.2.2.2 _ _ _ mutRow]
      exact .named selected entries fun _ _ => rfl
    | some row =>
      have others : ∀ next j, j ≠ slot → (rowsOf udp).row (rowBack (some next)) j =
          (rowsOf udp).row before.udp.rows j := fun next =>
        (udpSplitRowWritten_of_back storage.rows mutRow next).other
      obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨flow, _, ran⟩ := Library.bind_ok_inv ran
      cases flow with
      | Break residual =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact .named selected entries (others row)
      | Continue ends =>
        obtain ⟨loc, rem, check⟩ := ends
        obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
        cases b
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨b1, _, ran⟩ := Library.bind_ok_inv ran
        cases b1
        rotate_left
        · simp only [↓reduceIte] at ran
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact .named selected entries (others _)
        all_goals
          simp only [Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨⟨b, tx⟩, _, ran⟩ := Library.bind_ok_inv ran
          simp only [uncurry_apply_pair] at ran
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;>
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            exact .named selected entries (others _)

/-- After a `send_slice`, taken or refused, `send_written` is `InvalidCount`. -/
theorem udpSockets_send_written_after_slice {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp after handle = ok (.Err .InvalidCount, final) := by
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle refused => rw [named] at refused; cases Library.ok_inj refused
  | named selected entries =>
    exact udpSockets_send_written_of_none entriesLaw (entries.selects selected rfl) rfl

/-- A taken `send_written` is the `send_slice` of the octets in the run, when native
code would still find the reservation's source, check and size for them: the UDP layer
is the same after either, and so is every other field but the spent reservation. So
what is proved of a taken `send_slice` holds of it. -/
theorem udpSockets_send_written_as_slice {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    (keeps : SliceKeeps (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {to_ : sockets.udp.UdpTo}
    (stands : UdpRoomStands udp before handle slot row pending written) {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry} (named : UdpSplitEntryAt udp before handle slot entry)
    (current : udpSendEnds udp before st entry.df_mode row to_ pending.len =
      ok (.Ok (pending.local, pending.remote, pending.source))) (port : to_.remote.port = pending.port)
    (held : pending.source = .Unspecified ∨ udpStackHolds st pending.local = true)
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (.Ok (), after)) :
    ∃ sliced, sockets.udp_calls.UdpSockets.send_slice udp before st handle written to_ = ok (.Ok (), sliced) ∧
      sliced.udp = after.udp ∧ sliced = { after with entries := sliced.entries } := by
  obtain ⟨entry, selected, rfl⟩ := stands.entry
  obtain ⟨-, rfl⟩ := selected.unique named
  obtain ⟨limits, limitsAt, endsAt⟩ := Library.bind_ok_inv current
  have limitsAt' : ∀ t, sockets.udp_calls.UdpSockets.limits_to udp { before with entries := t } st entry.df_mode
      to_.remote.address = ok limits := by
    intro t
    generalize entry.df_mode = mode at limitsAt ⊢
    cases mode <;> exact limitsAt
  obtain ⟨pay, readPay, fits, inside⟩ := stands.bytes
  have size : Slice.len written = entry.pending.len :=
    UScalar.eq_of_val_eq ((UdpLayerRfc.slice_len_val written).trans stands.length)
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (stands.read.symm.trans readRow)
  cases udpSockets_send_written_call storage entriesLaw ran with
  | @queued _ slot' entry' row' tx sel _ placed reserved _ rows =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (stands.read.symm.trans rows.read))
    obtain ⟨entries, ran'⟩ := udpSockets_send_written_writes storage entriesLaw selected stands.active mutRow placed
      reserved
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans ran'))
    obtain ⟨pushed, push, _, _, same_⟩ := udpQueue_push_of_reserve storage.payload
      (by rw [size]; exact reserved) readPay (by rw [stands.length]; exact fits)
      (by rw [stands.length]; exact inside)
    obtain rfl := same_ keeps
    obtain ⟨es, entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot']? = some entry' := at_
    unfold sockets.udp_calls.UdpSockets.send_slice
    rcases held.imp_right unheld_of_udpStackHolds with unspecified | kept
    · rw [unspecified] at push
      simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, mutRow,
        size, limitsAt', endsAt, core.result.Result.Insts.CoreOpsTry.branch, port, unspecified, push, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl⟩
    · cases hc : entry'.pending.source <;> rw [hc] at push <;>
      simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, mutRow,
        size, limitsAt', endsAt, core.result.Result.Insts.CoreOpsTry.branch, port, hc, kept, Bool.false_eq_true,
        push, ↓reduceIte] <;>
      exact ⟨_, rfl, rfl, rfl⟩

end StackGlue.Poll
