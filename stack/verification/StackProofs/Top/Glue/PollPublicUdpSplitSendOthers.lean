import StackProofs.Top.Glue.PollPublicUdpSplitSendRun
import FictionetLayerUdp.Groups.Udp_refuse
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_set_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_take_icmp_error
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice

/-! # Native calls that make no reservation

`UdpReservationsKept` of some literal calls that may come between `send_room` and
`send_written`, and what it takes to show it of another. -/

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

theorem UdpReservationsKept.trans {udp : sockets.UdpMemory UM UE U P Rows Addr} {a b c : UdpSocks}
    (first : UdpReservationsKept udp a b) (second : UdpReservationsKept udp b c) : UdpReservationsKept udp a c := by
  intro slot tag pending here
  obtain ⟨mid, later⟩ := second slot tag pending here
  obtain ⟨there, sooner⟩ := first slot tag pending mid
  exact ⟨there, fun octets h => later octets (sooner octets h)⟩

/-- Each entry kept its tag and its reservation or has none, and each row kept the
storage of its send octets. Its queue may hold other entries. -/
theorem UdpReservationsKept.of_reads {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {old new : Slice sockets.UdpEntry} (readOld : (entriesOf udp).as_ref before.entries = ok old)
    (readNew : (entriesOf udp).as_ref after.entries = ok new)
    (entries : ∀ (i : Nat) next, new.val[i]? = some next → next.pending.len = core.num.Usize.MAX ∨
      ∃ entry, old.val[i]? = some entry ∧ entry.pending = next.pending ∧ entry.tag = next.tag)
    (rows : ∀ i next, (rowsOf udp).row after.udp.rows i = ok (some next) →
      ∃ row, (rowsOf udp).row before.udp.rows i = ok (some row) ∧ row.tx.payload = next.tx.payload) :
    UdpReservationsKept udp before after := by
  intro slot tag pending ⟨active, es, next, read, at_, isTag, isPending⟩
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  rcases entries _ _ at_ with none_ | ⟨entry, there, samePending, sameTag⟩
  · exact absurd (isPending ▸ none_) active
  refine ⟨⟨active, old, entry, readOld, there, sameTag.trans isTag, samePending.trans isPending⟩, ?_⟩
  intro octets holds row pay readRow readPay
  obtain ⟨row0, readRow0, payload⟩ := rows _ _ readRow
  exact holds row0 pay readRow0 (by rw [payload]; exact readPay)

/-- One entry written with its tag and its reservation. -/
theorem UdpSplitEntryWritten.kept_pending {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {slot : Usize} {entry next : sockets.UdpEntry}
    (written : UdpSplitEntryWritten udp before.entries after.entries slot entry next)
    (pending : next.pending = entry.pending) (tag : next.tag = entry.tag) (rows : after.udp.rows = before.udp.rows) :
    UdpReservationsKept udp before after := by
  obtain ⟨old, new, readOld, readNew, at0, isNew⟩ := written
  refine .of_reads readOld readNew (fun i e here => .inr ?_) fun i row here => ⟨row, by rw [← rows]; exact here, rfl⟩
  by_cases same_ : slot.val = i
  · subst same_
    rw [isNew, List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1] at here
    obtain rfl := Option.some.inj here
    exact ⟨entry, at0, pending.symm, tag.symm⟩
  · rw [isNew, List.getElem?_set_ne same_] at here
    exact ⟨e, here, rfl, rfl⟩

/-- One row written with the storage of its send octets. -/
theorem udpRow_write_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp))
    (entriesLaw : EntriesLaw udp) {before : UdpSocks} {slot : Usize} {row next : Socket U P}
    {back : Option (Socket U P) → Rows} (mutable : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, back))
    (payload : next.tx.payload = row.tx.payload) :
    UdpReservationsKept udp before { before with udp := { before.udp with rows := back (some next) } } := by
  obtain ⟨es, _, read, _, _⟩ := entriesLaw before.entries
  have written := udpSplitRowWritten_of_back laws mutable next
  refine .of_reads read read (fun i e here => .inr ⟨e, here, rfl, rfl⟩) fun i row' here => ?_
  by_cases same_ : i = slot
  · subst same_
    obtain rfl := Option.some.inj (Library.ok_inj (written.wrote.symm.trans here))
    exact ⟨row, written.read, payload.symm⟩
  · exact ⟨row', (written.other i same_).symm.trans here, rfl⟩

theorem udpQueue_pop_payload {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q q' : Queue M P}
    (ran : Queue.pop refM mutM refP mutP q = ok q') : q'.payload = q.payload := by
  cases (UdpQueue.pop_effect refM mutM refP mutP q q').1 ran <;> rfl

theorem udpSockets_set_options_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {options : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError}
    (ran : sockets.udp_calls.UdpSockets.set_options udp before handle options = ok (answer, after)) :
    UdpReservationsKept udp before after := by
  unfold sockets.udp_calls.UdpSockets.set_options at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl udp _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨⟨hop, b⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl udp _
    · obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
      obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
      obtain ⟨_, readEs', at_⟩ := selected.read
      obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
      have here : es[slot]? = some entry := at_
      simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact UdpSplitEntryWritten.kept_pending (udpSplitEntryWritten_of_back readEs keepEs at_ _) rfl rfl rfl

theorem udpSockets_take_icmp_error_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.take_icmp_error udp before handle = ok (answer, after)) :
    UdpReservationsKept udp before after := by
  unfold sockets.udp_calls.UdpSockets.take_icmp_error at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .refl udp _
  | Ok slot =>
    obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    simp only [core.result.Result.Insts.CoreOpsTry.branch, mutEs, core.slice.Slice.get_mut, Std.bind_ok,
      uncurry_apply_pair, here] at ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact UdpSplitEntryWritten.kept_pending (udpSplitEntryWritten_of_back readEs keepEs at_ _) rfl rfl rfl

theorem udpSockets_recv_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp))
    (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.recv udp before handle = ok (answer, after)) :
    UdpReservationsKept udp before after := by
  unfold sockets.udp_calls.UdpSockets.recv at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl udp _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨⟨o, back⟩, mutable, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      rw [storage.rows.2.2.2 _ _ _ mutable]; exact .refl udp _
    | some row =>
      obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
      cases front with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact udpRow_write_kept storage.rows entriesLaw mutable rfl
      | some m =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact udpRow_write_kept storage.rows entriesLaw mutable rfl

theorem udpSockets_recv_slice_kept {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {out out' : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.recv_slice udp before handle out = ok (answer, after, out')) :
    UdpReservationsKept udp before after := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2; exact .refl udp _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨⟨o, back⟩, mutable, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
      rw [storage.rows.2.2.2 _ _ _ mutable]; exact .refl udp _
    | some row =>
      obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
      cases front with
      | none =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
        exact udpRow_write_kept storage.rows entriesLaw mutable rfl
      | some m =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
          exact udpRow_write_kept storage.rows entriesLaw mutable rfl
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
          exact udpRow_write_kept storage.rows entriesLaw mutable rfl

/-- The layer drops the oldest datagram of a row, refused or no longer fitting. The
place the next one gets may move, the octets do not. -/
theorem udp_refuse_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp))
    (entriesLaw : EntriesLaw udp) {before : UdpSocks} {slot : Usize} {layer : Udp UM U P Rows Addr}
    (ran : Udp.refuse (memOf udp) before.udp slot = ok layer) :
    UdpReservationsKept udp before { before with udp := layer } := by
  unfold Udp.refuse at ran
  obtain ⟨⟨o, back⟩, mutable, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases o with
  | none =>
    obtain rfl := Library.ok_inj ran
    rw [storage.rows.2.2.2 _ _ _ mutable]; exact .refl udp _
  | some row =>
    obtain ⟨q, popped, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    exact udpRow_write_kept storage.rows entriesLaw mutable (udpQueue_pop_payload popped)

end StackGlue.Poll
