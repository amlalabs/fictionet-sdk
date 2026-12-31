import StackProofs.Effect.Sockets.UdpQueuesFound
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseLayer
import StackProofs.Top.Glue.PollUdpPublicTableSockets

/-! # The queues that places of the UDP table got

`UdpRefitTold udp after new_ slot octets`: places get their queues at an open, and the place `slot` has queues of no
octets now and no socket, or it has the queues of the new socket. So it is of each place whose queues changed in an open,
in a close and at the end of a poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `new_ h octets` says that `h` was opened on queues of `octets`. -/
def UdpRefitTold (udp : sockets.UdpMemory UM UE U P Rows Addr) (after : UdpSocks)
    (new_ : sockets.UdpHandle → Nat → Prop) (slot octets : Nat) : Prop :=
  udp.AT_OPEN = ok true ∧
    ((octets = 0 ∧ ∀ entries, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok entries →
      ∀ e, entries.val[slot]? = some e → e.state ≠ .Named) ∨ ∃ h, new_ h octets ∧ h.row.val = slot)

/-- The one that a new socket opened on `buffers` answers to. -/
abbrev UdpOpenedOn (buffers : sockets.layout.UdpBuffers) (answer : core.result.Result sockets.UdpHandle sockets.Full)
    (h : sockets.UdpHandle) (octets : Nat) : Prop := answer = .Ok h ∧ octets = buffers.bytes.val

variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {slot octets : Nat} (entriesLaw : SliceLawful
  udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
include entriesLaw

/-- A place without a new socket whose queues changed has none, and no socket. -/
private theorem left_told (reused : UdpTableReused udp before after) {i : Usize} {next : Socket U P} (at_ : i.val = slot)
    (read : (udpRowsOf udp).row after.udp.rows i = ok (some next))
    (has : ∃ list, (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref next.tx.payload = ok list ∧
      list.length = octets)
    (other : ∀ old, (udpRowsOf udp).row before.udp.rows i = ok (some old) →
      ¬ UdpLayerSim.SameMemory (udpMemOf udp) old next)
    (left : (∃ old, (udpRowsOf udp).row before.udp.rows i = ok (some old) ∧
        UdpLayerSim.SameMemory (udpMemOf udp) old next) ∨ udp.AT_OPEN = ok true ∧ UdpHasQueues udp next .NONE) :
    udp.AT_OPEN = ok true ∧ octets = 0 ∧
      ∀ entries, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok entries →
        ∀ e, entries.val[slot]? = some e → e.state ≠ .Named := by
  obtain ⟨_, was, same_⟩ | ⟨gives, none_⟩ := left
  · exact absurd same_ (other _ was)
  refine ⟨gives, (none_.octets has).trans (by simp [memory.QueueSizes.NONE]), fun entries now e found named => ?_⟩
  obtain ⟨old, _, was, -⟩ := entriesLaw before.entries
  obtain ⟨_, again, each⟩ := reused.entries old was
  cases Library.ok_inj (now.symm.trans again)
  have freed := each slot
  rw [found] at freed
  generalize seen : old.val[slot]? = e' at freed
  cases freed with
  | same =>
    have still := (reused.named old was i e (by rw [slice_getElem?_eq_val, at_]; exact seen) named).symm.trans read
    exact other next still (.refl _)
  | left | new => simp [sockets.UdpEntry.EMPTY] at named

variable (layer : UdpStorageLaws (udpMemOf udp)) (memory : UdpMemoryLaws udp)
include layer memory

theorem _root_.StackEffect.UdpSwept.told (swept : UdpSwept udp before after)
    (refit : UdpRowRefitted udp before.udp.rows after.udp.rows slot octets) :
    UdpRefitTold udp after (fun _ _ => False) slot octets := by
  obtain ⟨i, next, at_, read, has, other⟩ := refit
  exact .imp_right .inl (left_told entriesLaw (swept.reused layer entriesLaw memory) at_ read has other
    (swept.left layer memory entriesLaw i next read nofun))

/-- What the search for a row did to the queues. The row it found has those asked for, unless rows keep theirs. -/
private theorem searched {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) {sizes swept found mid}
    (fit : sizes.entries ≠ 0#usize ∧ SizesFit sizes) (sweep : sockets.udp.UdpSockets.sweep_leaving udp before = ok swept)
    (ran : UdpRowFound udp swept sizes found mid) :
    UdpQueuesLeft udp none before.udp.rows swept.udp.rows ∧ UdpQueuesLeft udp found swept.udp.rows mid.udp.rows ∧
      ∀ at_, found = some at_ → (udp.AT_OPEN = ok false ∧ mid = swept) ∨ udp.AT_OPEN = ok true ∧
        ∃ next, (udpRowsOf udp).row mid.udp.rows at_ = ok (some next) ∧ UdpHasQueues udp next sizes := by
  obtain ⟨_, again, left, _, occupied, _⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory table
  cases Library.ok_inj (sweep.symm.trans again)
  exact ⟨left.left layer memory entriesLaw, ran.left layer memory occupied.rowCount fit.2⟩

omit entriesLaw layer memory in
/-- Where rows keep their queues, a search only looks. -/
theorem _root_.StackEffect.UdpRowFound.looked {sizes swept found mid} (ran : UdpRowFound udp swept sizes found mid)
    (keeps : udp.AT_OPEN = ok false) :
    sockets.udp.UdpSockets.free_row udp swept sizes = ok found := by
  cases ran with
  | kept _ looked => exact looked
  | free gives | full gives | made gives => exact nomatch Library.ok_inj (keeps.symm.trans gives)

/-- **The queues of a new socket**: those asked for, or, where rows keep theirs, some that are no smaller. -/
theorem UdpTableAdd.opened {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    {buffers : sockets.layout.UdpBuffers} {h : sockets.UdpHandle} (add : UdpTableAdd udp before buffers (.Ok h) after) :
    buffers.datagrams ≠ 0#usize ∧ SizesFit ⟨buffers.datagrams, buffers.bytes⟩ ∧ ∃ slot next, slot.val = h.row.val ∧
      (udpRowsOf udp).row after.udp.rows slot = ok (some next) ∧
      ((udp.AT_OPEN = ok false ∧ ∃ held, Udp.queue_sizes (udpMemOf udp) after.udp slot = ok (some held) ∧
          buffers.datagrams.val ≤ held.entries.val ∧ buffers.bytes.val ≤ held.payload_bytes.val) ∨
        udp.AT_OPEN = ok true ∧ UdpHasQueues udp next ⟨buffers.datagrams, buffers.bytes⟩) := by
  cases add with
  | @named _ swept place _ _ _ _ asked fit sweep found _ _ _ named =>
    obtain ⟨-, -, given_⟩ := searched entriesLaw layer memory table fit sweep found
    cases Library.ok_inj asked
    refine ⟨fit.1, fit.2, place, ?_⟩
    cases named with
    | named row =>
      have at_ : place.val = h.row.val := by rw [row, U32.cast_Usize_val_eq]
      rcases given_ place rfl with ⟨keeps, rfl⟩ | ⟨gives, next, now, sized⟩
      · obtain ⟨_, again, _, _, occupied, _⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory table
        cases Library.ok_inj (sweep.symm.trans again)
        obtain ⟨held, suits, -⟩ := udpSockets_free_row_picked layer occupied (found.looked keeps)
        obtain ⟨next, now, -⟩ := udpQueueSizes_iff.mp suits.has
        exact ⟨next, at_, now, .inl ⟨keeps, held, suits.has, suits.entries, suits.octets⟩⟩
      · exact ⟨next, at_, now, .inr ⟨gives, sized⟩⟩

theorem UdpTableAdd.told {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    {buffers : sockets.layout.UdpBuffers} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (add : UdpTableAdd udp before buffers answer after)
    (refit : UdpRowRefitted udp before.udp.rows after.udp.rows slot octets) :
    UdpRefitTold udp after (UdpOpenedOn buffers answer) slot octets := by
  obtain ⟨i, next, at_, read, has, other⟩ := refit
  cases add with
  | misfit => exact absurd (.refl _) (other next read)
  | full _ fit sweep _ found _ reused =>
    obtain ⟨first, second, -⟩ := searched entriesLaw layer memory table fit sweep found
    exact .imp_right .inl (left_told entriesLaw reused at_ read has other ((first.trans second) i next read nofun))
  | @named sizes swept place mid entries h _ asked fit sweep found free reused readMid named =>
    obtain ⟨first, second, given_⟩ := searched entriesLaw layer memory table fit sweep found
    cases Library.ok_inj asked
    cases named with
    | named row _ _ _ _ left =>
      by_cases here : i = place
      · subst here
        rcases given_ i rfl with ⟨keeps, rfl⟩ | ⟨gives, _, now, sized⟩
        · rcases first i next read nofun with ⟨_, was, same_⟩ | ⟨gives, -⟩
          · exact absurd same_ (other _ was)
          · exact nomatch Library.ok_inj (keeps.symm.trans gives)
        · cases Library.ok_inj (now.symm.trans read)
          exact ⟨gives, .inr ⟨h, ⟨rfl, sized.octets has⟩, by rw [← at_, row, U32.cast_Usize_val_eq]⟩⟩
      · refine (left_told entriesLaw reused at_ read has other
          ((first.trans second) i next read fun is => here (Option.some.inj is).symm)).imp_right fun told => .inl (told.imp_right fun unnamed last now e there => ?_)
        cases Library.ok_inj (left.symm.trans now)
        rw [Slice.set_opt_val_eq, list_set_opt_some, List.getElem?_set_ne (fun is => here (UScalar.eq_of_val_eq (at_.trans is.symm)))] at there
        exact unnamed _ readMid e there

omit entriesLaw layer memory in
theorem UdpCloseOutcome.told {h : sockets.UdpHandle} {closed_ : Usize} {entries : Slice sockets.UdpEntry}
    {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h closed_ entries entry row) {rows : Rows}
    (written : ∀ i, (udpRowsOf udp).row rows i =
      if i = closed_ then ok (row.map UdpQueue.closed) else (udpRowsOf udp).row before.udp.rows i)
    (refit : UdpRowRefitted udp rows after.udp.rows slot octets) :
    UdpRefitTold udp after (fun _ _ => False) slot octets := by
  obtain ⟨i, next, at_, read, has, other⟩ := refit
  have was := written i
  split at was
  · next here =>
    subst here
    cases row with
    | none => cases Library.ok_inj ((closed.none_ rfl).symm.trans read)
    | some old =>
      obtain ⟨gives, none_⟩ := (closed.queues old next rfl read).resolve_left (other _ was ·.1)
      refine ⟨gives, .inl ⟨(none_.octets has).trans (by simp [memory.QueueSizes.NONE]), fun last now e there => ?_⟩⟩
      cases Library.ok_inj (closed.entriesAfter.symm.trans now)
      rw [← at_, Slice.set_opt_val_eq, list_set_opt_some,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp closed.selected).1] at there
      cases there
      simp only [udpRemovedEntry]
      split <;> simp
  · next here => exact absurd (.refl _) (other next (was.trans ((closed.others i here).symm.trans read)))


end StackGlue.Poll
