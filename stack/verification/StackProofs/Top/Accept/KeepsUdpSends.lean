import StackProofs.Top.Accept.UdpSendItems
import StackProofs.Top.Accept.UdpEntryWrittenOf
import StackProofs.Top.Glue.PollNetTraceStepUdpSendRoom
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice

/-! # The step law for the SENDs of a UDP socket

`send_slice`, and `send_room` with `send_written`, write the send queue of one row and the reservation of its entry. A
room that is given is the reservation, in the place of an earlier one; `send_written` and `send_slice` give it up; a
refused `send_room` leaves it. The ledger holds a placed datagram as the entry does (`DraftAsPlaced`).

Three of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {set set' : p.Sockets} {g told : Program}
  {r : Records} {handle : sockets.UdpHandle}

/-! ## The table -/

/-- The entries stay, and the ledger may have given the placed datagram up where the entry holds none. -/
theorem UdpTableOf.same_entries (table : UdpTableOf set g r) (entries : set'.udp.entries = set.udp.entries)
    (queues : ∀ slot row, (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row) →
      ∃ row', (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some row') ∧
        UdpRxGrown (udpMemOf p.udp) row.rx row'.rx)
    (told_ : told = g ∨ told = { g with draft := put g.draft handle none })
    (placed : (told.draft handle).isSome ↔ ∃ e, UdpNamed set' handle e ∧ e.pending.len ≠ core.num.Usize.MAX) :
    UdpTableOf set' told r := by
  have at_ : ∀ row e, UdpEntryAt set' row e ↔ UdpEntryAt set row e := fun _ _ => by simp only [UdpEntryAt, entries]
  have rows : SameUdpRows set set' :=
    ⟨fun _ e here => ⟨e, (at_ _ e).mp here, rfl, rfl, rfl⟩, fun _ e here => ⟨e, (at_ _ e).mpr here, rfl, rfl, rfl⟩, queues⟩
  have back : ∀ h e, UdpNamed set' h e → UdpSocketOf g h e := fun h e named =>
    table.udp h e ⟨named.1, (at_ _ e).mp named.2.1, named.2.2⟩
  rcases told_ with rfl | rfl
  · exact table.same_rows rows (.set _ _ _ _ _) back table.drafted
  · refine table.same_rows rows (.set g _ _ _ _) (fun h e named => ?_) table.drafted
    by_cases is : h = handle
    · subst is
      have none_ : e.pending.len = core.num.Usize.MAX := by
        by_contra some_
        simpa [put] using placed.mpr ⟨e, named, some_⟩
      exact { back h e named with placed := by simp [put, none_], draft := by simp [put] }
    · exact (back h e named).same ⟨rfl, rfl, by simp [put, is]⟩ rfl

/-- The reservation of one entry is given up, and so is the placed datagram. -/
theorem UdpTableOf.gave_up (table : UdpTableOf set g r) {slot : Usize} {entry : sockets.UdpEntry}
    {gone : sockets.udp.Pending} (selected : sockets.udp.UdpSockets.row_of p.udp set.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry (udpEntryReserved entry gone))
    (none_ : gone.len = core.num.Usize.MAX) (rows : SameUdpRows set set')
    (told_ : told = g ∨ told = { g with draft := put g.draft handle none }) (draft : told.draft handle = none) :
    UdpTableOf set' told r := by
  rcases told_ with rfl | rfl <;>
    exact table.written selected written rfl rows (.set _ _ _ _ _)
      (fun named => { table.udp handle entry named with
        placed := by simp_all [put, udpEntryReserved], draft := by simp_all [put] })
      (fun _ ne => ⟨rfl, rfl, by simp [put, ne]⟩) table.drafted

/-- After one entry was written, its handle names what was written. -/
theorem named_of_written {slot : Usize} {entry entry' e : sockets.UdpEntry} (named : UdpNamed set' handle e)
    (at_ : slot.val = handle.row.val)
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry') : e = entry' := by
  obtain ⟨old, new, -, now, was, value⟩ := written
  obtain ⟨-, ⟨es, read, here⟩, -⟩ := named
  cases Library.ok_inj (now.symm.trans read)
  rw [value, ← at_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at here
  exact (Option.some.inj here).symm

/-- A handle the table refuses names no entry. -/
theorem not_named_of_refused {e : sockets.UdpEntry}
    (refused : sockets.udp.UdpSockets.row_of p.udp set.udp handle = ok (.Err ())) : ¬ UdpNamed set handle e :=
  fun ⟨_, ⟨_, read, here⟩, tag⟩ => udp_named_not_refused read here tag refused

/-! ## The rows -/

/-- Rows of which one has another send queue keep their receive queues. -/
private theorem queues_of_sent {rows rows' : p.Rows} {slot : Usize} {row : Socket p.U p.P} {tx : Queue p.U p.P}
    (read : (udpRowsOf p.udp).row rows slot = ok (some row))
    (wrote : (udpRowsOf p.udp).row rows' slot = ok (some { row with tx := tx }))
    (other : ∀ j, j ≠ slot → (udpRowsOf p.udp).row rows' j = (udpRowsOf p.udp).row rows j)
    (at_ : Usize) (was : Socket p.U p.P) (here : (udpRowsOf p.udp).row rows at_ = ok (some was)) :
    ∃ now, (udpRowsOf p.udp).row rows' at_ = ok (some now) ∧ UdpRxGrown (udpMemOf p.udp) was.rx now.rx := by
  by_cases is : at_ = slot
  · subst is
    cases Library.ok_inj (read.symm.trans here)
    exact ⟨_, wrote, .refl _⟩
  · exact ⟨was, (other at_ is).trans here, .refl _⟩

private theorem queues_of_same {rows rows' : p.Rows}
    (same : ∀ j, (udpRowsOf p.udp).row rows' j = (udpRowsOf p.udp).row rows j) (at_ : Usize) (was : Socket p.U p.P)
    (here : (udpRowsOf p.udp).row rows at_ = ok (some was)) :
    ∃ now, (udpRowsOf p.udp).row rows' at_ = ok (some now) ∧ UdpRxGrown (udpMemOf p.udp) was.rx now.rx :=
  ⟨was, (same at_).trans here, .refl _⟩

/-! ## The three calls -/

/-- A room that was given is shorter than the mark for none. -/
private theorem room_length {m : PublicModel p} (reached : PublicReached p before m) {slot : Usize}
    {row : Socket p.U p.P} {tx : Queue p.U p.P} {place len : Usize} {written : Slice U8}
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (filled : UdpRoomFilled (udpMemOf p.udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx place written)
    (length : written.length = len.val) : len ≠ core.num.Usize.MAX := by
  obtain ⟨_, _, pay, view⟩ := (reached.udpQueuesRead slot row read).2
  obtain ⟨old, _, readOld, _, fits, _⟩ := filled.bytes
  cases Library.ok_inj (readOld.symm.trans view.hpay)
  have := view.fitsP
  rintro rfl
  have : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX]
  have : 0 < Usize.max := by scalar_tac
  omega

theorem keepsProgram_udpSendRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (len : Usize)
    (to_ : sockets.udp.UdpTo) (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError)
    (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → p.UdpTable) (written : Slice U8)
    (ran : sockets.udp_calls.UdpSockets.send_room p.udp before.sockets.udp before.ifaceState.stack handle len to_ =
      ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    KeepsProgram o s
      (PublicCall.udpSendRoom (p := p) (before := before) handle minted len to_ answer back written ran length) := by
  intro n m next seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  refine stands.keeps_send saw shown rfl read tells clock rfl fun table => ?_
  have told_ := tells.2.1
  rw [shown.said] at told_ placed
  change DraftAsPlaced _ told (.udpRoom handle len to_ (octetsLent (loanReturned answer written))) at placed
  have done := udpSockets_send_room_call p.storage.udpLayer p.storage.udpEntries ran written length
  rw [show udpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at done
  generalize back (loanReturned answer written) = now at done placed ⊢
  cases done with
  | invalidHandle | noRow => exact table.same_entries rfl (queues_of_same fun _ => rfl) told_.2.2.1 placed
  | ends _ _ _ kept | unheld _ _ _ _ _ kept | full _ _ _ _ kept =>
    have entries : now.entries = before.sockets.udp.entries := by rw [kept.frame]
    exact table.same_entries entries (queues_of_same kept.rows.rows) told_.2.2.1 placed
  | room selected _ _ _ shown_ filled rows entries =>
    obtain ⟨-, -, size, -, rfl⟩ := told_
    have short := room_length stands.reached rows.read filled size
    exact table.written selected.selected entries rfl
      (sameUdpRows_of_written entries rfl rfl rfl (queues_of_sent rows.read rows.wrote rows.other)) (.set g _ _ _ _)
      (fun named => { table.udp handle _ named with
        placed := by simp [put, udpEntryReserved, short]
        draft := by rintro data to' is; simp [put] at is; obtain ⟨rfl, rfl⟩ := is; exact ⟨size.symm, rfl, rfl⟩ })
      (fun _ ne => ⟨rfl, rfl, by simp [put, ne]⟩)
      fun h => by simp only [put]; split <;> [exact le_rfl; exact table.drafted h]

private theorem none_len : sockets.udp.Pending.NONE.len = core.num.Usize.MAX := by simp [sockets.udp.Pending.NONE]

theorem keepsProgram_udpSendWritten (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.UdpSendError) (now : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.udpSendWritten (p := p) (before := before) handle minted answer now ran) := by
  intro n m next seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  refine stands.keeps_send saw shown rfl read tells clock rfl fun table => ?_
  have told_ := tells.2.1
  rw [shown.said] at told_
  obtain rfl : told = { g with draft := put g.draft handle none } := by
    cases answer <;> [exact told_.2.1; exact told_.2.2.1]
  cases udpSockets_send_written_call p.storage.udpLayer p.storage.udpEntries ran with
  | invalidHandle refused =>
    exact table.same_entries rfl (queues_of_same fun _ => rfl) (.inr rfl)
      (by simpa [put] using fun e named => (not_named_of_refused refused named).elim)
  | noRoom selected _ entries frame | noRow selected _ _ entries frame =>
    exact table.gave_up selected.selected entries none_len (sameUdpRows_of_written entries rfl rfl rfl
      (queues_of_same fun _ => by rw [show now.udp = before.sockets.udp.udp by rw [frame]])) (.inr rfl)
      (by simp [put])
  | moved selected _ _ _ _ rows entries =>
    exact table.gave_up selected.selected entries none_len
      (sameUdpRows_of_written entries rfl rfl rfl (queues_of_same rows.rows)) (.inr rfl) (by simp [put])
  | queued selected _ _ _ _ rows entries =>
    exact table.gave_up selected.selected entries none_len
      (sameUdpRows_of_written entries rfl rfl rfl (queues_of_sent rows.read rows.wrote rows.other)) (.inr rfl)
      (by simp [put])

theorem keepsProgram_udpSendSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (to_ : sockets.udp.UdpTo) (answer : core.result.Result Unit sockets.udp.UdpSendError) (now : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ =
      ok (answer, now)) :
    KeepsProgram o s
      (PublicCall.udpSendSlice (p := p) (before := before) handle minted data to_ answer now ran) := by
  intro n m next seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  refine stands.keeps_send saw shown rfl read tells clock rfl fun table => ?_
  have told_ := tells.2.1
  rw [shown.said] at told_ placed
  have gone : told = g ∨ told = { g with draft := put g.draft handle none } := by
    cases answer <;> [exact .inr told_.2.1; exact told_.2.2.1]
  have queues : ∀ at_ was, (udpRowsOf p.udp).row before.sockets.udp.udp.rows at_ = ok (some was) →
      ∃ after, (udpRowsOf p.udp).row now.udp.rows at_ = ok (some after) ∧
        UdpRxGrown (udpMemOf p.udp) was.rx after.rx := by
    cases answer with
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, wrote⟩ :=
        udpSockets_send_slice_pushed p.storage.udpLayer p.storage.udpEntries ran
      exact queues_of_sent wrote.read wrote.written wrote.other
    | Err _ =>
      obtain ⟨_, same, _⟩ := udp_send_slice_refused_of_run p.storage.udpLayer p.storage.udpEntries ran
      exact queues_of_same same.rowEq
  cases udpSockets_send_slice_gives_up p.storage.udpLayer p.storage.udpEntries ran with
  | invalidHandle refused same =>
    subst same
    cases answer with
    | Err _ => exact table.same_entries rfl (queues_of_same fun _ => rfl) gone placed
    | Ok _ =>
      obtain rfl := told_.2.1
      exact table.same_entries rfl (queues_of_same fun _ => rfl) (.inr rfl)
        (by simpa [put] using fun e named => (not_named_of_refused refused named).elim)
  | named selected entries =>
    refine table.gave_up selected.selected entries rfl (sameUdpRows_of_written entries rfl rfl rfl queues) gone ?_
    cases answer with
    | Ok _ => obtain rfl := told_.2.1; simp [put]
    | Err _ =>
      by_contra some_
      obtain ⟨e, named, held⟩ := placed.mp (Option.isSome_iff_ne_none.mpr some_)
      obtain rfl := named_of_written named selected.row (set := before.sockets) entries
      exact held rfl

#print axioms keepsProgram_udpSendRoom
#print axioms keepsProgram_udpSendWritten
#print axioms keepsProgram_udpSendSlice

end StackAccept
