import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame

/-! # `send_written` on a reached state

It is the step of the model, or the datagram it queued is one of two the source history
has no place for yet: its check is out of date, or it is from 0.0.0.0 under the address
acquisition permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The entries still stand for the rows after `send_written`, whatever it answers. -/
theorem UdpSendWrittenCall.occupied {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} (call : UdpSendWrittenCall udp before handle answer after)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64) :
    UdpSocketOccupiedTable udp after capacity := by
  cases call with
  | invalidHandle => exact table
  | noRoom selected _ entries frame | noRow selected _ _ entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, fun _ _ => by rw [frame]⟩ table (by rw [frame]) (by rw [frame])
      (by rw [frame]) (selected.named table minted) rfl rfl rfl
  | moved selected _ _ _ _ rows entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, fun j _ => rows.rows j⟩ table (by rw [frame]) (by rw [frame]) rows.count
      (selected.named table minted) rfl rfl rfl
  | queued selected _ _ _ _ rows entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, rows.other⟩ table (by rw [frame]) (by rw [frame]) rows.count
      (selected.named table minted) rfl rfl rfl

/-- A refused `send_written` leaves every row as it read. -/
theorem UdpSendWrittenCall.refused {before after : UdpSocks} {handle : sockets.UdpHandle} {why : sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before handle (.Err why) after) :
    UdpRowsExtEq (udpMemOf udp) before.udp after.udp := by
  cases call with
  | invalidHandle => exact .refl _ _
  | noRoom _ _ _ frame | noRow _ _ _ _ frame => rw [frame]; exact .refl _ _
  | moved _ _ _ _ _ rows _ frame => exact ⟨by rw [frame], rows.count, rows.rows⟩

/-- The reservation it commits is gone, whatever it answers, and the others stay. -/
theorem UdpSendWrittenCall.rooms_made {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} (call : UdpSendWrittenCall udp before handle answer after)
    (rooms : UdpRoomsMade udp before) : UdpRoomsMade udp after := by
  cases call with
  | invalidHandle => exact rooms
  | noRoom _ _ entries frame | noRow _ _ _ entries frame =>
    exact rooms.slot ⟨entries, fun _ _ => by rw [frame]⟩ fun stands =>
      absurd (by simp only [udpEntryReserved, sockets.udp.Pending.NONE]) stands
  | moved _ _ _ _ _ rows entries =>
    exact rooms.slot ⟨entries, fun j _ => rows.rows j⟩ fun stands =>
      absurd (by simp only [udpEntryReserved, sockets.udp.Pending.NONE]) stands
  | queued _ _ _ _ _ rows entries =>
    exact rooms.slot ⟨entries, rows.other⟩ fun stands =>
      absurd (by simp only [udpEntryReserved, sockets.udp.Pending.NONE]) stands

theorem UdpSendWrittenCall.report_slot {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} (call : UdpSendWrittenCall udp before handle answer after) :
    after.udp.send_error = before.udp.send_error ∧ after.udp.send_error_at = before.udp.send_error_at := by
  cases call with
  | invalidHandle => exact ⟨rfl, rfl⟩
  | noRoom _ _ _ frame | noRow _ _ _ _ frame | moved _ _ _ _ _ _ _ frame | queued _ _ _ _ _ _ _ frame =>
    rw [frame]; exact ⟨rfl, rfl⟩

end Native

/-- The send a taken `send_written` made: the reservation of its entry, from its row, with
the octets that lie in the run. -/
def udpWrittenSend {U P : Type} (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry) (octets : List U8) :
    PublicUdpSend :=
  ⟨slot, ⟨⟨entry.pending.remote, entry.pending.port⟩, some entry.pending.local⟩, row.port, octets, entry.hop_limit,
    entry.df_mode, entry.pending.local, entry.pending.source⟩

/-- What `send_room` checked of the reservation is what native code asks of a send. -/
theorem UdpRoomMade.shape {U P : Type} {row : Socket U P} {entry : sockets.UdpEntry} {octets : List U8}
    (made : UdpRoomMade row entry.pending) (slot : Usize) : UdpSendShape (udpWrittenSend slot row entry octets) := by
  obtain ⟨srcPort, dstPort, family, remote, _⟩ := made
  refine ⟨srcPort, dstPort, ?_, ?_⟩ <;> dsimp only [udpWrittenSend]
  · revert family
    cases entry.pending.local <;> cases entry.pending.remote <;> intro family <;> first | rfl | exact family.elim
  · revert family remote
    cases entry.pending.local <;> cases entry.pending.remote <;> intro family remote
    · exact .inl ⟨_, rfl, _, rfl, remote⟩
    · exact family.elim
    · exact family.elim
    · exact .inr ⟨_, rfl, _, rfl, remote⟩

/-- The datagram a taken `send_written` queued has no place in the source history yet. -/
structure UdpWrittenWaits {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : sockets.udp.UdpSockets UM UE U P Rows Addr) (handle : sockets.UdpHandle) : Prop where
  entry : ∃ slot entry, UdpSplitEntryAt udp before handle slot entry ∧
    (entry.pending.source = .Unspecified ∧ UdpUnspecified4 entry.pending.local ∨
      entry.pending.source = .Held ∧ check (udpMemOf udp).AddressListInst before.udp.source4 before.udp.source6
        before.udp.addresses entry.pending.local = ok .Unchecked)

/-- `udpSendWritten` moves a reached state to a reached state, or waits. -/
theorem PublicCall.udpSendWritten_steps_or_waits {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.udp.UdpSendError} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.udpSendWritten (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withUdp next)).Steps model ∨ answer = .Ok () ∧ UdpWrittenWaits p.udp before.sockets.udp handle := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have call := udpSockets_send_written_call storage p.storage.udpEntries ran
  have table := call.occupied reached.udp.carrier.table minted
  have rooms := reached.udp.rooms
  have roomsNext := call.rooms_made rooms
  have slot_ := call.report_slot
  cases answer with
  | Err why =>
    have same_ := call.refused
    exact .inl (.udpRan (run := []) (items := []) rfl reached (fun _ here => nomatch here) table
      roomsNext slot_ fun q tagged st =>
      ⟨q, by simpa using (st.framed laws (same_.sourceFrame _)).2 (by rw [same_.sameFields])⟩)
  | Ok _ =>
    cases call with
    | @queued _ slot entry row tx selected reserved placed _ appended rows entries frame =>
    obtain ⟨old, read, here⟩ := selected.read
    obtain ⟨row', at_, made⟩ := rooms old slot entry read here reserved
    obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans rows.read))
    obtain ⟨_, q₀, tagged₀, st₀⟩ := reached.udp.carrier.rows
    have answer_ := fun c (cfg : SimConfig (udpMemOf p.udp) c before.sockets.udp.udp.source4
        before.sockets.udp.udp.source6 before.sockets.udp.udp.size4_max before.sockets.udp.udp.size6_max
        before.sockets.udp.udp.addresses before.sockets.udp.udp.send_error before.sockets.udp.udp.send_error_at) =>
      UdpEffect.check_eq cfg.addresses before.sockets.udp.udp.source4 before.sockets.udp.udp.source6 entry.pending.local
    by_cases current : entry.pending.source = .Unchecked ∨ entry.pending.source = .Held ∧
        check (udpMemOf p.udp).AddressListInst before.sockets.udp.udp.source4 before.sockets.udp.udp.source6
          before.sockets.udp.udp.addresses entry.pending.local = ok .Held
    swap
    · refine .inr ⟨rfl, slot, entry, selected, ?_⟩
      rcases made.check with h | h | h
      · exact absurd (.inl h) current
      · refine .inr ⟨h, ?_⟩
        have is_ := answer_ _ st₀.body.config
        rw [is_]
        unfold UdpEffect.checkOf at is_ ⊢
        split at is_
        · exact absurd (.inr ⟨h, is_⟩) current
        · rename_i no; rw [ite_eq_right no]
      · exact .inl h
    have inside : slot.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (rows.read.symm.trans
        (laws.past _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row' inside rows.read).tx
    obtain ⟨met', view⟩ := appended.view (m := udpSplitMeta row' entry) queue.view placed
    have fits := (udpPlace_placement queue.view placed).fits
    have wrote : UdpSendRowWritten (udpMemOf p.udp) before.sockets.udp.udp next.udp slot row' { row' with tx := tx } :=
      ⟨by rw [frame], rows.count, rows.read, rows.wrote, rows.other, rfl, rfl, rfl, rfl, rfl⟩
    let s := udpWrittenSend slot row' entry (octetsOf pay.val (udpSplitMeta row' entry))
    refine .inl (.udpAccepted rfl reached table roomsNext slot_ s es.length fun q tagged st => ?_)
    refine st.pushed (s := s) model.base.udpLayer.send_facts inside wrote
      ⟨queue.view, view, rfl, fun _ _ => rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩ (made.shape slot) ?_
    · show entry.pending.len.val = (octetsOf pay.val (udpSplitMeta row' entry)).length
      have : pay.val.length = pay.length := rfl
      simp only [octetsOf, udpSplitMeta, UdpBuild.queueMeta, List.length_take, List.length_drop]
      omega
    · rcases current with h | ⟨h, held⟩
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        have cfg := st.body.config
        rw [answer_ _ cfg, cfg.source4, cfg.source6] at held
        exact Library.ok_inj held

#print axioms PublicCall.udpSendWritten_steps_or_waits

end StackGlue.Poll
