import RfcFormUdp.ResolutionForm

/-! Between public calls, a failed datagram still in a socket queue has a
SEND result ahead of it. Intermediate states during a callback may refill
that slot before returning. -/

set_option autoImplicit false

namespace Udp.Host

def RunWithResolution.ReportSlotSound (q : RunWithResolution) : Prop :=
  q.udp.errors = [] → ∀ packet ∈ q.pending, packet.resolution.isFailed = false

private theorem reportSlot_remove {earlier later : List PendingSend} {packet : PendingSend}
    (prior : ∀ entry ∈ earlier ++ packet :: later, entry.resolution.isFailed = false) :
    ∀ entry ∈ earlier ++ later, entry.resolution.isFailed = false := by
  intro entry member
  apply prior
  rcases List.mem_append.mp member with here | there
  · exact List.mem_append_left _ here
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ there)

theorem RunWithResolution.ReportSlotSound.ordinary {Message : Type}
    {before after : RunWithResolution} {event : Ev Message} {facts : Facts}
    (sound : before.ReportSlotSound)
    (step : ResolutionEvent.step facts before (.ordinary event) after)
    (preservesSlot : ∀ reason, event ≠ .deliverError reason) :
    after.ReportSlotSound := by
  obtain ⟨_, _, _, ordinary, pending⟩ := step
  intro empty
  cases event with
  | step e answer =>
    have same := (runStep_step_iff.mp ordinary).errors
    rw [pending]
    intro entry member
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    exact sound (same.symm.trans empty) old here
  | bound h f d request places p slot =>
    exact pending ▸ sound ((runStep_bound_iff.mp ordinary).errors.symm.trans empty)
  | take f request source slot =>
    have same := (runStep_take_iff.mp ordinary).errors
    rw [pending]
    intro entry member
    rcases List.mem_append.mp member with earlier | added
    · exact sound (same.symm.trans empty) entry earlier
    · obtain rfl := List.mem_singleton.mp added
      rfl
  | send f request source unit =>
    have same := (runStep_send_iff.mp ordinary).errors
    obtain ⟨earlier, packet, later, position, _, _, _, remaining⟩ := pending
    rw [remaining]
    apply reportSlot_remove (packet := packet)
    rw [← position]
    exact sound (same.symm.trans empty)
  | failSend f request source reason =>
    have same := (runStep_failSend_iff.mp ordinary).errors
    obtain ⟨earlier, packet, later, position, _, _, _, remaining⟩ := pending
    rw [remaining]
    apply reportSlot_remove (packet := packet)
    rw [← position]
    exact sound (same.symm.trans empty)
  | failEnded f request source reason =>
    have same := (runStep_failEnded_iff.mp ordinary).errors
    obtain ⟨earlier, packet, later, position, _, _, _, remaining⟩ := pending
    rw [remaining]
    apply reportSlot_remove (packet := packet)
    rw [← position]
    exact sound (same.symm.trans empty)
  | takeError reason =>
    have filled := (runStep_takeError_iff.mp ordinary).errors
    rw [filled] at empty
    simp at empty
  | deliverError reason => exact (preservesSlot reason rfl).elim
  | upperRefusal =>
    have same : after.udp = before.udp := ordinary
    exact pending ▸ sound (by rw [← same]; exact empty)

private theorem reportSlot_wait {before after : List PendingSend} {token : Nat}
    (marked : WaitOnResolution token before after)
    (sound : ∀ packet ∈ before, packet.resolution.isFailed = false) :
    ∀ packet ∈ after, packet.resolution.isFailed = false := by
  cases marked with
  | wait earlier later packet _ =>
    intro entry member
    rcases List.mem_append.mp member with here | later
    · exact sound entry (List.mem_append_left _ here)
    · rcases List.mem_cons.mp later with rfl | tail
      · rfl
      · exact sound entry (List.mem_append_right _ (List.mem_cons_of_mem _ tail))

theorem RunWithResolution.ReportSlotSound.waiting {Message : Type}
    {before after : RunWithResolution} {token : Nat} {facts : Facts}
    (sound : before.ReportSlotSound)
    (step : ResolutionEvent.step (Message := Message) facts before (.notice (.waiting token)) after) :
    after.ReportSlotSound := by
  obtain ⟨_, _, same, marked⟩ := step
  intro empty
  cases marked with
  | waiting waiting =>
    exact reportSlot_wait waiting (sound (by rw [← same]; exact empty))

end Udp.Host
