import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNotices
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseStack
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSlowSync

/-! # The law of `pull_phase`

Link's notices, the reports of both transports, the copy of IP's addresses, and the sync
of the sockets: each is a step of the model at the state the one before returned. No step
asks the device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `spec` is what IP has to meet, with the book of the control messages it owes. -/
theorem public_pull_phase_law {p : PublicProfile} (spec : PublicIpSpec p) : PublicPullPhaseLaw p := by
  intro before quiet next set run m at_ synced
  obtain ⟨drained, copied, heard, pulled, changed, calls⟩ := pull_phase_calls run
  obtain rfl := calls.returned
  have quietly : ∀ {a b c : p.State}, PublicSyncedStep p a b → PublicSyncedStep p b c → PublicSyncedStep p a c :=
    fun first second m at_ synced => (first m at_ synced).then (fun m' there synced => second m' there synced)
      fun _ _ ⟨x, d⟩ ⟨y, e⟩ => ⟨by rw [x, y]; rfl, e.trans d⟩
  have notices := public_notices_ran spec (before := before) calls.notices
  have reports := public_reports_ran (before := ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩)
    calls.reports
  have copy := public_copy_ran (before := ⟨{ before.ifaceState with stack := drained }, before.dev, pulled⟩) calls.copy
  refine quietly notices (quietly reports (quietly copy ?_)) m at_ synced
  cases calls.sync with
  | same | current => exact fun _ at_ synced => .still at_ synced
  | synced _ sync =>
    exact fun m at_ _ =>
      (public_slow_sync_law p (before := ⟨{ before.ifaceState with stack := copied }, before.dev, pulled⟩) sync m at_).weaken
        (fun _ h => h) fun _ _ _ h => h.1

#print axioms public_pull_phase_law

end StackGlue.Poll
