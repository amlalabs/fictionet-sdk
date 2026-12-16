import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import LinkLayer.Effect.Pull

/-! # The book of owed messages through the pull of a `poll_maintenance`

Each record Link owes is one arrival at IP, and then one read of the failed lookup. Link
owes notices alone, so no datagram arrives there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {before : IpOwedPoint R MB} {l : List IpNativeRoutedEv}

private theorem notice_owed {now : U64} {link next : DrainLink} {ip taken read : DrainIp R MB} {item : MaintenanceRecord}
    (pull : linkPull link now = ok (.Up item.notice, next))
    (arrive : deliver_link_up_notice ip now item.notice = ok (true, taken))
    (failed : takeResolutionFailure taken = ok (item.discarded, read)) (owed : IpOwedAt before ip l) :
    IpOwedAt before read l := by
  have notice := LinkEffect.pull_up_notice StackEffect.Tx.linkMem link now pull
  unfold deliver_link_up_notice at arrive
  obtain ⟨⟨answer, after⟩, arrived, arrive⟩ := Library.bind_ok_inv arrive
  have same : after = taken := by cases answer <;> exact (Library.ok_pair_inj arrive).2
  subst same
  have keeps := IpCallKeeps.arrive_of (now := now) (fun _ _ packet => by rw [packet] at notice; exact notice.elim) arrived
  have first := owed.call (.arrive arrived) keeps
  have host : read.host = after.host := by
    change (ipTakes R MB).LayerInst.take_failed_v6 after = _ at failed
    rw [← (Library.ok_pair_inj ((IpEffect.ip_take_failed_v6_effect (StackEffect.Tx.ipMem R MB) after).symm.trans failed)).2]
  refine first.call (now := now) (.takeFailed6 failed) ?_
  unfold IpCallKeeps
  rw [host]; exact .refl _ _

theorem MaintenanceDrain.owed {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final)
    (owed : IpOwedAt before ip l) : IpOwedAt before final l := by
  induction run with
  | stop => exact owed
  | record pull arrive failed _ ih => exact ih (notice_owed pull arrive failed owed)

theorem MaintenancePull.owed {start after : Stack R MB} {records : List MaintenanceRecord}
    (run : MaintenancePull start records after) (owed : IpOwedAt before start.ip l) : IpOwedAt before after.ip l := by
  cases run with
  | idle => exact owed
  | drained _ drain => exact drain.owed owed

#print axioms MaintenanceDrain.owed
#print axioms MaintenancePull.owed

end StackGlue.Poll
