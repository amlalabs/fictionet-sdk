import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressPull
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt

/-! # Maintenance does not read the receive limit

Each stage on the stack with no limit is the same stage, with the same records, and the
limit stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect fictionet_layer_link

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem MaintenanceDrain.unlimited {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final) :
    MaintenanceDrain now (unboundedReceive link) ip records (unboundedReceive last) final ∧
      last.receive_limit = link.receive_limit := by
  induction run with
  | stop pull =>
    obtain ⟨same, limit⟩ := unboundedReceive_pull pull
    exact ⟨.stop same, limit⟩
  | record pull arrive failed _ ih =>
    obtain ⟨same, limit⟩ := unboundedReceive_pull pull
    exact ⟨.record same arrive failed ih.1, ih.2.trans limit⟩

theorem MaintenancePull.unlimited {before after : Stack R MB} {records : List MaintenanceRecord}
    (run : MaintenancePull before records after) :
    MaintenancePull (unlimitedStack before) records (unlimitedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  cases run with
  | idle owed early => exact ⟨.idle owed early, rfl⟩
  | drained due drain =>
    obtain ⟨same, limit⟩ := drain.unlimited
    exact ⟨.drained (before := unlimitedStack before) due same, limit⟩

theorem copied_unlimited {before after : Stack R MB} (run : Stack.copied before = ok after) :
    Stack.copied (unlimitedStack before) = ok (unlimitedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  have same : Stack.copied (unlimitedStack before) = (Stack.copied before >>= fun s => ok (unlimitedStack s)) := by
    unfold Stack.copied
    simp only [Std.bind_assoc, bind_tc_eq]
    refine LinkMarkFree.bind_congr' fun _ => LinkMarkFree.bind_congr' fun ⟨v4, v6⟩ => ?_
    iterate 4 refine LinkMarkFree.bind_congr' fun _ => ?_
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
  refine ⟨by rw [same, run]; exact Std.bind_ok _ _, ?_⟩
  rw [(copied_preserves_layers run).1]

theorem sync6_unlimited {before after : Stack R MB} {changed : Bool} (run : Stack.sync6 before = ok (changed, after)) :
    Stack.sync6 (unlimitedStack before) = ok (changed, unlimitedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  unfold Stack.sync6 at run ⊢
  obtain ⟨conf, read, run⟩ := Library.bind_ok_inv run
  rw [show (unlimitedStack before).ip = before.ip from rfl, read, Std.bind_ok]
  dsimp only at run ⊢
  split at run
  · rename_i same
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨by rw [ite_eq_left same], rfl⟩
  · rename_i other
    obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨copied, limit⟩ := copied_unlimited copy
    exact ⟨by rw [ite_eq_right other, copied, Std.bind_ok], limit⟩

#print axioms MaintenancePull.unlimited
#print axioms sync6_unlimited

end StackGlue.Poll
