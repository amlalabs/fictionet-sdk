import IpLayer.Top.Multicast.ReportsKept
import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper

/-! # While the stack sends, no report of a group becomes due -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- IP has no report of a group to send. -/
def NoneDue (ip : StackIp im) : Prop := ip.host.reports.len = 0#usize

theorem NoneDue.same {a b : StackIp im} (none_ : NoneDue a) (same : groupsRead b.host = groupsRead a.host) : NoneDue b := by
  unfold NoneDue
  rw [reports_of_groupsRead same]
  exact none_

theorem noneDueKeeper : IpSendKeeper (im := im) NoneDue where
  lower_progress {s _} ran none_ := by
    rcases IpEffect.ip_lower_progress_effect (ipMem im) s with same | same <;>
      (cases Library.ok_inj (same.symm.trans ran); exact none_)
  emit ran := emit_none_due ran
  unsent {_ _ now why} ran := unsent_none_due (now := now) (why := why) ran
  prepare ran none_ := none_.same (prepare_groups ran)
  path_mtu_clock ran none_ := none_.same (path_mtu_clock_groups ran)
  want ran none_ := by obtain ⟨_, _, rfl⟩ := IpEffect.want_only_updates_wake (ipMem im) ran; exact none_
  wrap ran none_ := none_.same (wrap_groups ran)
  inside call none_ := none_.same (local_groups call)

#print axioms noneDueKeeper

end StackGlue.Poll
