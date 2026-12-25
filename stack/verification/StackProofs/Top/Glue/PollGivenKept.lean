import IpLayer.Top.Held4
import IpLayer.Top.SettersKept
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper

/-! # Every call of IP but a configuration keeps its IPv4 settings

So a property of IP that reads nothing else stays (`IpKeeper.of_given4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {P : StackEffect.StackIp R MB → Prop}
  (reads : ∀ {a b : StackEffect.StackIp R MB}, given4 b.host = given4 a.host → P a → P b)
include reads

theorem IpKeeper.of_given4 : IpKeeper P where
  arrive ran := reads (arrive_given4 StackDriven.ipMem_laws ran)
  unblocked ran := by cases Library.ok_inj ((IpEffect.ip_unblocked_effect (ipMem R MB) _).symm.trans ran); exact reads rfl
  lower_progress ran := by
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) _ with same | same <;> cases Library.ok_inj (same.symm.trans ran) <;>
      exact reads rfl
  set_acquiring4 ran := reads (congrArg Prod.fst (set_acquiring4_kept ran).1)
  emit ran := reads (congrArg Prod.fst (emit_held4 ran))
  unsent {_ _ now why} ran := reads (congrArg Prod.fst (unsent_held4 (now := now) (why := why) ran))
  want ran := reads (congrArg Prod.fst (want_held4 ran))
  wrap ran := reads (wrap_held4 ran).1
  prepare ran := reads (congrArg Prod.fst (prepare_held4 StackDriven.ipMem_laws ran))
  path_too_big ran := reads (congrArg Prod.fst (path_too_big_held4 ran))
  take_failed_v6 ran := by cases Library.ok_inj ((IpEffect.ip_take_failed_v6_effect (ipMem R MB) _).symm.trans ran); exact reads rfl
  path_mtu_clock ran := reads (congrArg Prod.fst (path_mtu_clock_held4 ran))
  refused ran := reads (congrArg Prod.fst (refused_held4 ran))
  release ran := reads (congrArg Prod.fst (release_held4 ran))

theorem DeferralKeeps.of_given4 {medium : fictionet_layer_link.Medium} : DeferralKeeps medium P :=
  fun _ _ _ _ _ ran => reads (congrArg Prod.fst (deferred_for_held4 ran))

#print axioms IpKeeper.of_given4

end StackGlue.Poll
