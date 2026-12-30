import IpLayer.Top.ReasmKept
import StackProofs.Top.Glue.PollEgressIpOwesFirst
import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper

/-! # While the stack sends, IP opens no reassembly of IPv4 -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

theorem GathersSix.same {a b : StackIp im} (six : GathersSix a) (same : b.reasm = a.reasm) : GathersSix b :=
  six.fewer (by rw [same]) fun _ here => same ▸ here

theorem sixKeeper : IpSendKeeper (im := im) GathersSix where
  lower_progress {s _} ran six := by
    rcases IpEffect.ip_lower_progress_effect (ipMem im) s with same | same <;>
      (cases Library.ok_inj (same.symm.trans ran); exact six)
  emit ran six := six.same (emit_reasm ran)
  unsent {_ _ now why} ran six := six.same (unsent_reasm (now := now) (why := why) ran)
  prepare ran six := have ⟨count, four⟩ := prepare_slots4 StackDriven.ipMem_laws ran; six.fewer count four
  path_mtu_clock _ six := six
  want ran six := six.same (want_reasm ran)
  wrap ran six := six.same (wrap_reasm ran)
  inside _ six := six

#print axioms sixKeeper

end StackGlue.Poll
