import IpLayer.Lemmas.NativeApply6Owed
import IpLayer.Top.Held4
import IpLayer.Top.PutOff

/-! # `set_any_ip` and `set_acquiring4` leave the IPv4 settings, the Redirect in force and the reassemblies as they were

IP waits for nothing after `set_any_ip`. `set_acquiring4` leaves the messages owed and the errors counted. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem set_any_ip_kept {now : U64} {any_ip : Bool} (ran : Ip.set_any_ip mem ip now any_ip = ok ip') :
    held4 ip'.host = held4 ip.host ∧ ip'.reasm = ip.reasm ∧ NoWait ip' := by
  obtain ⟨_, four, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, six, ran⟩ := Library.bind_ok_inv ran
  rw [IpEffect.ip_unblocked_effect] at ran
  cases Library.ok_inj ran
  rw [IpLayerDropTo.revalidate_owed_only_queue mem _ _ now _ six, IpLayerDropTo.revalidate_owed_only_queue mem _ _ now _ four]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem set_acquiring4_kept {on : Bool} (ran : Ip.set_acquiring4 mem ip on = ok ip') :
    held4 ip'.host = held4 ip.host ∧ ip'.reasm = ip.reasm ∧ ip'.host.icmp = ip.host.icmp ∧ ip'.host.limit4 = ip.host.limit4 ∧
      ip'.host.reports = ip.host.reports := by
  unfold Ip.set_acquiring4 at ran
  cases on <;> (cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

#print axioms set_any_ip_kept

end IpLayerTop
