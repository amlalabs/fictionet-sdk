import IpLayer.Effect.Ip.Wrap
import IpLayer.Lemmas.FitsPath6
import IpLayer.Top.SendKeepsRouting

/-! # What `Host::wrap` leaves of the host, and its clock -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines Machines.Calls
open IpLayerFrontFitting (paths6)

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- **Writing the header of a transport's packet** keeps the routing, what the host has to send and what a path takes. The clock
becomes the time of the call, if that is later. -/
theorem host_wrap_keeps {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : Host.wrap mem host now send out = ok (after, out')) :
    KeepsRouting host after ∧ after.icmp = host.icmp ∧ after.reports = host.reports ∧ paths6 after = paths6 host ∧
      after.now.val = max host.now.val (callNow now).val := by
  obtain ⟨_, _, _, _, _, _, later, -, rfl⟩ := IpEffect.host_wrap_writes run
  exact ⟨⟨by constructor <;> rfl, rfl, rfl⟩, rfl, rfl, rfl, later⟩

/-- A wrap at a later time is the wrap of a host whose clock is already there. -/
theorem host_wrap_at_clock (behind : host.now.val ≤ (callNow now).val) (send : fictionet_interface_datagrams.IpSend U32 Unit)
    (out : Slice U8) :
    Host.wrap mem { host with now := callNow now } now send out = Host.wrap mem host now send out := by
  have there {clock : U64} (le : clock.val ≤ (callNow now).val) :
      (if callNow now > clock then (ok (callNow now) : Result U64) else ok clock) = ok (callNow now) := by
    split
    · rfl
    · rename_i no
      exact congrArg ok (UScalar.eq_of_val_eq (Nat.le_antisymm le (Nat.le_of_not_lt no)))
  unfold Host.wrap
  simp only [Machines.call_time_eq, bind_ok, there behind, there le_rfl]

end IpLayerTop
