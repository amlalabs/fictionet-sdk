import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_deferred
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_deferred_for
import CallTime
import Library

/-! # `Ip::deferred` and `Ip::deferred_for`, the one place proofs read them

`deferred` records the call's clock, the later of the call's time and
IP's, in `deferred_at` and clears any retry tied to a previous deferral.
`deferred_for` then keeps when to offer the first message owed again, and its next hop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ip_deferred_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    ∃ d : U64, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred mem s now =
        ok { s with deferred_at := d, retry := none } ∧
      d.val = max (min now.val (U64.max - 1)) s.host.now.val := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred
  have hn1v := callNow_val now
  rw [call_time_eq, bind_ok]
  set n1 := callNow now
  by_cases hgt : n1 > s.host.now
  · refine ⟨n1, by simp [hgt], ?_⟩; scalar_tac
  · refine ⟨s.host.now, by simp [hgt], ?_⟩; scalar_tac

theorem ip_deferred_for_effect {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s done : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for mem s now
      retry = ok done) :
    ∃ u front, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred mem s now = ok u ∧
      Host.front mem u.host = ok front ∧
      done = { u with retry := front.elim u.retry fun unit => some (unit.requested.next_hop, retry) } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for at run
  obtain ⟨u, put, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, read, run⟩ := Library.bind_ok_inv run
  refine ⟨u, front, put, read, ?_⟩
  cases front <;> exact (Library.ok_inj run).symm

end IpEffect
