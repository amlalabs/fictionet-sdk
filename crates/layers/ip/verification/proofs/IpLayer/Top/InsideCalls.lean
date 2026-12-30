import IpLayer.Top.LocalCall
import IpLayer.Top.RoutesClock

/-! # What IP waits for while a packet stays inside the host

Each call of the host for such a packet leaves the routes, the wake asked for and the reassemblies (`LocalCall.kept`). So IP
at rest stays so. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerExpire IpLayerMoves IpLayerTop Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- IP at rest at `now`: its clock is not ahead, each time it waits for is to come, and it reads its routes at `now`. -/
structure RestAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) : Prop where
  early : now.val < U64.max - 1
  clock : ip.host.now ≤ now
  waits : WaitsAfter mem ip now
  routes : RoutesAt mem ip now

namespace RestAt

theorem small (rest : RestAt mem ip now) : now.val < U64.max := rest.early.trans_le (Nat.sub_le _ _)

/-- A call at `now` that leaves the routes, the wake asked for and the reassemblies. -/
theorem host (laws : MemLaws mem) (rest : RestAt mem ip now) (moves : ClockMoves now ip.host next.host)
    (reasm : next.reasm.earliest = ip.reasm.earliest) : RestAt mem next now where
  early := rest.early
  clock := show next.host.now.val ≤ now.val by have := moves.late; have : ip.host.now.val ≤ now.val := rest.clock; omega
  waits := rest.waits.host rest.small moves reasm
  routes := rest.routes.host laws moves

theorem wrap (laws : MemLaws mem) (rest : RestAt mem ip now)
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now send out = ok (next, out')) :
    RestAt mem next now := by
  obtain ⟨_, rfl, wrote⟩ := IpLayerTop.wrap_iff.mp run
  exact rest.host laws (LocalCall.wraps wrote).kept.toClockMoves rfl

theorem unsent (laws : MemLaws mem) (rest : RestAt mem ip now) {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok next) : RestAt mem next
        now := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact rest.host laws (.same rfl rfl rfl) rfl

theorem deferred (laws : MemLaws mem) (rest : RestAt mem ip now)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred mem ip now = ok next) : RestAt mem next
        now := by
  obtain ⟨_, ran, -⟩ := IpEffect.ip_deferred_effect mem ip now
  cases Library.ok_inj (run.symm.trans ran)
  exact rest.host laws (.same rfl rfl rfl) rfl

theorem deferred_for (laws : MemLaws mem) (rest : RestAt mem ip now) {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem ip now retry = ok next) : RestAt mem
        next now := by
  obtain ⟨_, _, put, -, rfl⟩ := IpEffect.ip_deferred_for_effect run
  exact (rest.deferred laws put).host laws (.same rfl rfl rfl) rfl

end RestAt

end IpLayerTop
