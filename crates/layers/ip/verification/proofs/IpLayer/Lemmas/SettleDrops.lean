import IpLayer.Lemmas.FrontFittingLoop
import FictionetLayerIp.Groups.Host_settle_owed
import FictionetLayerIp.Groups.icmp_Icmp_drop_unfitting_loop

/-! # Settling what is owed drops only IPv6 packets at the head of the queue

`settle_owed_drops_six` holds on every host, with no invariant but that of its queue. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `Icmp::drop_unfitting` is its loop. -/
theorem FrontFitted.front {paths : Slice Pmtu6} {link : U32} {now expiry : U64}
    {ring next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed gone left : List StackBoundary.Frame}
    (fitted : FrontFitted mem paths link now expiry false ring owed next gone left) :
    icmp.Icmp.drop_unfitting mem ring paths link (now, expiry) = ok (!gone.isEmpty, next) := by
  unfold icmp.Icmp.drop_unfitting
  simp only [Std.uncurry_apply_pair]
  rw [fitted.run, bind_ok]
  rfl

theorem settle_owed_drops_six (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (small : host.payload_max.2.val ≤ 65535) {owed : List StackBoundary.Frame} (owes : Owes mem host.icmp owed)
    (ran : Host.settle_owed mem host now = ok after) :
    ∃ gone left, owed = gone ++ left ∧ (∀ f ∈ gone, byteAt f.bytes 0 / 16 = 6) ∧
      Owes mem after.icmp left ∧ after.icmp.count = host.icmp.count := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨paths, _, ran⟩ := Library.bind_ok_inv ran
  simp only [lift, bind_ok] at ran
  obtain ⟨next, gone, left, fitted⟩ := drop_unfitting_loop_drops (paths := paths)
    (now := core.cmp.impls.OrdU64.max now host.now) (expiry := host.config.path_mtu_expiry_ms.2) laws small false owes
  have front := fitted.front
  rcases sizes : host.payload_max with ⟨_, _⟩
  rcases times : host.config.path_mtu_expiry_ms with ⟨_, _⟩
  rw [sizes, times] at front ran
  simp only [Std.uncurry_apply_pair, front, bind_ok] at ran
  refine ⟨gone, left, fitted.parts, fun f there => (fitted.long f there).2.1, ?_⟩
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    obtain ⟨_, _, ticked⟩ := host_tick_val mem _ now
    cases (Library.ok_pair_inj (ticked.run.symm.trans tick)).2
    rw [ticked.host_eq]
    exact ⟨fitted.owes, fitted.count⟩
  · cases Library.ok_inj ran
    exact ⟨fitted.owes, fitted.count⟩

end IpLayerFrontFitting
