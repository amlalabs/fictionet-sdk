import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Prepare
import IpLayer.Top.LaterClock

/-! # What `prepare` may do to a host

`prepare` first works out the wake it still waits for and, on a host with a route, sets the clock. From there on it
does no more than any call may do (`HostMoves`). `prepare_wake_of_armed`: a wake that a sender armed after the clock
is still there when `prepare` has nothing to send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

private theorem path_mtu_clock_moves {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (ran : Host.path_mtu_clock mem host now = ok after) : HostMoves now host after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact (host_tick_moves tick).1
  · cases Library.ok_inj ran
    exact .refl _

theorem prepare_moves (laws : MemLaws mem)
    {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (owed, next)) :
    ∃ want start, IpLayerExpire.PrepareWantWakePost ip.host.want_wake (Machines.callNow now) ip.host.now want ∧
      (if (ip.host.routes4_len ||| ip.host.routes6_len) != 0#usize then
          Host.set_now mem { ip.host with want_wake := want } (Machines.callNow now)
        else ok { ip.host with want_wake := want }) = ok start ∧
      HostMoves (Machines.callNow now) start next.host ∧ ∃ front, Host.front mem next.host = ok front := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare at run
  rw [Machines.call_time_eq, Std.bind_ok] at run
  obtain ⟨want, woken, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, post⟩ := IpLayerExpire.prepare_want_wake_spec ip.host.want_wake (Machines.callNow now) ip.host.now
  cases Library.ok_inj (post.run.symm.trans woken)
  obtain ⟨_, either, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj either
  obtain ⟨start, set, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨settled, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨ended, expire, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, read, run⟩ := Library.bind_ok_inv run
  refine ⟨want, start, post, set, ?_⟩
  have settles : HostMoves (Machines.callNow now) start settled := by
    refine (path_mtu_clock_moves clock).trans ?_
    split at settle
    · exact host_settle_owed_moves settle
    · cases Library.ok_inj settle; exact .refl _
  have ends : HostMoves (Machines.callNow now) start ended.host := by
    refine settles.trans ?_
    split at expire
    · obtain ⟨_, later, expire⟩ := Library.bind_ok_inv expire
      obtain ⟨_, _, expire⟩ := Library.bind_ok_inv expire
      split at expire
      · exact (ip_expire_moves laws expire).host.at_time (by rw [IpLayerHost.later_clock_val later])
      · cases Library.ok_inj expire; exact .refl _
    · cases Library.ok_inj expire; exact .refl _
  suffices next.host = ended.host by rw [this]; exact ⟨ends, front, read⟩
  refine (?_ : ∀ r, _ = ok r → r.2.host = ended.host) _ run
  answer_steps
  all_goals first
    | exact rfl
    | (rename_i cleared
       rw [IpEffect.ip_unblocked_effect] at cleared
       cases Library.ok_inj cleared
       rfl)

/-- The reports still due stay. -/
theorem _root_.IpLayerTop.prepare_reports (laws : MemLaws mem)
    {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (owed, next)) :
    next.host.reports = ip.host.reports := by
  obtain ⟨want, start, -, set, moves, -⟩ := prepare_moves laws run
  refine (congrArg (·.2.2.2.2.2.2.1.2.2) moves.settings).trans ?_
  split at set
  · exact congrArg (·.2.2.2.2.2.2.1.2.2) (host_set_now_moves set).settings
  · cases Library.ok_inj set; rfl

theorem prepare_wake_of_armed (laws : MemLaws mem) (routes : IpEffect.RoutesReadable mem next.host)
    (armed : IpEffect.RetryArmed ip.host (max (Machines.callNow now).val ip.host.now.val))
    {owed : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (owed, next)) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake mem next = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨want, start, post, set, moves, readable⟩ := prepare_moves laws run
  have kept : next.host.want_wake = want := by
    refine (congrArg (·.2.2.2.2.2.2.2.2.2.1) moves.settings).trans ?_
    split at set
    · exact congrArg (·.2.2.2.2.2.2.2.2.2.1) (host_set_now_moves set).settings
    · cases Library.ok_inj set; rfl
  refine IpEffect.ip_wake_finite_when_armed mem next routes readable (eff := 0) (.inr ⟨?_, ?_⟩) <;> rw [kept]
  · exact post.ne_max armed
  · exact Nat.pos_of_ne_zero fun zero => post.ne_zero (UScalar.eq_of_val_eq zero)

end IpLayerMoves
