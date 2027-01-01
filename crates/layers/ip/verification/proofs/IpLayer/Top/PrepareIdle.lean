import IpLayer.Effect.Host.Front
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Prepare

/-! # `prepare` with nothing to do -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem clock_moves (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    ∃ clock : U64, clock.val ≤ max (callNow now).val host.now.val ∧
      Host.path_mtu_clock mem host now = ok { host with now := clock } ∧
      ∀ want, Host.path_mtu_clock mem { host with want_wake := want } (callNow now) =
        ok { host with now := clock, want_wake := want } := by
  simp only [IpLayerPmtu.path_mtu_clock_eq, IpLayerHost.host_tick_spec, callNow_callNow, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, by split <;> omega, rfl, fun _ => rfl⟩
  · exact ⟨_, le_max_right _ _, rfl, fun _ => rfl⟩

/-- **`prepare`**, of a host with nothing to send and no static route, before a reassembly ends: it offers nothing. It moves the
clock as `path_mtu_clock` does, and forgets the wake of a refused send once its time has come. -/
theorem prepare_idle {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (none_ : IpEffect.OwesNone ip.host)
    (routes4 : ip.host.routes4_len = 0#usize) (routes6 : ip.host.routes6_len = 0#usize)
    (gathers : ip.reasm.earliest = core.num.U64.MAX ∨ max (callNow now).val ip.host.now.val < ip.reasm.earliest.val) :
    ∃ clock want, Host.path_mtu_clock mem ip.host now = ok { ip.host with now := clock } ∧
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now =
        ok (none, { ip with host := { ip.host with now := clock, want_wake := want } }) ∧
      (ip.host.want_wake = core.num.U64.MAX ∨ max (callNow now).val ip.host.now.val < ip.host.want_wake.val →
        want = ip.host.want_wake) ∧
      (0 < ip.host.want_wake.val → ip.host.want_wake.val ≤ now.val → want = core.num.U64.MAX) := by
  obtain ⟨want, woken⟩ := IpLayerExpire.prepare_want_wake_spec ip.host.want_wake (callNow now) ip.host.now
  obtain ⟨clock, early, moved, moves⟩ := clock_moves (mem := mem) ip.host now
  refine ⟨clock, want, moved, ?_, woken.ahead, fun some_ over => ?_⟩
  · have still : IpEffect.OwesNone { ip.host with now := clock, want_wake := want } := none_
    have routes : ((ip.host.routes4_len ||| ip.host.routes6_len) != 0#usize) = false := by rw [routes4, routes6]; decide
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare
    simp only [call_time_eq, bind_ok, woken.run, lift, routes, Bool.false_eq_true, ↓reduceIte, moves, none_.2,
      bne_self_eq_false, reasm.Reassembly.wake]
    split
    · rename_i some_
      have later := gathers.resolve_left (bne_iff_ne.mp some_)
      have early : ¬ ip.reasm.earliest ≤ callNow now ∧ ¬ ip.reasm.earliest ≤ clock := by scalar_tac
      split <;> simp only [bind_ok, early, ↓reduceIte, IpEffect.host_front_empty mem still]
    · simp only [bind_ok, IpEffect.host_front_empty mem still]
  · by_cases never : ip.host.want_wake = core.num.U64.MAX
    · exact (woken.ahead (.inl never)).trans never
    · refine woken.passed (by scalar_tac) never ?_
      have small : ip.host.want_wake.val ≠ U64.max := fun same =>
        never (UScalar.eq_of_val_eq (same.trans IpLayerReassemble.u64_max_val.symm))
      have := callNow_val now
      scalar_tac

end IpLayerTop
