import TcpLayer.Top.Calls.PutOffOnlyKept
import TcpLayer.Top.Wake.Rests

/-! # Nothing is put off since before

A TCP at rest at `u` put off at `u` all that it has put off, and `run_timers` lets go what was put off before. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {t : Nat}
  {Q Q' : fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

theorem PutOffOnly.of_rests (put : PutOffOnly mem t Q s) {u : Nat} (rests : RestsAt mem s u) (past : t < u) :
    PutOffOnly mem t Q' s :=
  put.other fun on => by have ⟨clock, at_⟩ := rests.putOff on; rw [at_, clock]; exact past.ne'

theorem PutOffOnly.timers_ran (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {now : U64}
    (run : Tcp.run_timers mem s now = ok s') (past : t < Machines.callTime now) : PutOffOnly mem t Q' s' := by
  refine (put.run_timers laws run).other fun on => ?_
  obtain ⟨_, clocked, _, _, clock, clear, -, walk⟩ := TcpEffect.run_timers_ran mem run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((TcpLayerStepClock.step_clock_eq mem s now).symm.trans clock)
  have late := TcpLayerStepClock.effNow_val s now
  rw [walk (fun x => x.deferred_mask ≠ 0#u8 → x.deferred_at = TcpLayerStepClock.effNow s now) ?_ ?_ on]
  · omega
  · split at clear
    · obtain ⟨_, counted⟩ := put.counted
      have cleared := TcpLayerTopTimersProgress.maybe_clear_deferred_fields mem laws.rows _ _ _ _
        (by rw [TcpLayerStepClock.stepped_eq]; exact counted) clear
      exact fun on => (cleared.2.2.1 on).1
    · next off =>
      cases Library.ok_inj clear
      exact fun on => (off (bne_iff_ne.mpr on)).elim
  · intro _ _ _ _ ran held
    unfold TcpEffect.timersAt at ran
    obtain ⟨⟨slot, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    cases slot with
    | none => cases Library.ok_inj ran; exact held
    | some =>
      obtain ⟨⟨⟨_, _⟩, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran; exact held

#print axioms PutOffOnly.of_rests
#print axioms PutOffOnly.timers_ran

end TcpTop
