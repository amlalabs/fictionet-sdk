import TcpLayer.Top.Calls.PutOffOnlyKept
import TcpLayer.Top.Wake.Rests

/-! # What TCP has put off since a time

A TCP at rest put off at the time of its rest all that it has put off, and `run_timers` lets go what was put off before. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerNoHangs

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config key cookieKey}
  {deviceMtu log h} {since t t' : Nat} {now : U64}
  {Q Q' : Bool → fictionet_proto_tcp.segment.Network → U8 → Prop} {s held s' : Tcp M Bf Rn Rw Ow}

/-- What TCP has put off, it put off at `since` or later. TCP's table can be counted. -/
structure PutOffSince (mem : memory.Memory M Bf Rn Rw Ow) (since : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop where
  counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  since : s.deferred_mask ≠ 0#u8 → since ≤ s.deferred_at.val

private theorem TcpRel.counted (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
  obtain ⟨_, _, base⟩ := rel
  obtain ⟨_, _, rows, _, _⟩ := base.1.toRel.witness
  exact rows.count_ok.imp fun _ => And.left

namespace PutOffSince

theorem of_rests (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (rests : RestsAt mem s t)
    (upTo : since ≤ t) : PutOffSince mem since s where
  counted := rel.counted
  since on := by have ⟨clock, at_⟩ := rests.putOff on; rwa [at_, clock]

/-- The end of a round at a full device. -/
theorem timers_ran (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (waits : Tcp.held_text_waits mem s now = ok held) (run : Tcp.run_timers mem held now = ok s') :
    PutOffSince mem (Machines.callTime now) s' := by
  have counted := rel.counted.imp fun _ => (held_text_waits_kept laws waits (.refl _)).table.count.trans
  refine ⟨counted.imp fun _ => (run_timers_kept laws counted run (.refl _)).table.count.trans, fun on => ?_⟩
  obtain ⟨_, _, _, _, clock, clear, -, walk⟩ := TcpEffect.run_timers_ran mem run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((TcpLayerStepClock.step_clock_eq mem held now).symm.trans clock)
  have late := TcpLayerStepClock.effNow_val held now
  rw [walk (fun x => x.deferred_mask ≠ 0#u8 → x.deferred_at = TcpLayerStepClock.effNow held now) ?_ ?_ on]
  · omega
  · split at clear
    · obtain ⟨_, counted⟩ := counted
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

private theorem kept (put : PutOffSince mem since s) (kept : HostKept mem s s') : PutOffSince mem since s' where
  counted := put.counted.imp fun _ => kept.table.count.trans
  since on := by have ⟨was, same⟩ := kept.time on; exact same ▸ put.since was

theorem pull (laws : TcpStorageLaws mem) (put : PutOffSince mem since s) {report}
    (run : (tcpTakes mem).pull s now = ok (report, s')) : PutOffSince mem since s' :=
  put.kept (pull_kept laws put.counted.choose_spec (.refl _) run)

theorem settle (laws : TcpStorageLaws mem) (put : PutOffSince mem since s) {at_ : Usize} {settled : Bool}
    (run : Tcp.settle mem s at_ = ok (settled, s')) : PutOffSince mem since s' :=
  put.kept (TcpLayerSettle.settle_kept laws run (.refl _))

end PutOffSince

/-- Nothing was put off at a time before. -/
theorem PutOffOnly.before (put : PutOffOnly mem t Q s) (since_ : PutOffSince mem since s) (early : t' < since) :
    PutOffOnly mem t' Q' s := put.other fun on => (early.trans_le (since_.since on)).ne'

#print axioms PutOffSince.of_rests
#print axioms PutOffSince.timers_ran
#print axioms PutOffSince.pull
#print axioms PutOffSince.settle
#print axioms PutOffOnly.before

end TcpTop
