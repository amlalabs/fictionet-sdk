import TcpLayer.Top.Join.ResolutionOffer
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame

/-! # A relation of rows over `prepare`

`prepare` moves the clock to the time of the call, clears deferrals and offers rows (`PrepareSteps.prepare`). So the rows
are held as they were (`RowsKept.of_prepare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (clockAt_val effNow effNow_val stepped_clock stepped_eq)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}
  {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

theorem wait_marker_of_walkRow {row : conn.Conn Bf Rn} {marked : Bool} :
    (TcpLayerTopTimersDeferred.walkRow marked row).incarnation.wait_v6 = row.incarnation.wait_v6 := by
  rcases TcpLayerTopTimersDeferred.walkRow_eq marked row with ⟨_, _, shape⟩
  rw [shape]

include laws in
theorem PrepareSteps.clear_if_needed {t : U64} (steps : PrepareSteps mem t R) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} (held : RowsRel mem (fun _ => R) origin before)
    (run : (if before.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem before now
      else ok before) = ok after) : RowsRel mem (fun _ => R) origin after ∧ after.clock = before.clock := by
  split at run
  · next put_off =>
    rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
    split at run
    · have free : (tcpTakes mem).LayerInst.unblocked before = ok after :=
        ((TcpEffect.Tcp.layer_unblocked_eq ..).trans (ite_eq_left put_off)).trans run
      exact ⟨steps.then_ held (.of_unblocked laws (steps.refl 0#usize) steps.walked free),
        by rw [TcpEffect.Tcp.layer_unblocked_frame free]⟩
    · cases Library.ok_inj run
      exact ⟨held, rfl⟩
  · cases Library.ok_inj run
    exact ⟨held, rfl⟩

include laws in
/-- The rows go from step to step, all at the time of the call, and the host stays at that time. -/
theorem PrepareSteps.prepare {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    (steps : PrepareSteps mem (effNow before now) R)
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (held : RowsRel mem (fun _ => R) origin before)
    (run : (tcpTakes mem).LayerInst.prepare before now = ok (header, after)) :
    RowsRel mem (fun _ => R) origin after ∧ effNow after now = effNow before now := by
  obtain ⟨_, choose⟩ := ((TcpEffect.Tcp.prepare_effect mem before now _ _).mp run).chosen_len
  refine (TcpLayerNoHangs.choose_len_keeps
    (P := fun s => RowsRel mem (fun _ => R) origin s ∧ effNow s now = effNow before now)
    (fun {s _ _ asked _} above below offer ⟨held, time⟩ => ?_) (fun _ ⟨held, time⟩ => ⟨steps.rows held rfl, time⟩)
    (fun clear => ?_) (fun _ => ⟨held, rfl⟩) choose).1
  · have frame := TcpLayerColdWalk.offer_frame mem _ _ _ _ _ offer
    have low := frame.clock_ge
    have high := frame.clock_le
    have at_ := congrArg UScalar.val time
    rw [clockAt_val] at above
    rw [effNow_val] at at_
    have same : effNow before now = offerTime s asked := UScalar.eq_of_val_eq (by rw [offerTime_val]; omega)
    exact ⟨(same ▸ steps).offer (laws := laws) held offer, UScalar.eq_of_val_eq (by rw [effNow_val]; omega)⟩
  · obtain ⟨held, clock⟩ := steps.clear_if_needed (laws := laws) (steps.rows held (by rw [stepped_eq])) clear
    rw [stepped_clock] at clock
    exact ⟨held, UScalar.eq_of_val_eq (by rw [effNow_val, clock, effNow_val]; omega)⟩

include laws in
theorem RowsKept.of_prepare {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (held : RowsKept mem origin before)
    (run : (tcpTakes mem).LayerInst.prepare before now = ok (header, after)) : RowsKept mem origin after :=
  (PrepareSteps.holders.prepare (laws := laws) held run).1

#print axioms RowsKept.of_prepare

end TcpLayerTopJoin
