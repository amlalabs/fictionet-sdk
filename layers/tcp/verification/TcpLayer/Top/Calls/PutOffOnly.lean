import TcpLayer.Lemmas.Late.PutOffOnly
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerUnblocked

/-! # What the calls put off

`deferred` puts off the segment `prepare` offered (`prepare_offers`, `PutOffOnly.deferred`), `unblocked` lets all
go, and at the host's own time it is read off any row that is put off (`PutOffOnly.row`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {t : Nat}
  {Q : fictionet_proto_tcp.segment.Network → Prop} {s s' : Tcp M Bf Rn Rw Ow}

/-- **The layers below take no segment.** What TCP offered is put off, and `Q` holds of it. -/
theorem PutOffOnly.deferred {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h} (put : PutOffOnly mem t Q s)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {network} (offers : Offers mem t network s)
    (holds : Q network) {now : U64} (time : max s.clock.val (callTime now) = t)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : PutOffOnly mem t Q s' :=
  TcpLayerLetGo.deferred_chosen_put_off laws put offers holds (TcpLayerLetGo.marked_flagged rel) time
    ((TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans run)

/-- **`prepare` offers a segment** from and to the addresses its header names, and has nothing put off from before. -/
theorem prepare_offers (laws : TcpStorageLaws mem)
    {count : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    {now : U64} {header}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some header, s')) :
    ∃ network tos hop, Offers mem (max s.clock.val (callTime now)) network s' ∧
      send_of_with network header.len tos hop = ok header.requested := by
  have time : (TcpLayerStepClock.effNow s now).val = max s.clock.val (callTime now) := by
    rw [TcpLayerStepClock.effNow_val, Nat.max_comm]
  have ran := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run
  obtain ⟨_, chosen⟩ := ran.chosen_len
  have ⟨clock, fresh⟩ := TcpLayerNoHangs.choose_len_keeps
    (P := fun x => x.clock.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      (x.deferred_mask ≠ 0#u8 → x.deferred_at = TcpLayerStepClock.effNow s now))
    (fun {t _ _ n _} below offer ⟨clock, fresh⟩ => by
      have frame := TcpLayerColdWalk.offer_frame mem _ _ _ _ _ offer
      have := frame.clock_le
      exact ⟨by omega, by rw [frame.mask, frame.at_eq]; exact fresh⟩) id
    (fun {s₁} clear => by
      split at clear
      · obtain ⟨clock, -, at_, -⟩ := TcpLayerTopTimersProgress.maybe_clear_deferred_fields mem laws.rows _ _ _ count
          (by rw [TcpLayerStepClock.stepped_eq]; exact counted) clear
        exact ⟨by rw [clock, TcpLayerStepClock.stepped_clock], fun on => (at_ on).1⟩
      · next off =>
        obtain rfl := Library.ok_inj clear
        exact ⟨by rw [TcpLayerStepClock.stepped_clock], fun on => (off (bne_iff_ne.mpr on)).elim⟩)
    (fun none_ => ⟨by omega, fun on => (on none_).elim⟩) chosen
  have there {network} (asks) : Offers mem (max s.clock.val (callTime now)) network s' :=
    ⟨by omega, fun on => by rw [fresh on, time], asks⟩
  cases ran with
  | @reset _ _ owed reply _ choice prepared view first request =>
    refine ⟨reply.ends.network, _, _, there ?_, request⟩
    rw [prepared]
    refine ⟨reply, ⟨?_, owed, view, ?_⟩, rfl⟩
    · exact (TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s s' now _ count counted choice prepared).1
    · unfold Slice.index_usize at first
      split at first
      · simp at first
      · next found => exact found.trans (congrArg some (Library.ok_inj first))
  | @row _ _ _ row _ _ _ _ prepared read _ request =>
    exact ⟨row.incarnation.ends.network, _, _, there (by rw [prepared]; exact ⟨row, read, rfl⟩), request⟩

/-- **The layers below take segments again:** nothing is put off. -/
theorem PutOffOnly.unblocked (run : (tcpTakes mem).LayerInst.unblocked s = ok s') : PutOffOnly mem t Q s' :=
  .none_ (TcpEffect.Tcp.layer_unblocked_free run)

/-- **The reading.** `Q` holds of a row that is put off at the host's own time. -/
theorem PutOffOnly.row {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h} (put : PutOffOnly mem s.clock.val Q s)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (now_ : s.clock = s.deferred_at) {i row}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (marked : Marked row) : Q row.incarnation.ends.network :=
  put.rows (TcpLayerLetGo.marked_flagged rel read marked) (by rw [now_]) read marked

end TcpTop
