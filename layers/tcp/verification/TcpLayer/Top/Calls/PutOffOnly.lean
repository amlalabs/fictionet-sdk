import TcpLayer.Lemmas.Late.PutOffOnly
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Tos
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.ResolutionFailure

/-! # What the calls put off

`deferred` puts off the segment `prepare` offered (`prepare_offers`, `PutOffOnly.deferred`), `unblocked` lets all
go, and at `t` it is read off any row put off then (`PutOffOnly.row`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {t : Nat}
  {Q : fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

/-- A header is asked for with the octet `send_of_with` is given. -/
private theorem requested_tos {network len tos hop} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (ran : send_of_with network len tos hop = ok request) : request.tos = tos := by
  rw [TcpEffect.send_of_with_eq] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  exact Library.ok_inj ran ▸ rfl

/-- **`prepare` offers a segment** from and to the addresses its header names, with the octet it names while no
connection has agreed on ECN. -/
theorem prepare_offers {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h l' h'}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (after : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h') (plain : EcnOff mem s') {now : U64} {header}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some header, s')) :
    ∃ network tos hop, Offers mem now network tos s' ∧ send_of_with network header.len tos hop = ok header.requested := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  have ran := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run
  obtain ⟨_, chosen⟩ := ran.chosen_len
  have fresh := TcpLayerNoHangs.choose_len_keeps
    (P := fun x => x.deferred_mask ≠ 0#u8 →
      x.clock = TcpLayerStepClock.effNow s now ∧ x.deferred_at = TcpLayerStepClock.effNow s now)
    (fun below offer fresh on => by
      have frame := TcpLayerColdWalk.offer_frame mem _ _ _ _ _ offer
      have ⟨clock, at_⟩ := fresh (frame.mask ▸ on)
      have low := frame.clock_ge
      have high := frame.clock_le
      rw [clock] at low high
      exact ⟨UScalar.eq_of_val_eq (by omega), frame.at_eq.trans at_⟩) id
    (fun {s₁} clear => by
      split at clear
      · obtain ⟨clock, -, at_, -⟩ := TcpLayerTopTimersProgress.maybe_clear_deferred_fields mem laws.rows _ _ _ count
          (by rw [TcpLayerStepClock.stepped_eq]; exact counted) clear
        exact fun on => ⟨by rw [clock, TcpLayerStepClock.stepped_clock], (at_ on).1⟩
      · next off =>
        obtain rfl := Library.ok_inj clear
        exact fun on => (off (bne_iff_ne.mpr on)).elim)
    (fun none_ on => (on none_).elim) chosen
  have there {network tos} (asks) : Offers mem now network tos s' :=
    ⟨fun on => have ⟨clock, at_⟩ := fresh on
      ⟨by rw [clock, TcpLayerStepClock.effNow_val]; omega, at_.trans clock.symm⟩, TcpLayerLetGo.marked_flagged after, asks⟩
  cases ran with
  | @reset _ _ owed reply _ choice prepared view first request =>
    refine ⟨reply.ends.network, _, _, there ?_, request⟩
    rw [prepared]
    refine ⟨reply, ⟨?_, owed, view, ?_⟩, rfl, rfl⟩
    · exact (TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s s' now _ count counted choice prepared).1
    · unfold Slice.index_usize at first
      split at first
      · simp at first
      · next found => exact found.trans (congrArg some (Library.ok_inj first))
  | @row _ at_ _ row _ _ _ _ prepared read _ request =>
    obtain ⟨_, -, rows', -⟩ := after.witness
    have slot : SlotSome mem s' at_ row := TcpLayerLetGo.slot_of_read rows' read
    obtain ⟨_, sent, same⟩ := TcpLayerTopTimersRowEmitResidual.prepare_row_tx_tos now _ at_ row rows' run prepared slot
    have octet := (requested_tos request).symm.trans (same.trans ((TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ _ _ _ _ _ sent).1 (plain slot)))
    exact ⟨row.incarnation.ends.network, _, _, there (by rw [prepared]; exact ⟨row, read, rfl, octet.symm⟩), request⟩

/-- The hop of an IPv6 segment is still looked up. TCP offers the same segment. -/
theorem Offers.waiting (laws : TcpStorageLaws mem) {now : U64} {token : U128} {network tos} (offers : Offers mem now network tos s)
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s') : Offers mem now network tos s' := by
  have asks := offers.asks
  cases prepared : s.prepared with
  | Nothing => rw [prepared] at asks; exact asks.elim
  | Reset => exact Library.ok_inj ((TcpEffect.waiting_v6_reset mem prepared token).symm.trans run) ▸ offers
  | Row i =>
    rw [prepared] at asks
    obtain ⟨row, read, named⟩ := asks
    obtain ⟨_, ran, same, -, reads⟩ := TcpEffect.waiting_v6_row mem laws.rows s token prepared read
    obtain rfl := Library.ok_inj (ran.symm.trans run)
    rw [same]
    refine ⟨offers.fresh, fun {j _} read' marked => ?_, ?_⟩
    · rw [reads j] at read'
      split at read'
      · obtain rfl := Option.some.inj (Library.ok_inj read')
        exact offers.known read marked
      · exact offers.known read' marked
    · dsimp only
      rw [prepared]
      exact ⟨_, (reads i).trans (ite_eq_left rfl), named⟩

/-- **The layers below take no segment.** What TCP offered is put off, and `Q` holds of it. -/
theorem PutOffOnly.deferred (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {now : U64} {network tos}
    (offers : Offers mem now network tos s) (holds : Q network tos) (run : (tcpTakes mem).LayerInst.deferred s now = ok s') :
    PutOffOnly mem t Q s' :=
  TcpLayerLetGo.deferred_chosen_put_off laws put offers holds
    ((TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans run)

/-- **The layers below take segments again:** nothing is put off. -/
theorem PutOffOnly.unblocked (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {t' : Nat}
    {Q' : fictionet_proto_tcp.segment.Network → U8 → Prop} (run : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    PutOffOnly mem t' Q' s' :=
  .none_ (put.kept (unblocked_kept laws put.counted run)).counted (TcpEffect.Tcp.layer_unblocked_free run)

/-- **The reading.** `Q` holds of a row that was put off at `t`. -/
theorem PutOffOnly.row {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h} (put : PutOffOnly mem t Q s)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (now_ : s.deferred_at.val = t) {i row}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (marked : Marked row) : Q row.incarnation.ends.network (rowTos row) :=
  put.rows (TcpLayerLetGo.marked_flagged rel read marked) now_ read marked

end TcpTop
