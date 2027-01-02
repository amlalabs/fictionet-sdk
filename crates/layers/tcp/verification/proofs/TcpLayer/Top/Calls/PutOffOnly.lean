import DatagramsInterface.Effect.LeadingNone
import TcpLayer.Lemmas.Late.PutOffOnly
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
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
go, and it is read off any row put off at the clock (`PutOffOnly.row`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {t : Nat}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

/-- What `send_of_with` asks for. -/
private theorem asks_for {network len tos hop} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (ran : send_of_with network len tos hop = ok request) (lives : hop ≠ some 0#u8) : AsksFor none network tos request := by
  have named := ends_of_send ran
  rw [TcpEffect.send_of_with_eq] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  refine ⟨fun four => ?_, fun six => ?_, rfl, DatagramsEffect.none_len, rfl, lives, nofun⟩
  · have ⟨source, destination⟩ := Library.ok_pair_inj ((TcpEffect.addresses_of_v4 _ _).symm.trans (four ▸ named))
    exact ⟨source.symm, destination.symm⟩
  · have ⟨source, destination⟩ := Library.ok_pair_inj ((TcpEffect.addresses_of_v6 _ _).symm.trans (six ▸ named))
    exact ⟨source.symm, destination.symm⟩

/-- What is put off after a choice was put off at the time of the choice, and the clock shows that time. -/
theorem choose_len_fresh {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {now : U64} {o} (run : Tcp.choose_len mem s now = ok (o, s')) (on : s'.deferred_mask ≠ 0#u8) :
    s'.clock = TcpLayerStepClock.effNow s now ∧ s'.deferred_at = TcpLayerStepClock.effNow s now := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  refine (TcpLayerNoHangs.choose_len_keeps
    (P := fun x => x.deferred_mask ≠ 0#u8 →
      x.clock = TcpLayerStepClock.effNow s now ∧ x.deferred_at = TcpLayerStepClock.effNow s now)
    (fun _ below offer fresh on => by
      have frame := TcpLayerColdWalk.offer_frame mem _ _ _ _ _ offer
      have ⟨clock, at_⟩ := fresh (frame.mask ▸ on)
      have low := frame.clock_ge
      have high := frame.clock_le
      rw [clock] at low high
      exact ⟨UScalar.eq_of_val_eq (by omega), frame.at_eq.trans at_⟩) (fun _ => id)
    (fun {s₁} clear => by
      split at clear
      · obtain ⟨clock, -, at_, -⟩ := TcpLayerTopTimersProgress.maybe_clear_deferred_fields mem laws.rows _ _ _ count
          (by rw [TcpLayerStepClock.stepped_eq]; exact counted) clear
        exact fun on => ⟨by rw [clock, TcpLayerStepClock.stepped_clock], (at_ on).1⟩
      · next off =>
        obtain rfl := Library.ok_inj clear
        exact fun on => (off (bne_iff_ne.mpr on)).elim)
    (fun none_ on => (on none_).elim) run).1 on

/-- **`prepare` offers a segment** from and to the addresses its header names, with the octet it names. -/
theorem prepare_offers {laws : TcpStorageLaws mem} {config config' : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h l' h'}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (after : TcpTopRel mem laws config' key cookieKey deviceMtu s' l' h') (plain : PlainHost mem s') {now : U64} {header}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some header, s')) :
    ∃ who network tos, Offers mem now who network tos s' ∧ AsksFor who network tos header.requested := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  have ran := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run
  obtain ⟨_, chosen⟩ := ran.chosen_len
  have fresh := choose_len_fresh rel chosen
  have there {who network tos} (asks) : Offers mem now who network tos s' :=
    ⟨fun on => have ⟨clock, at_⟩ := fresh on
      ⟨by rw [clock, TcpLayerStepClock.effNow_val]; omega, at_.trans clock.symm⟩, TcpLayerLetGo.marked_flagged after, asks⟩
  cases ran with
  | @reset _ _ reply _ choice prepared read request =>
    have ring := after.clock_inv.owed_ring
    obtain ⟨-, -, _, chosen, rfl⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws counted
      rel.clock_inv.owed_ring (fun waits => (rel.host_queue.deferred_owed_imp waits).1) choice prepared
    obtain rfl := Library.ok_inj (read.symm.trans (TcpEffect.Tcp.owed_at_chosen ring chosen))
    have chosen : ChosenOwed mem s' (TcpEffect.unmarked reply) := ⟨_, ring, _, chosen, rfl⟩
    exact ⟨some (TcpEffect.unmarked reply), reply.ends.network, _, there (by rw [prepared]; exact ⟨_, chosen, rfl, rfl, rfl⟩),
      { asks_for request (plain.owed _ chosen.owes).2 with reset := fun _ is => Option.some.inj is ▸ request }⟩
  | @row _ at_ _ row _ _ _ _ prepared read fields request =>
    obtain ⟨_, -, rows', -⟩ := after.witness
    have slot : SlotSome mem s' at_ row := TcpLayerLetGo.slot_of_read rows' read
    have ⟨_, _, off, lives, _, _⟩ := plain.rows _ _ read
    obtain ⟨_, sent, same⟩ := TcpLayerTopTimersRowEmitResidual.prepare_row_tx_tos now _ at_ row rows' run prepared slot
    have asks := asks_for request (by
      split at fields
      · obtain ⟨_, -, fields⟩ := Library.bind_ok_inv fields
        exact (Library.ok_pair_inj fields).2 ▸ lives
      · exact (Library.ok_pair_inj fields).2 ▸ nofun)
    have connects : HasFourTuple row.incarnation.state := by
      obtain ⟨-, -, chosen⟩ := TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now rel run
      obtain reset | ⟨_, _, same, present, ready⟩ := chosen _ rfl
      · cases prepared.symm.trans reset
      · cases prepared.symm.trans same
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans present.choose_spec.2.2))
        exact ready.live
    have octet := asks.tos.symm.trans (same.trans ((TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ _ _ _ _ _ sent).1 off))
    exact ⟨none, row.incarnation.ends.network, _, there (by rw [prepared]; exact ⟨row, read, connects, rfl, rfl, octet.symm⟩), asks⟩

/-- The hop of an IPv6 segment is still looked up. TCP offers the same segment. -/
theorem Offers.waiting (laws : TcpStorageLaws mem) {now : U64} {hop : U128} {who network tos} (offers : Offers mem now who network tos s)
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s hop = ok s') : Offers mem now who network tos s' := by
  have asks := offers.asks
  cases prepared : s.prepared with
  | Nothing => rw [prepared] at asks; exact asks.elim
  | Reset => exact Library.ok_inj ((TcpEffect.waiting_v6_reset mem prepared hop).symm.trans run) ▸ offers
  | Row i =>
    rw [prepared] at asks
    obtain ⟨row, read, named⟩ := asks
    obtain ⟨_, ran, same, -, reads⟩ := TcpEffect.waiting_v6_row mem laws.rows s hop prepared read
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

/-- **The layers below take no segment.** What TCP offered is put off, at `now` or later. `Q` holds of it, if that can be
at `t`. -/
theorem PutOffOnly.deferred (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {now : U64} {who network tos}
    (offers : Offers mem now who network tos s) (holds : callTime now ≤ t → Q who network tos)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') :
    PutOffOnly mem t Q s' :=
  TcpLayerLetGo.deferred_chosen_put_off laws put offers holds
    ((TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans run)

/-- **The layers below take segments again:** nothing is put off. -/
theorem PutOffOnly.unblocked (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {t' : Nat}
    {Q' : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} (run : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    PutOffOnly mem t' Q' s' :=
  have kept := put.kept (unblocked_kept laws put.counted run)
  .none_ kept.counted kept.plain (TcpEffect.Tcp.layer_unblocked_free run)

/-- **The reading.** A row that is put off at the host's clock does not listen, and `Q` holds of it. -/
theorem PutOffOnly.row {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h} (put : PutOffOnly mem s.clock.val Q s)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (now_ : s.clock = s.deferred_at) {i row}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (marked : Marked row) : row.incarnation.state ≠ .Listen ∧ Q none row.incarnation.ends.network (rowTos row) :=
  put.rows ⟨TcpLayerLetGo.marked_flagged rel read marked, congrArg _ now_.symm, le_rfl⟩ read marked

end TcpTop
