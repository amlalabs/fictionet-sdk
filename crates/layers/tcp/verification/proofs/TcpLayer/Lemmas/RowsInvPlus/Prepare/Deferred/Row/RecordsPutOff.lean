import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Recovery.PutOff
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.DeferRow

/-! # The records of a row whose segment, or probe, is put off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRowRecovery (PutOffReads putOffEntry)
open TcpLayerTopTimersChosen (deferRow)
open TcpEffect (ArmsDeferred armDeferredRow)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {Secret Bf Rn : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {deviceMtu : U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)} {lwB : PoolProofs.Lawful bR bM}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {plan : output.Plan}
  {inc : Inc Msg} {now : U64} {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}

theorem putOffReads (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (issUna : row.send.iss.val ≤ row.send.una.val) (why : ArmsDeferred row plan)
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      staleOffer handedOff cookie) : PutOffReads row inc := by
  have idle : row.send.una = row.send.max := why.empty.symm
  have synAcked := TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss matched four issUna idle trace
  refine ⟨four, ?_, ?_, synAcked⟩
  · have := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna (congrArg UScalar.val idle).le
      (by rw [idle]; simp)
    rwa [ite_eq_right (congrArg UScalar.val idle).not_lt] at this
  · by_cases start : row.send.una = row.send.iss
    · rw [zeroWindowRegime, synAcked.mpr start, TcpLayerRetransmitTimeout.zeroWindow,
        show row.incarnation.send.una = row.incarnation.send.iss from start]
      simp
    · have closed := TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero matched four why.live.2.2
        issUna (congrArg UScalar.val idle).le start
      rw [Bool.eq_iff_iff, closed, TcpLayerRetransmitTimeout.zeroWindow]
      simp [show ¬ row.incarnation.send.una = row.incarnation.send.iss from start]

private theorem log_put_off : entries (Inc.appendOwn inc [.entry (putOffEntry row now)]).log =
    entries inc.log ++ [putOffEntry row now] := by
  rw [appendOwn_entries]
  rfl

private theorem proto_put_off : (Inc.appendOwn inc [.entry (putOffEntry row now)]).proto = inc.proto := by
  change proj (entries (Inc.appendOwn inc _).log) = _
  rw [log_put_off]
  exact proj_snoc_lowerDeferred _ _ _ _

private theorem rto_put_off : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [putOffEntry row now]) =
    rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
  TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
    (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)

private theorem rowReads_put_off (old : TcpLayerTopRowReads.RowReads deviceMtu row inc) (why : ArmsDeferred row plan)
    (start : row.state = .SynSent → row.send.una = row.send.iss)
    (seated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max ≠ row.send.iss) :
    TcpLayerTopRowReads.RowReads deviceMtu (armDeferredRow row now)
      (Inc.appendOwn inc [.entry (putOffEntry row now)]) := by
  have idle : row.send.una = row.send.max := why.empty.symm
  refine TcpLayerTopRowReads.RowReads.frame old
    ([.retransState, .timersRetransmit] ++ TcpLayerTopRowReads.unreadParts) (by parts_same)
    [.firstHandoff, .persist] (by xparts_same)
    TcpLayerTopRowReads.RObs.all
    (TcpLayerTopRowReads.RObs.kept_of_quiet rfl _ log_put_off proto_put_off (by simp [TcpLayerTopRowReads.NoRedEntry]))
    TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
  reads_rest
  case tw_no_handoff => exact (absurd · why.live.2.2)
  case syn_timers_quiet =>
    intro half
    have quiet := old.syn_timers_quiet half
    exact ⟨quiet.1, (TcpEffect.armDeferredPersist_or row now).elim (·.trans quiet.2.1) id, quiet.2.2⟩
  case syn_sent =>
    intro syn
    have fresh := old.syn_sent syn
    have probes : (armDeferredRow row now).retrans.probe_since = row.retrans.probe_since :=
      ite_eq_right fun shut => TcpEffect.acked_of_zeroWindow shut (start syn)
    exact { fresh with
      no_owed := by rw [proto_put_off]; exact fresh.no_owed
      bytes_zero := by rw [proto_put_off]; exact fresh.bytes_zero
      probe_far := probes.trans fresh.probe_far
      our_syn := by rw [proto_put_off]; exact fresh.our_syn
      handoff_sent := fun flight => absurd (congrArg UScalar.val ((start syn).symm.trans idle)) flight.ne }
  case seat_reads => exact TcpLayerTopRowReads.seatReads_of_armed rfl rfl rfl rfl seated
  case rto_armed => exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max idle

private theorem sack_put_off (old : TcpLayerTopRowSack.RowSackCong lwE row inc) (why : ArmsDeferred row plan) :
    TcpLayerTopRowSack.RowSackCong lwE (armDeferredRow row now) (Inc.appendOwn inc [.entry (putOffEntry row now)]) :=
  .of_append old id rfl rfl log_put_off (by simp) (by simp) rfl le_rfl rfl
    (.of_none_out (congrArg UScalar.val why.empty).le) le_rfl

theorem rowRecords_put_off (old : RowRecords deviceMtu lwE row inc)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (reads : PutOffReads row inc) (why : ArmsDeferred row plan)
    (early : now ≠ seq.FAR) (finUnacked : row.state ≠ .FinWait2) (start : row.state = .SynSent → row.send.una = row.send.iss)
    (seated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max ≠ row.send.iss) :
    RowRecords deviceMtu lwE (armDeferredRow row now) (Inc.appendOwn inc [.entry (putOffEntry row now)]) := by
  obtain ⟨recovery, rowReads, path, sack⟩ := old
  refine ⟨recovery.put_off why reads early finUnacked rfl log_put_off ?_ fun karn =>
      TcpLayerTopRowRecovery.karnUnsampled_snoc karn id rfl rfl rfl rfl rfl log_put_off (fun _ _ e => by cases e),
    rowReads_put_off rowReads why start seated,
    path.of_same (fun f t => ⟨f, t⟩) rfl rfl rfl rfl (fun _ => by rw [proto_put_off]) (sm := rfl) (ss := id),
    sack_put_off sack why⟩
  rw [log_put_off, show (Inc.appendOwn inc _).agreed = inc.agreed from rfl,
    TcpLayerRtoWhole.wholeRto_same rto_put_off (by simp [Entry.isRtt])]
  exact (matched.rto_sync reads.four).2.2

/-- The timer of a SYN that waits reaches its first timeout from the call. -/
theorem synExpiry_put_off (old : TcpLayerSynExpiry.Row row inc) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (recovery : TcpLayerTopRowRecovery.RowRecovery row inc) (reads : PutOffReads row inc) (why : ArmsDeferred row plan) :
    TcpLayerSynExpiry.Row (deferRow (armDeferredRow row now)) (Inc.appendOwn inc [.entry (putOffEntry row now)]) := by
  refine old.extend why.live.1 (absurd · why.live.2.1) log_put_off rfl (TcpLayerSynExpiry.activeOpen_frame log_put_off rfl)
    fun silent past _ => ?_
  have unacked := reads.synAcked.mp silent.2.2
  have first : row.retrans.first_handoff = .None := by
    cases handoff : row.retrans.first_handoff with
    | None => rfl
    | Deferred => exact absurd unacked (TcpEffect.acked_of_zeroWindow (why.again handoff).1)
  have starts : earliestRtoPosition inc.agreed (entries inc.log) = none := by
    rw [earliestRtoPosition, show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from reads.flight,
      (recovery.handoff_sync reads.four why.empty.symm).2 first]
    rfl
  refine TcpLayerSynExpiry.arm past ⟨decide_eq_true unacked, starts⟩ nofun (nativeRto := row.rtt.rto.val) ?_ ?_
  · rw [rto_put_off]
    exact (matched.rto_sync reads.four).1
  · have deadline := TcpLayerTopTimersChosen.armDeferredDeadline_first now first
    cases held : row.ecn.timer_hold with
    | true => exact .inl ((TcpEffect.armDeferredDeadline_held now held).trans (why.first first).1)
    | false =>
      rw [show row.incarnation.ecn.timer_hold = false from held] at deadline
      exact .inr deadline.ge

end TcpLayerTopRowsInvPlusPrepare
