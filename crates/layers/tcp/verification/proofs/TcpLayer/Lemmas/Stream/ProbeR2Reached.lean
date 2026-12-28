import TcpLayer.Inv.TopInv.RowDefs.R2Blocked
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # R2 for the probes of a closed window, on the row and in the log

When the row that probes has passed its R2 (`R2Blocked`), the log has R2 reached for the probes, and the last one not
answered. A connection that goes on has no timeout of the probes at which R2 was reached: that timeout closes it
(RFC 9293 sections 3.8.3 (c) and 3.8.6.1). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerTopStreamProbe

variable {deviceMtu : U32} {Bf Rn M : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
  {cfg : EndpointConfig} {a : Agreed} {log earlier : List (Entry M)} {r2 : Threshold} {t : Nat}

/-- A row that probes has the window closed and nothing in flight in its log. -/
theorem shut_of_probing (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (on : TcpEffect.probing row = true) : Shut inc.agreed (entries inc.log) := by
  obtain ⟨closed, flat, acked, -⟩ := TcpEffect.probing_iff.mp on
  have flat := congrArg UScalar.val flat
  have synAcked := (matched.snd_sync four (acked.trans_eq flat.symm)).2.2.2.1
  refine ⟨Bool.and_eq_true_iff.mpr ⟨synAcked.trans (decide_eq_true acked),
    (TcpLayerTopRowEmitRecords.adoptedZero_iff_window matched four open_ acked flat.ge).mpr closed⟩, ?_⟩
  exact Option.isNone_iff_eq_none.mpr
    ((TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four acked.le flat.ge (by omega)).trans (ite_eq_right flat.not_gt))

/-- **The row's R2 is the log's R2 for a probe.** -/
theorem probe_r2_reached_of_blocked (held : R2Blocked row now) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (on : TcpEffect.probing row = true)
    (began : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val) (later : now.val ≤ t) :
    windowProbesAnswered inc.agreed (entries inc.log) = false ∧
      ∃ r2, (windowThresholds tcpEndpointConfig (entries inc.log)).2 = some r2 ∧
        windowProbesReached inc.agreed (entries inc.log) t r2 = true := by
  obtain ⟨closed, -, acked, -⟩ := TcpEffect.probing_iff.mp on
  have synced : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => acked.ne (congrArg UScalar.val same).symm
  have stall := matched.window_probe_sync.stall four open_ (shut_of_probing matched four open_ on)
  obtain ⟨-, started, finite, elapsed, enough⟩ := held
  simp only [synced, closed, decide_false, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.false_eq_true, true_and] at started finite elapsed
  have first := stall.first.trans (ite_eq_right started)
  have count := stall.count
  have came := began.resolve_left started
  rw [conn.R1_RETRANSMISSIONS_val] at enough
  refine ⟨windowProbesAnswered_of_some (by rw [first]; rfl), _, matched.settings_sync.2.2.1.trans
    (ite_eq_right fun far => finite.ne (congrArg UScalar.val far)), ?_⟩
  simp only [windowProbesReached, first, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  simp only [conn.Conn.retrans] at count came ⊢
  omega

/-- R2 is greater than R1, so it is not reached before a probe went. -/
theorem probe_went_of_reached (limit : (windowThresholds cfg earlier).2 = some r2)
    (hit : windowProbesReached a log t r2 = true) : (windowProbes a log).2.2.isSome = true := by
  by_contra unsent
  have none_ := windowProbes_eq_none (Option.not_isSome_iff_eq_none.mp unsent)
  have past (r1 : Threshold) : windowProbesReached a log t (r1Past r1) = false := by
    induction r1 <;> simp_all [r1Past, windowProbesReached]
  simp only [windowThresholds] at limit
  unfold r2AboveR1 at limit
  split at limit
  · cases limit
  · split at limit <;> obtain rfl := Option.some.inj limit <;> simp [windowProbesReached, none_, past] at hit

/-- **No timeout of the probes with R2 reached stands in the log of a connection that goes on.** -/
theorem probe_r2_unreached_of_live (ok : R2Ok cfg a log)
    (responded : NoPendingR2Timeout cfg a log) (live : ended (proj log) = false) {i : Nat}
    (timeout : probeTimedOut a log i t) (limit : (windowThresholds cfg (log.take i)).2 = some r2) :
    windowProbesReached a (log.take (i + 1)) t r2 = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  have went := probe_went_of_reached limit hit
  obtain ⟨e, at_, is⟩ : ∃ e, log[i]? = some e ∧ Expiry a (log.take i) t e :=
    timeout.elim (fun is => ⟨_, is.1, .inl ⟨rfl, is.2⟩⟩) fun is => ⟨_, is.1, .inr ⟨rfl, is.2⟩⟩
  rw [List.take_add_one, at_, Option.toList_some, windowProbes_expiry a _ is] at went
  have unanswered : windowProbesAnswered a (log.take i) = false :=
    windowProbesAnswered_of_some (by split at went <;> assumption)
  obtain ⟨k, t', -, closed⟩ := ok.2.2.2.2 i t timeout (responded.2 i t timeout r2 limit hit unanswered) r2 limit hit unanswered
  exact TcpLayerTopDataRfcRx.not_mem_closed_of_ended_false live t' .timeout
    (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? closed, rfl⟩)

end TcpLayerTopStreamProbe
