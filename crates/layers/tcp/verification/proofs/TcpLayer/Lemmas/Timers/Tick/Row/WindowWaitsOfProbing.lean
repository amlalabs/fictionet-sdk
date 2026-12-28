import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Stream.ProbeRto
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.Waits
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval

/-! # Nothing waits for a closed window while the row does not probe one

With nothing outstanding (SND.MAX = SND.NXT = SND.UNA), a row that does not probe a closed
window (`output.Conn.probing` false: the window is open, the SYN is not acknowledged, or
neither text nor a FIN waits) has a log where nothing waits for one either
(`windowWaits = false`). The keep-alives' user timeout closes only such a row
(`alive.rs` `idle_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickRow

/-- A row with nothing outstanding that does not probe a closed window: nothing waits for a
closed window in its log. -/
theorem windowWaits_false_of_not_probing {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hntw : row.incarnation.state ≠ conn.State.TimeWait)
    (hiss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hmax : row.incarnation.send.max = row.incarnation.send.una)
    (hnext : row.incarnation.send.next = row.incarnation.send.una)
    (hprobing : TcpEffect.probing row = false) :
    windowWaits inc.agreed (entries inc.log) = false := by
  cases hww : windowWaits inc.agreed (entries inc.log) with
  | false => rfl
  | true =>
    exfalso
    simp only [windowWaits, zeroWindowRegime, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hww
    obtain ⟨⟨⟨hsa, hadz⟩, -⟩, hwait⟩ := hww
    change (sndState inc.agreed inc.proto).synAcked = true at hsa
    change adoptedZero inc.agreed inc.proto = true at hadz
    -- The log's SYN is acknowledged, so SND.UNA is past the ISS.
    have hiu : row.incarnation.send.iss.val < row.incarnation.send.una.val := by
      by_contra hle
      have heq : row.incarnation.send.una.val = row.incarnation.send.iss.val := by omega
      by_cases hlt : row.incarnation.send.iss.val < row.incarnation.send.max.val
      · have hss := hrm.snd_sync hft hlt
        rw [hss.2.2.2.1] at hsa
        simp [heq] at hsa
      · have hmi : row.incarnation.send.max.val = row.incarnation.send.iss.val := by
          rw [hmax]; omega
        have hsyns := (hrm.unsent_syn_no_syns hft hmi).1
        have hnone := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hsyns
        rw [TcpLayerTopCloseRowEnd.synAcked_of_iss_none _ _ hnone] at hsa
        cases hsa
    have hum : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := by rw [hmax]
    have hw0 : row.incarnation.send.window = 0#u64 :=
      (TcpLayerTopRowEmitRecords.adoptedZero_iff_window hrm hft hntw hiu hum).mp hadz
    -- The window is closed and nothing is outstanding, so a row that does not probe has no
    -- text and no FIN waiting.
    have idle : ¬ TcpLayerTopTimersWaits.Waits row := fun waits => by
      rw [TcpEffect.probing_iff_waits.mpr ⟨hw0, hmax, hiu, waits⟩] at hprobing
      cases hprobing
    obtain ⟨noText, noFin⟩ := not_or.mp idle
    have hfu : TcpEffect.finUnsent row = false := Bool.eq_false_iff.mpr noFin
    have hlen : row.send_buffer.len.val = 0 := by
      have hn := congrArg UScalar.val hnext
      omega
    rcases hwait with hq | ⟨hcc, hfn⟩
    · -- Queued text is text in the send buffer (`written_eq`), and the buffer is empty.
      have hwr := hrm.written_eq hft
      unfold queued at hq
      unfold textStart at hwr
      simp only [conn.Conn.send] at hwr
      rw [hmax, hlen] at hwr
      omega
    · -- The FIN waits: a close was called, so the row holds a FIN; queued, `fin_unsent`
      -- answers true; sent, the log has our FIN.
      have hfin_ne := (hrm.fin_called_iff hft).mpr hcc
      change (ourFinSeq inc.proto).isNone = true at hfn
      cases hf : row.incarnation.send.fin with
      | None => exact hfin_ne hf
      | Queued => rw [TcpEffect.finUnsent_queued row hf] at hfu; cases hfu
      | Sent at' =>
        have hsome := (hrm.fin_sent_iff hft).1 at' hf
        rw [hsome] at hfn
        cases hfn

/-- A row that probes a closed window (`output.Conn.probing`) has a log where text or the FIN
waits for that window (`windowWaits`), when no FIN of ours is sent: the converse of
`windowWaits_false_of_not_probing`. -/
theorem windowWaits_true_of_probing {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.incarnation.state)
    (hntw : row.incarnation.state ≠ conn.State.TimeWait)
    (hnext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val ∧
      row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hprobing : TcpEffect.probing row = true)
    (hnf : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at') :
    windowWaits inc.agreed (entries inc.log) = true := by
  obtain ⟨hw0, hmax, hiu, waits⟩ := TcpEffect.probing_iff_waits.mp hprobing
  have hmv : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val hmax
  have hnext' : row.incarnation.send.next = row.incarnation.send.una :=
    UScalar.eq_of_val_eq (by omega)
  -- The log's SYN is acknowledged and its adopted window is zero.
  have him : row.send.iss.val < row.send.max.val := by
    have h : row.incarnation.send.iss.val < row.incarnation.send.max.val := by omega
    exact h
  have hss := hrm.snd_sync hft him
  have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hadz : adoptedZero inc.agreed inc.proto = true :=
    (TcpLayerTopRowEmitRecords.adoptedZero_iff_window hrm hft hntw hiu (Nat.le_of_eq hmv.symm)).mpr hw0
  -- Nothing is outstanding.
  have heo : earliestOutstanding inc.agreed inc.proto = none := by
    rw [earliestOutstanding_of_row hrm hft (by omega) (by omega) (by omega)]
    simp [hmv]
  simp only [windowWaits, zeroWindowRegime, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨⟨hsa, hadz⟩, by change (earliestOutstanding inc.agreed inc.proto).isNone = true; rw [heo]; rfl⟩, ?_⟩
  by_cases hlen : row.send_buffer.len.val = 0
  · -- Only the FIN waits: it is queued, so a close was called and no FIN of ours is in the log.
    have hfu : TcpEffect.finUnsent row = true := waits.resolve_left (by omega)
    right
    cases hf : row.incarnation.send.fin with
    | None => rw [TcpEffect.finUnsent_none row hf] at hfu; cases hfu
    | Sent at' => exact absurd hf (hnf at')
    | Queued =>
      refine ⟨(hrm.fin_called_iff hft).mp (by simp [conn.Conn.send, hf]), ?_⟩
      change (ourFinSeq inc.proto).isNone = true
      rw [(hrm.fin_sent_iff hft).2 (Or.inr (by simp [conn.Conn.send, hf]))]
      rfl
  · -- Text waits: the send buffer holds octets past SND.MAX = SND.UNA, which the log has queued.
    left
    have hwr := hrm.written_eq hft
    unfold queued
    unfold textStart at hwr
    simp only [conn.Conn.send] at hwr
    rw [hmax] at hwr
    omega

end TcpLayerTopTimersTickRow
