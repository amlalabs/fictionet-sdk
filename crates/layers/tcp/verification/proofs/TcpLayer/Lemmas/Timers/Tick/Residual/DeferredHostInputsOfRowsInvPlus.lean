import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus (RowRecords RowsInvPlus RecordsInv)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerTopTimersTickRtoShape (TickRtoBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond (rtoSyn rtoZwp rtoSince)
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerTopTimersTickCloseR2 (R2RetryMatches R2RetryMatchesCs)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickRecordInputsCs TimerResentRange BackoffRetry
  TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickRecordInputs
open TcpLayerTopTimersTickDeferredReceipt

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ConcreteWitnessHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem u64_lt_far_iff (u : U64) : u.val < seq.FAR.val ↔ u ≠ seq.FAR := by
  constructor
  · intro hlt heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  · intro hne
    have hbd := u.hBounds
    have hne' : u.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
    rw [seq.FAR_val] at hne' ⊢
    dsimp only [UScalar.max, UScalarTy.numBits] at hbd
    omega

end ConcreteWitnessHelpers

section TickRecordSection

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 1: Discharges and guarded theorems of `TickRecordResidual` -/

/-- **Guarded ZWP clock-finiteness discharge:** when `rtoZwp r = true` and `probe_since ≠ seq.FAR`,
`(rtoSince r).val < seq.FAR.val`. -/
theorem rtoSince_lt_far_of_zwp {Bf Rn : Type} {r : conn.Conn Bf Rn}
    (hzwp : rtoZwp r = true) (hprobe : r.retrans.probe_since ≠ seq.FAR) :
    (rtoSince r).val < seq.FAR.val := by
  have hsince : rtoSince r = r.retrans.probe_since := by
    unfold rtoSince; rw [hzwp]; rfl
  rw [hsince]
  exact (u64_lt_far_iff _).mpr hprobe

end TickRecordSection

section DeferredOriginSection

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 3: Discharges, minimal residual, and counterexamples for `DeferredHostInputs` / `DeferredOriginFacts` -/

variable {M Bf Rn Rw Ow : Type}

/-- The deferred first-handoff facts a tick reads, from the row records of the
witness (`RowRecovery.deferred_origin`, `handoff_sync`, `una_since_far`). -/
theorem deferredOriginFacts_of_rowsInvPlus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    DeferredOriginFacts row inc := by
  have hrec := rowsPlus.recovery slot last
  refine ⟨?_, ?_, ?_⟩
  · intro four una hret hhold
    by_cases htw : row.state = .TimeWait
    · have rmi := (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four
        last).2.2.2
      exact absurd (rmi.tw_retransmit_clear htw) hret
    · exact (hrec.deferred_origin four).unheld_deferred (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four)
        (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four) htw una hret hhold
  · intro four una hdef
    obtain ⟨issUna, _, _, rmi⟩ :=
      TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four last
    obtain ⟨_, _, _, htr⟩ := (reads.1 (slotRecordId i row) rmi.in_names).2.2.2.2.2.2.2.2 inc
      (List.mem_of_getLast? last)
    have hsyn_iff := synAcked_false_iff_una_eq_iss rmi four issUna una htr
    obtain ⟨o, ho, hseq, htime, _, _⟩ := (hrec.handoff_sync four una).1 hdef
    have hsyn_pre := (hrec.deferred_origin four).syn_prefix_sync (entries inc.log) (List.prefix_refl _) o ho
    refine ⟨o, ho, hseq, htime, ?_, fun armed => ⟨(hrec.deferred_origin four).idle_probe_sync four una hdef o ho, ?_⟩⟩
    · rw [hsyn_pre]
      cases hsa : (sndState inc.agreed inc.proto).synAcked with
      | false =>
        have hsa' : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hsa
        simp [hsa', hsyn_iff.mp hsa]
      | true =>
        have hsa' : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := hsa
        have hne : row.send.una ≠ row.send.iss := fun h => by
          have hf := hsyn_iff.mpr h; rw [hsa] at hf; cases hf
        simp [hsa', hne]
    · exact (u64_lt_far_iff _).mpr fun hfar => armed (hrec.una_since_far four (Or.inr hdef) hfar)
  · intro four unaIss pre hpre _ origin horig
    obtain ⟨issUna, unaMax, _, rmi⟩ :=
      TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four last
    have hsa_end : (sndState inc.agreed inc.proto).synAcked = false := by
      by_cases hum : row.send.una = row.send.max
      · obtain ⟨_, _, _, htr⟩ := (reads.1 (slotRecordId i row) rmi.in_names).2.2.2.2.2.2.2.2 inc
          (List.mem_of_getLast? last)
        exact (synAcked_false_iff_una_eq_iss rmi four issUna hum htr).mpr unaIss
      · have hlt : row.send.una.val < row.send.max.val :=
          Nat.lt_of_le_of_ne unaMax (fun heq => hum (UScalar.eq_of_val_eq heq))
        exact (TcpLayerTopTimersTickRtoCond.synAcked_false_iff rmi four issUna hlt).mpr unaIss
    have hsa_pre := synAcked_prefix_false inc.agreed hpre hsa_end
    rw [(hrec.deferred_origin four).syn_prefix_sync pre hpre origin horig, hsa_pre]
    rfl

/-- `DeferredHostInputs` from the row records of the witness. -/
theorem deferredHostInputs_of_rowsInvPlus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) :
    DeferredHostInputs mem s cs :=
  fun _ _ slot _ last =>
    ⟨rowsPlus.recovery slot last, deferredOriginFacts_of_rowsInvPlus reads rowsPlus slot last,
      (rowsPlus.reads slot last).fin_past_iss⟩

end DeferredOriginSection

#print axioms rtoSince_lt_far_of_zwp
#print axioms deferredOriginFacts_of_rowsInvPlus
#print axioms deferredHostInputs_of_rowsInvPlus

end TcpLayerTopTimersTickResidual
