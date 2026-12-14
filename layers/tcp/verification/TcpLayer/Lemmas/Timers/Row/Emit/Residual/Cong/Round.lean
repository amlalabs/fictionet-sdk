import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.AfterTupleCong
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.SentCong

/-! # TcpLayerTopTimersRowEmitResidualCongRound: `cong_sync` after the row emit, from the round step

`TcpLayerTopTimersRowEmitActive.cong_sync_preserved_after_emit` proves `cong_sync` after a
`Layer.emit` from four premises. Three are proved here from the emit's facts: the congestion
state is kept (`SentPost.congestion_eq`), a position that stayed outstanding is below the old
SND.MAX (`prior_occ_lt_max`), and the previous loss window moves on the row as in the log
(`prev_loss_step`, from `sent_cong`). The fourth, the fast-recovery round across the send
(`hround`), is a premise. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (SentCorePreserved)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-- **`cong_sync` after the row emit, given the round step.** -/
theorem cong_sync_after_emit_of_round {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {built : output.Built} {now : U64} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row built.plan row' end1)
    (hcong_eq : row'.congestion = row.congestion)
    (hrun : output.Conn.sent bR bM eR eM row built now = ok row')
    (hsound : ColdMaskSound row)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hend_span : end1.val - row.send.una.val ≤ 1073741826)
    (hseq_le : built.plan.seq.val ≤ row.send.max.val)
    (hseq_ge : row.send.una.val ≤ built.plan.seq.val ∨ built.plan.seq.val + 1 = row.send.una.val)
    (hseqw : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hseglen : built.plan.seq.val + tx.seg.segLen = end1.val)
    (hrst : tx.seg.header.flags.rst = false)
    (hsnd' : established inc.agreed inc.proto = true →
      (sndState inc.agreed (inc.proto ++ [.sent tx])).una = UInt32.ofNat row'.send.una.val ∧
      (sndState inc.agreed (inc.proto ++ [.sent tx])).nxt = UInt32.ofNat row'.send.max.val)
    (hround : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        row'.send_cold.loss_flight = row.send_cold.loss_flight ∧
        row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget ∧
        (row'.send_cold.ep_seg_sent.val > 0 →
          row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc.agreed (entries inc.log ++ [.sent tx more])
            row'.send_cold.ep_last_seq.val) ∧
        RoundSync inc.agreed (entries inc.log ++ [.sent tx more]) ep
          row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) :
    Fld.holds deviceMtu lwB lwE l' nm' row' (Inc.appendOwn inc [.entry (.sent tx more)]) .cong_sync := by
  have hmax' : row'.incarnation.send.max.val = max end1.val row.incarnation.send.max.val :=
    hcur.max_val
  have huna' : row'.incarnation.send.una = row.incarnation.send.una := hcur.una
  have hprior : established inc.agreed inc.proto = true → ∀ i s n, i < (entries inc.log).length →
      (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      ∀ y, row.send.una.val ≤ y → y < row'.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i < k → k ≤ (entries inc.log).length →
          outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) →
        y < row.send.max.val := fun hest =>
    prior_occ_lt_max hrm0 hft hest hiss_una hunamax
      (by dsimp only [conn.Conn.send] at *; omega)
      (by dsimp only [conn.Conn.send] at *; omega)
  have hprev : established inc.agreed inc.proto = true →
      rowPreviousLoss row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
    intro hest
    obtain ⟨e1, he1, hpls, -, -, hC, hnC, -, -⟩ := sent_cong bR bM eR eM now row row' built hrun hsound
    have he : e1.val = end1.val := by rw [he1, hcur.end_val]
    rw [he, ← hmax'] at hC hnC
    obtain ⟨-, -, -, -, -, hrec1, hrec2, -, -, -, -, hhist0⟩ := hrm0.cong_sync hft hest
    have hgt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss hrm0 hft hest hiss_una hunamax
    obtain ⟨-, hsu, hsn⟩ := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hrm0 hft (by omega)
    obtain ⟨hsu', hsn'⟩ := hsnd' hest
    refine prev_loss_step (seq := built.plan.seq.val) (e1 := end1.val)
      (M := row'.incarnation.send.max.val) hhist0.1
      (fun hf => ?_) (fun hs => hrec1.mpr (Or.inr hs)) hsu' hsn' huna'
      (by dsimp only [conn.Conn.send] at *; omega) (by dsimp only [conn.Conn.send] at *; omega)
      hseqw hseq_le (by dsimp only [conn.Conn.send] at *; omega)
      (by dsimp only [conn.Conn.send] at *; omega) hmax' hrst ⟨hsu, hsn⟩ hunamax
      hpls hC hnC
    rcases hrec1.mp hf with h | h
    · exact hrec2 h
    · exact h
  exact TcpLayerTopTimersRowEmitActive.cong_sync_preserved_after_emit hft hrm0 hcore hcur hcong_eq
    hprev hprior hround

end TcpLayerTopTimersRowEmitResidual
