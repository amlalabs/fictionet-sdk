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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Count
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Round
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.SentCong

/-! # TcpLayerTopTimersRowEmitResidualCongGate: `cong_sync` after the row emit, from the budget gate

`cong_sync_after_emit_of_round` leaves the fast-recovery round across the send (`hround`).
Here `hround` is proved from the native round step (`sent_cong`: a send with sequence space
in fast recovery counts one more segment and becomes the round's last send) and
`round_part_after_send`, given three facts about the send:

* `hstream`: a send with sequence space is a stream send (not a keep-alive form);
* `hgate`: a send the round counts (`episodeDataSend`, not `partialAckResend`) goes only
  below the round's budget;
* `hwrap`: no send of the episode whose round is still open occupies a position the send
  raises SND.MAX over. -/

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

private theorem u64_max_val' : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_one_val (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min 18446744073709551615 (a.val + 1) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val']
  rfl

/-- **`cong_sync` after the row emit, given the budget gate.** -/
theorem cong_sync_after_emit_of_gate {Bf Rn : Type}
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
    (hstream : established inc.agreed inc.proto = true → 0 < tx.seg.segLen →
      streamSend inc.agreed inc.proto tx.seg = true)
    (hgate : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        episodeDataSend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = true →
        partialAckResend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = false →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val)
    (hwrap : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
      ∀ i z m, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent z m) →
        streamSend inc.agreed (proj ((entries inc.log).take i)) z.seg = true →
        (lossEpisode inc.agreed ((entries inc.log).take i)).1 = some ep →
        (∀ k, i ≤ k → k ≤ (entries inc.log).length →
          (lossEpisode inc.agreed ((entries inc.log).take k)).1.isSome = true) →
        RoundOpen inc.agreed (entries inc.log) i →
        ∀ y, row.send.max.val ≤ y → y < row'.send.max.val →
          occupies z.seg (UInt32.ofNat y) = false) :
    Fld.holds deviceMtu lwB lwE l' nm' row' (Inc.appendOwn inc [.entry (.sent tx more)]) .cong_sync := by
  refine cong_sync_after_emit_of_round hft hrm0 hcore hcur hcong_eq hrun hsound hiss_una hunamax
    hmax_span hend_span hseq_le hseq_ge hseqw hseglen hrst hsnd' ?_
  intro hest ep hep
  obtain ⟨-, -, -, -, -, hfi, -, hepP, -⟩ := hrm0.cong_sync hft hest
  obtain ⟨-, -, -, -, -, e6, e7⟩ := hepP ep hep
  have hfast : row.incarnation.congestion.recovery = .Fast :=
    hfi.mpr (Or.inr (by rw [hep]; rfl))
  obtain ⟨e1, he1, -, hlf, hbud, -, -, hcnt, hkp⟩ := sent_cong bR bM eR eM now row row' built hrun hsound
  have he : e1.val = end1.val := by rw [he1, hcur.end_val]
  have hmax' : row'.incarnation.send.max.val = max end1.val row.incarnation.send.max.val :=
    hcur.max_val
  have huna' : row'.incarnation.send.una = row.incarnation.send.una := hcur.una
  refine ⟨hlf, hbud, ?_⟩
  have hbudv : row'.send_cold.ep_seg_budget.val = row.send_cold.ep_seg_budget.val := by
    change row'.incarnation.send_cold.ep_seg_budget.val = row.incarnation.send_cold.ep_seg_budget.val
    rw [hbud]
  have hunav : row'.send.una.val = row.send.una.val := by
    change row'.incarnation.send.una.val = row.incarnation.send.una.val
    rw [huna']
  rw [hbudv, hunav]
  exact round_part_after_send (a := inc.agreed) (tr := entries inc.log) (s := tx) (n := more)
    (seq := built.plan.seq.val) hep e6 e7
    (by change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hmax']; omega)
    hseqw
    (fun hlen => by
      change built.plan.seq.val < row'.incarnation.send.max.val
      rw [hmax']; omega)
    (hstream hest)
    (fun hlen => by
      obtain ⟨h1, h2, -⟩ := hcnt ⟨hfast, by omega⟩
      have hv := sat_add_one_val row.incarnation.send_cold.ep_seg_sent
      change row.incarnation.send_cold.ep_seg_sent.val ≤ row'.incarnation.send_cold.ep_seg_sent.val ∧
        (row.incarnation.send_cold.ep_seg_sent.val < row.incarnation.send_cold.ep_seg_budget.val →
          row'.incarnation.send_cold.ep_seg_sent.val = row.incarnation.send_cold.ep_seg_sent.val + 1) ∧
        row'.incarnation.send_cold.ep_last_seq.val = built.plan.seq.val
      rw [h1, h2, hv]
      have hb := row.incarnation.send_cold.ep_seg_budget.hBounds
      have hs := row.incarnation.send_cold.ep_seg_sent.hBounds
      simp only [UScalarTy.numBits] at hb hs
      refine ⟨by omega, fun hlt => by omega, rfl⟩)
    (fun hlen => by
      obtain ⟨h1, h2, -⟩ := hkp (fun h => hlen (by omega))
      change row'.incarnation.send_cold.ep_seg_sent.val = row.incarnation.send_cold.ep_seg_sent.val ∧
        row'.incarnation.send_cold.ep_last_seq.val = row.incarnation.send_cold.ep_last_seq.val
      rw [h1, h2]; exact ⟨rfl, rfl⟩)
    (hgate hest ep hep)
    (hwrap hest ep hep)

end TcpLayerTopTimersRowEmitResidual
