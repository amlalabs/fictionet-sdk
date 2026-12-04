import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.AckTs
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveTwClassify: the out-of-window branch -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {M Bf Rn Rw Ow : Type}

/-- A non-RST segment without a TSopt on a row that negotiated timestamps: dropped
silently (`dropMissingTs`), the row unchanged. -/
theorem tw_branch_miss
    {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row c1 c2 c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (env : TwBranchEnv mem config key row c1 c2 c' now1 inc dg net bytes seg segSpec rs)
    (hrst_f : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_t : twMiss c1 seg = true)
    (hc2 : c2 = c1) :
    TwBranchResult config key row c1 c' now1 inc dg net bytes segSpec := by
  have hrst_s : segSpec.header.flags.rst = false := by rw [env.hfl_rst, hrst_f]
  have hact_ok : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) := by
    unfold ActionOk
    simp only [twMkRx, Rx.seg, dgArrival, env.hph_sync, hrst_s, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, twVerd, hmiss_t]
    exact Or.inr (by simp)
  have hrtw_f : restartsTimeWait inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs .dropSilent) = false := by
    unfold restartsTimeWait; dsimp only [twMkRx]; simp
  refine env.hfinish_stay .dropSilent (Or.inl rfl) (Or.inr (by decide)) (fun h => by cases h) hact_ok ?_
    (fun h => absurd h (by decide))
  subst c2
  exact env.hmk_stay .dropSilent (TwCoreEq.refl c1)
    (by rw [env.hmw_non_proc .dropSilent (by decide), env.hc1_pres.send])
    (by rw [env.hc1_pres.send]; exact env.hmaxw_le)
    (by rw [env.hc1_pres.challenge, env.hc1_pres.settings]; exact env.hch_le0)
    rfl
    (fun hce' hece => by rw [env.hc1_pres.ecn_ece]; exact env.hece_non_proc .dropSilent (by decide) hce' hece)
    (fun hst tc htc => by
      rw [env.hc1_pres.agreed] at hst
      rw [env.hc1_pres.ts_recent, env.hc1_pres.last_ack_sent, env.hc1_pres.recv_cold, env.hc1_pres.now]
      exact tw_ts_non_proc env .dropSilent (by decide) hst tc htc)
    id
    (env.howed_of_dropSilent (fun h => env.hc1_step.owes_mono h) env.hc1_def)
    id (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (env.htw_unchanged .dropSilent (Or.inr (by decide)) hrtw_f)
    ⟨env.hc1_idle.1, env.hc1_idle.2.1, env.hc1_idle.2.2.1⟩
    env.hc1_step.wake_eq
    (by decide) (fun h => by cases h)
    (Or.inl env.hc1_pres.challenge)

end TcpLayerTopCloseArriveTwClassify
