import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Step.SameAckCongestionStep
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Tail

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
  TcpLayerTopDataRfcLossHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section SameAckStep

open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The `ReactionStep` of a congestion window cut after the receive of an
arrival that leaves SND.UNA, on any open row: the record `.congestion x.t c`
lowers cwnd strictly below the last record's (`hcut`) and ssthresh at most
to it (`hss`). This is `handle_ece`'s cut above one segment (RFC 3168
section 6.1.2: cwnd to max(cwnd/2, SMSS) with cwnd above SMSS, ssthresh
at most the old one). The record's step is `congestionStepOk_same_ack`'s
(`hthird` on a third duplicate ACK outside recovery), and a `cwndReduced`
after it is the strict reduction's (`CwndReducedOk`): the record is the last
entry of the log, past the receive, which acknowledges nothing new, outside
SACK loss recovery (`hnoSackRec`), so it is no recovery deflation. The row enters only through the open-row wire flags
after the receive (`hopen`). The cut at one segment (cwnd kept, ssthresh
lowered) is not this case. -/
theorem same_ack_cut_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {pc c : CongestionVars} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hpc : congestionNow trB = some pc)
    (hcut : c.cwnd < pc.cwnd) (hss : c.ssthresh ≤ pc.ssthresh) (hsmss_prev : c.smss ≤ pc.smss)
    (hnoSackRec : sackAgreed (proj trB) = false ∨
      (inRecovery a trB || (lossEpisode a trB).1.isSome) = false)
    (hthird : isDuplicateAck a (proj trB) x = true → entersFastRecovery a trB x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c.ssthresh ≤ lossThresholdFor (cubicOn trB) (flightSize a (proj trB) - limitedSent a trB)
          c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c.smss ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb key) net a tr)
    (hopen : reduced = true →
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧
      (lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false) ∧
      timeWait a (proj tr) = false) :
    ReactionStep rb key net a reopened
      (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t c :: TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  have hnew : acksNew a (proj trB) x = false := by
    unfold acksNew; rw [hak, TcpProtoSpec.SendStream.lt32_self]
  have hstep := congestionStepOk_same_ack (a := a) (trB := trB) (x := x) (m := m)
    (optUrg := optUrg) (c := c) hpc hnew hss (Or.inl (Nat.le_of_lt hcut)) hthird
  -- the log after the receive and its optional report
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)), e.isReaction = true := by
    intro e he
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]; rfl
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      some pc := by
    have hsplit : trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
      simp
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hlt := TcpLayerTopDataProcTail.lastTrigger_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rfl hreact
  have htake := TcpLayerTopDataProcTail.take_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  -- the receive acknowledges nothing new and the row is not in SACK loss recovery
  -- (`hnoSackRec`): the record is no recovery deflation
  have hdefl : isRecoveryDeflation a (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) = false := by
    unfold isRecoveryDeflation
    rcases hnoSackRec with h | h <;> simp [hlt, htake, hnew, h]
  intro offer handed cookie
  refine same_ack_congestion_step rb key net htime hak hflt hstep hsmss
    (fun pc' hpc' => ?_) (fun pc' hpc' => ?_) ?_
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hsmss_prev
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    omega
  · intro hred
    have hflags := hopen hred
    dsimp only at hflags ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hflags
    have hlen : ∀ (T : List (Entry TcpLayerTopInv.Msg)) (e : Entry TcpLayerTopInv.Msg),
        (T ++ [e]).length = T.length + 1 := fun T e => by simp
    refine ⟨h1, h2, h3, h4, Or.inl h5, (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).length,
      by rw [hlen]; exact Nat.lt_succ_self _, ?_, Or.inl ?_⟩
    · intro k hk hk2 t'
      rw [hlen] at hk2
      exfalso
      omega
    · refine ⟨x.t, c, pc, ?_, ?_, hcut, ?_⟩
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hcn
      · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hdefl

end SameAckStep

section SameAckBounds

open TcpProtoSpec.HostForm

open TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopDataGeneralClassify (OpenEnv)

open TcpLayerTopDataGeneralRxBridge (SegRel)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The record's bounds from the actual ACK check -/

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopCloseArriveCcSpec TcpLayerTopRowRecovery in

#print axioms same_ack_cut_step

end SameAckBounds
end TcpLayerTopDataGeneralGoReactCong
