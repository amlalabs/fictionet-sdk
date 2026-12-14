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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section FastInner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopDataGeneralGoReactCong (RoundKeep ep_round_ack_round ingest_sack_blocks_round)

/-- `advance_una_inner` in fast recovery, ECN-Echo taken or not, for either
controller: with a sound `COLD_RX` bit fast recovery takes the cold path,
whose `advance_una_cold_fast` it reads; the timer steps after it keep the
congestion and cold send state. `hsum` (the loss window past `ack` fits) is
needed only on a full ACK. -/
theorem advance_una_inner_fast {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d)
    (hf : x.congestion.recovery = .Fast)
    (hrx : ece = true ∨ (coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0))
    (hsum : x.congestion.recover.val < ack.val → ack.val + max x.send_cold.loss_flight.val 1 < 2 ^ 64) :
    (ack.val ≤ x.congestion.recover.val →
        PartialAck x d (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt x) - textStart x)) ∧
      (x.congestion.recover.val < ack.val → FullAck x d ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x d) ∧
      (d.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      (x.congestion.mss.val ≤ x.congestion.ssthresh.val →
        d.congestion.mss.val ≤ d.congestion.ssthresh.val) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hfa, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨ts, hts, h⟩ := bind_ok_inv h
  obtain ⟨te, hte, h⟩ := bind_ok_inv h
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  -- the octets `advance_una_cold` is told the ACK covers
  have hfav : fa.val = TcpLayerTopDataGeneralGoAckBuf.finAt x := by
    unfold TcpLayerTopDataGeneralGoAckBuf.finAt
    cases hk : x.incarnation.send.fin <;> rw [hk] at hfa <;>
      exact congrArg UScalar.val (Prod.mk.inj (ok_inj hfa)).2.symm
  have hi1v : i1.val = x.send.iss.val + 1 := by
    rw [TcpLayerCongestion.add_ok_val hi1]; rfl
  have htsv : ts.val = max x.send.una.val (x.send.iss.val + 1) := by
    rw [TcpEffect.max64_val hts, hi1v]
  have hackedv : acked.val = min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt x) - textStart x := by
    unfold textStart
    rw [TcpLayerCongestion.sub0_val hacked, TcpEffect.min64_val hte, htsv, hfav]
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max ∧
      y.cold_mask.val &&& 18 = x.cold_mask.val &&& 18 ∧ y.cc = x.cc := by
    split at hy
    · have e := left_handshake_edge_cc hy
      have controller := left_handshake_edge_cubic hy
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, controller⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : (ack.val ≤ x.congestion.recover.val → PartialAck x x1 acked.val) ∧
      (x.congestion.recover.val < ack.val → FullAck x x1 ack) ∧
      (ack.val ≤ x.congestion.recover.val → RoundKeep x x1) ∧
      (x1.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) ∧
      (x.congestion.mss.val ≤ x.congestion.ssthresh.val →
        x1.congestion.mss.val ≤ x1.congestion.ssthresh.val) := by
    split at hx1
    · have hfy : y.congestion.recovery = .Fast := by rw [hy1.1.1]; exact hf
      have hsy : y.congestion.recover.val < ack.val →
          ack.val + max y.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        intro hg
        rw [hy1.1.2.1]
        exact hsum (by rw [hy1.1.1] at hg; exact hg)
      obtain ⟨hp, hq, hr, epoch, threshold⟩ := advance_una_cold_fast hx1 hfy hsy
      have hry : y.congestion.recover = x.congestion.recover := by rw [hy1.1.1]
      refine ⟨fun hle => PartialAck.cc_left hy1.1 hy1.2.2.1 (hp (by rw [hry]; exact hle)),
        fun hgt => FullAck.cc_left hy1.1 hy1.2.2.1 (hq (by rw [hry]; exact hgt)),
        fun hle => RoundKeep.trans (RoundKeep.of_eq (congrArg (·.ep_seg_sent) hy1.1.2.1))
          (hr (by rw [hry]; exact hle)), fun active => by simpa only [hy1.2.2.2.2] using epoch active,
        fun old => threshold (by rw [hy1.1.1]; exact old)⟩
    · rename_i hcond
      have hce : ece = false := by
        cases ece
        · rfl
        · simp at hcond
      subst hce
      have hrx' : coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0 := by
        rcases hrx with h | h
        · cases h
        · exact h
      have m18 : conn.COLD_RX.val ||| conn.COLD_LIMITED.val = 18 := by
        rewrite [conn.COLD_RX_eq, conn.COLD_LIMITED_eq]
        decide
      have hz : y.cold_mask.val &&& 18 = 0 := by
        simpa [m18] using hcond
      rw [hy1.2.2.2.1] at hz
      exact absurd hf (quiet_of_mask_clear hrx' hz).2.1
  obtain ⟨hp1, hq1, hr1, epoch1, threshold1⟩ := h1
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : LossFrame x1 before) : LossFrame x1 after :=
    LossFrame.trans prior (LossFrame.of_cc (set_retransmit_cc run) (set_retransmit_cubic run))
  have hfin : LossFrame x1 d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : LossFrame x1 after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨fun hle => by rw [← hackedv]; exact PartialAck.lf_right (hp1 hle) hfin,
    fun hgt => FullAck.lf_right (hq1 hgt) hfin,
    fun hle => RoundKeep.trans (hr1 hle) (RoundKeep.of_eq hfin.2.2.2.1),
    fun active => epoch1 (by simpa only [hfin.2.2.2.2] using active),
    fun old => by rw [hfin.1]; exact threshold1 old⟩

#print axioms advance_una_inner_fast

end FastInner

section FastCongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `cong_sync` of the processed row after a full ACK in fast recovery (RFC 6582
section 3.2 step 3: "If this ACK acknowledges all of the data up to and
including recover, then the ACK acknowledges all the intermediate segments
sent between the original transmission of the lost segment and the receipt
of the third duplicate ACK. Set cwnd to ... ssthresh ... Exit the fast
recovery procedure"; RFC 6675 section 5): the log ends the loss episode
(the ACK covers its `recover` point), the row leaves fast recovery with cwnd
at ssthresh and `round_end` at SND.MAX. The ACK is a repair, so only its own
clause of `rowRepairHistory` is read. `hprevL`: the final row's previous loss
window (`adv_prev_loss_finish`). -/
theorem adv_cong_sync_full
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hf : c.congestion.recovery = .Fast)
    (hfull : FullAck c c' c'.send.una)
    (hcov : c.congestion.recover.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hprevL : rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨hdupE, hrecE, hlossE0, hrtoE0⟩ := adv_head_observers inc x m t optRtt optUrg
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hnew
  obtain ⟨f1, f2, f3, f4, f5, f6, -, -, -, -⟩ := hfull
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, o2, o3, -, -, o6, o7, o8, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, -, e3, e4, -⟩ := o8 ep hep
  -- the ACK covers `recover`: it repairs the episode
  have hrep : repairs inc.agreed (entries inc.log) x = true := by
    unfold repairs
    rw [hep]
    dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hnew, e1, huna',
      le32_ofNat_of_le (c.congestion.recover.val + 1) c'.send.una.val (by omega) (by omega)]
    rfl
  have hlossE : (lossEpisode inc.agreed ((entries inc.log ++ Entry.received x m ::
      headEs t optRtt optUrg) ++ [Entry.congestion t ⟨c'.congestion.cwnd.val,
        c'.congestion.ssthresh.val, c'.congestion.mss.val⟩])).1 = none := by
    rw [hlossE0]
    exact lossEpisode_after_repair inc.agreed _ x m hrep
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmss' : c'.congestion.mss = c.congestion.mss := f3
  have hget_old : ∀ {i : Nat} {e : Entry Msg},
      ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[i]? = some e →
      (∀ s n, e ≠ .sent s n) ∨ (i < tr.length ∧ tr[i]? = some e) := by
    intro i e hget
    by_cases hi : i < tr.length
    · right
      rw [List.append_assoc, List.getElem?_append_left hi] at hget
      exact ⟨hi, hget⟩
    · left
      rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
        tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) by simp] at hget
      rcases index_split (Nat.le_of_not_lt hi) with rfl | ⟨j, rfl⟩
      · rw [get_at_arrival] at hget
        obtain rfl := Option.some.inj hget.symm
        intro s n h; cases h
      · rw [get_after_arrival] at hget
        rcases hq3 _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          (intro s n h'; rw [h] at h'; cases h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hmss']; exact o2
  · rw [hagreed, hmss', hends]; exact o3
  · rw [hdupE, f4]; exact Iff.rfl
  · intro _; rw [hdupE, f4]; rfl
  · rw [hrecE, hlossE, f1]; simp
  · rw [hrecE]; intro h; cases h
  · rw [hlossE]; intro ep h; cases h
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [hrtoE0]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hproj : proj tr = inc.proto := rfl
    rw [hrpE, f2, hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some rp =>
        have hR := (o9.2 rp hr).1
        by_contra hlt
        have hlt' : c.congestion.recover.val + 1 < c'.send.una.val := by omega
        have hle32 : le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una = true := by
          have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR]
          exact le32_ofNat_of_le _ _ (by omega) (by omega)
        rw [hr] at hne
        simp only [hproj, hnew, hle32, Bool.and_self, ↓reduceIte] at hne
        exact hne rfl
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hrp'; cases hrp'
      | some rp =>
        rw [hr] at hrp'
        dsimp only at hrp'
        split at hrp'
        · cases hrp'
        · obtain rfl := Option.some.inj hrp'
          exact o9.2 rp hr
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · obtain ⟨-, avoid, -⟩ := o12
    refine ⟨hprevL, ?_, ?_⟩
    · -- the congestion-avoidance history: the end of recovery grows nothing counted
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      rcases hget_old hget with hns | ⟨hi', hget'⟩
      · exact absurd rfl (hns s n)
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      rw [htake] at hss
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (Or.inr (Or.inr hepS)) (Or.inr f5) avoid hi' hget' hss (by omega)
        (by rw [← hmax]; exact hy2) hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history: the ACK is the repair, and no send follows it
      refine rowRepairHistory_full (x := x) (m := m) (hs ++ [Entry.congestion t cv])
        (by rw [hent, htr]; simp) hagr
        hepS ?_ (fun _ => Nat.le_of_eq (by rw [f6]))
      intro e he
      rcases hq3 e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        (subst h; exact ⟨fun _ _ h' => (by cases h'), fun _ _ h' => (by cases h')⟩)

#print axioms adv_cong_sync_full

/-- The final row's previous loss window after a partial ACK in fast
recovery: the log keeps it (the episode runs on, RFC 6582 section 3.2 step
3), and so does the row; inside the episode SND.UNA may pass its end. -/
theorem adv_prev_loss_partial
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hf : c.congestion.recovery = .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (huna : c.send.una.val < c'.send.una.val)
    (hunarec : c'.send.una.val ≤ c.congestion.recover.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hstart : c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start)
    (hend : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end) :
    rowPreviousLoss c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  obtain ⟨-, -, hlossE0, -⟩ := adv_head_observers inc x m t optRtt optUrg cv hnew
  obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hm.cong_sync hft hestL
  have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases o6.mp hf with h | h
    · exact o7 h
    · exact h
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
  obtain ⟨e1, -, -, e4, -⟩ := o8 ep hep
  have hcov : le32 ep.recover
      (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = false := by
    rw [e1, show proj (entries inc.log) = inc.proto from rfl, huna']
    exact le32_ofNat_of_lt _ _ (by omega) (by omega)
  have hloss1 : lossEpisode inc.agreed (entries inc.log ++ [.received x m]) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
    dsimp only
    rw [hep]
    dsimp only
    simp only [hcov, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have prevL := o12.1
  unfold rowPreviousLoss at prevL ⊢
  rw [show entries (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t cv]))).log =
    (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t cv] by rw [procInc_entries]; simp]
  rw [show (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t cv]))).agreed = inc.agreed from rfl, hlossE0, hloss1]
  cases hw : (lossEpisode inc.agreed (entries inc.log)).2 with
  | none =>
    rw [hw] at prevL
    dsimp only at prevL ⊢
    rw [hend]; exact prevL
  | some w =>
    rw [hw] at prevL
    dsimp only at prevL ⊢
    obtain ⟨hne, hs, he, hlt, -, hes, hsu, heu⟩ := prevL
    rw [hstart, hend]
    refine ⟨hne, hs, he, hlt, fun h => ?_, hes, by omega, by omega⟩
    rw [hep] at h
    cases h

#print axioms adv_prev_loss_partial

end FastCongSync

section FastReaction

open TcpProtoSpec
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `rowAvoidanceHistory` across an advancing ACK in fast recovery, for a send
of the old log occupying a position `y` outstanding before the ACK: the
record `cv` is no congestion-avoidance growth (`caGrowth_head_episode`), so
the sum over the new log is the old one, with `round_end` read from the old
row. -/
theorem adv_avoid_old_fast (c : conn.Conn B E) (inc : Inc Msg) (cv : CongestionVars)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (avoid : rowAvoidanceHistory c inc)
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat}
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true)
    (hstay : ∀ k, i < k → k ≤ (entries inc.log).length →
      outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t cv]
    let caSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
             caGrowth inc.agreed (tr4.take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (c.congestion.round_end.val ≤ y → caSum = 0) ∧
      (y < c.congestion.round_end.val → caSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowAvoidanceHistory at avoid
  dsimp only at avoid
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have old := avoid i s n hi hget hss y hy1 hy2 hocc hstay
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcaG : caGrowth inc.agreed (tr ++ Entry.received x m :: hs) = false :=
    caGrowth_head_episode inc.agreed tr x m hs (headEs_react t optRtt optUrg) hep
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val c.congestion.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) (Or.inl ⟨rfl, ?_⟩)
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
    rfl
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcaG, Bool.false_eq_true, and_false, ↓reduceIte]

#print axioms adv_avoid_old_fast

/-- The congestion-avoidance budget of the record (the fourth clause of
`AdvReactionOk`, its first part) for the advancing ACK in fast recovery:
the record grows nothing in congestion avoidance (`adv_avoid_old_fast`). -/
theorem adv_record_ca_fast {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg cv := by
  unfold RecordCaClause
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi : i < tr.length := hij
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget : tr[i]? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi] at hgi; exact hgi
  have htakeI : tr3.take i = tr.take i := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [htakeI] at hss
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_old_fast c inc cv x m x.t optRtt optUrg pc hpc hep avoid hi hget hss
    h1 h2 hocc hstay
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc
    · exact Nat.le_refl _
    · dsimp only
      split_ifs with hp hq
      · exact Nat.le_refl _
      · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
      · exact Nat.zero_le _
      · exact Nat.zero_le _

#print axioms adv_record_ca_fast

end FastReaction
end TcpLayerTopDataGeneralGoAdvCongCc
