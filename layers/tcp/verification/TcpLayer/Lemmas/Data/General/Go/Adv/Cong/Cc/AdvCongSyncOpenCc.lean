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
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenRecord
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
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

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-- `advance_una_inner` without ECN-Echo, outside fast recovery, for either
controller: on either path (cold mask's `COLD_RX` set or not), the congestion
state `congestion.open_ack` gives for the octets acknowledged, SND.UNA before
the ACK and SND.MAX, or CUBIC's (`CubicShape`), and the cold send state's loss
fields as `LossKeep` has them. With a sound `COLD_RX` bit a previous loss
window takes the cold path. The octets acknowledged are the text from
max(SND.UNA, ISS + 1) up to the ACK (`acked`: neither the SYN at ISS nor the FIN
is text), so at most SEG.ACK - max(SND.UNA, ISS + 1), and an ACK that acknowledges no
octet keeps cwnd (RFC 5681 section 3.1). CUBIC takes the cold path (it sets
`COLD_RX`), and the row's congestion and CUBIC state are its new ACK's. -/
theorem advance_una_inner_cc {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps false = ok d)
    (hmss : x.congestion.mss.val ≤ 65535) (hnf : x.congestion.recovery ≠ .Fast)
    (hrx : coldRx x = true → (x.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) :
    ∃ bytes pass r cg, (congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max pass r) bytes x.send.una x.send.max = ok cg ∨
        (x.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked x.congestion ack x.send.max pass r) cg)) ∧
      d.congestion = cg ∧ LossKeep x d ack x.send.max ∧ d.ecn = x.ecn ∧
      bytes.val ≤ ack.val - max x.send.una.val (x.send.iss.val + 1) ∧
      (bytes = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ d.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall (TcpEffect.hyAcked x.congestion ack x.send.max pass r) x.cc.cubic bytes cg d.cc.cubic) ∧
      (x.settings.algorithm = .Reno → d.cc.cubic = x.cc.cubic) ∧
      (∀ at' : U64, x.send.fin = .Sent at' →
        bytes.val ≤ at'.val - max x.send.una.val (x.send.iss.val + 1)) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, hfa, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨ts, hts, h⟩ := bind_ok_inv h
  obtain ⟨te, hte, h⟩ := bind_ok_inv h
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  have hbytes : acked.val ≤ ack.val - max x.send.una.val (x.send.iss.val + 1) := by
    have e := UScalar.add_equiv x.incarnation.send.iss 1#u64
    rw [hi] at e
    simp only [Result.match.ok] at e
    have hiv : i.val = x.incarnation.send.iss.val + (1#u64 : U64).val := e.2.1
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hts' := TcpEffect.max64_val hts
    have hte' := TcpEffect.min64_val hte
    have hac := TcpLayerScoreboard.sub0_val hacked
    show acked.val ≤ ack.val - max x.incarnation.send.una.val (x.incarnation.send.iss.val + 1)
    omega
  have hbytesFin : ∀ at' : U64, x.send.fin = .Sent at' →
      acked.val ≤ at'.val - max x.send.una.val (x.send.iss.val + 1) := by
    intro at' hs
    have hs' : x.incarnation.send.fin = .Sent at' := hs
    rw [hs'] at hfa
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfa
    have hfa' : fa = at' := hfa.2.symm
    subst hfa'
    have e := UScalar.add_equiv x.incarnation.send.iss 1#u64
    rw [hi] at e
    simp only [Result.match.ok] at e
    have hiv : i.val = x.incarnation.send.iss.val + (1#u64 : U64).val := e.2.1
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hts' := TcpEffect.max64_val hts
    have hte' := TcpEffect.min64_val hte
    have hac := TcpLayerScoreboard.sub0_val hacked
    show acked.val ≤ fa.val - max x.incarnation.send.una.val (x.incarnation.send.iss.val + 1)
    omega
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
      have e2 := left_handshake_edge_cubic hy
      exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, e2⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ∃ pass r cg, (congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max pass r) acked x.send.una x.send.max = ok cg ∨
        (x.settings.algorithm = .Cubic ∧ CubicShape (TcpEffect.hyAcked x.congestion ack x.send.max pass r) cg)) ∧
      x1.congestion = cg ∧ LossKeep x x1 ack x.send.max ∧ x1.ecn = x.ecn ∧
      (acked = 0#u64 → cg.cwnd = x.congestion.cwnd ∧ x1.cc.cubic = x.cc.cubic) ∧
      (x.settings.algorithm = .Cubic → CubicCall (TcpEffect.hyAcked x.congestion ack x.send.max pass r) x.cc.cubic acked cg x1.cc.cubic) ∧
      (x.settings.algorithm = .Reno → x1.cc.cubic = x.cc.cubic) := by
    split at hx1
    · obtain ⟨pass, r, cg, hcg, hc, hk, he, hz, hcall, hreno⟩ := advance_una_cold_cc hx1
        (by rw [hy1.1.1]; exact hmss) (by rw [hy1.1.1]; exact hnf)
      rw [hy1.1.1, hy1.2.2.1, hy1.2.1] at hcg
      rw [hy1.2.2.1] at hk
      rw [hy1.1.1, hy1.2.2.2.2] at hz
      rw [hy1.1.1, hy1.2.2.1, hy1.2.2.2.2, hy1.2.1] at hcall
      exact ⟨pass, r, cg, hcg, hc, LossKeep.cold_left (ColdKeep.of_eq hy1.1.2.1) hk, he.trans hy1.1.2.2.1,
        hz, hcall, fun reno => by simpa only [hy1.2.2.2.2] using hreno (by rw [hy1.2.1]; exact reno)⟩
    · rename_i hcond
      have m18 : conn.COLD_RX.val ||| conn.COLD_LIMITED.val = 18 := by
        rewrite [conn.COLD_RX_eq, conn.COLD_LIMITED_eq]
        decide
      have hz : y.cold_mask.val &&& 18 = 0 := by
        simpa [m18] using hcond
      rw [hy1.2.2.2.1] at hz
      have hple := (quiet_of_mask_clear hrx hz).1
      have hreno := (quiet_of_mask_clear hrx hz).2.2
      obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      obtain ⟨⟨pass, r, sampledCong⟩, sampledCold, sampledEcn, -, -, sampledSend⟩ :=
        sample_from_ack_cc hx2
      have cong : x2.congestion = TcpEffect.hyAcked x.congestion ack x.send.max pass r := by
        rw [sampledCong, hy1.1.1, hy1.2.2.1]
      obtain ⟨⟨r1, b⟩, hr, hx1⟩ := bind_ok_inv hx1
      have hrec2 : x2.congestion.recovery = x.congestion.recovery :=
        (congrArg congestion.Congestion.recovery cong).trans
          (hyAcked_recovery x.congestion ack x.send.max pass r)
      have hb : b = false ∧ r1 = x2.congestion.recovery := by
        revert hr
        cases hk : x2.congestion.recovery <;> intro hr
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
        · rw [hrec2] at hk; exact absurd hk hnf
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
      obtain ⟨rfl, rfl⟩ := hb
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hx1
      obtain ⟨cg, hcg, hx1⟩ := bind_ok_inv hx1
      rw [← ok_inj hx1]
      have hopen : congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max pass r) acked x.send.una x.send.max = ok cg := by
        change congestion.open_ack x2.congestion acked x.send.una x2.send.max = ok cg at hcg
        rw [cong, sampledSend, hy1.2.2.1] at hcg
        exact hcg
      refine ⟨pass, r, cg, Or.inl hopen, rfl, LossKeep.of_cold (ColdKeep.of_eq ?_) hple,
        sampledEcn.trans hy1.1.2.2.1, fun hz => ?_, fun hcub => ?_,
        fun _ => congrArg (·.cubic) ((sample_from_ack_cubic hx2).trans hy1.2.2.2.2)⟩
      · show x2.send_cold = x.send_cold
        rw [sampledCold, hy1.1.2.1]
      · subst hz
        exact ⟨(open_ack_zero_cwnd hopen).trans (hyAcked_cwnd x.congestion ack x.send.max pass r),
          congrArg (·.cubic) ((sample_from_ack_cubic hx2).trans hy1.2.2.2.2)⟩
      · rw [hreno] at hcub
        cases hcub
  obtain ⟨pass, r, cg, hcg, hc1, hk1, he1, hz1, hcall1, reno1⟩ := h1
  refine ⟨acked, pass, r, cg, hcg, ?_⟩
  let frame := fun row : conn.Conn B E =>
    row.congestion = x1.congestion ∧ ColdKeep x1 row ∧ row.ecn = x1.ecn ∧ row.cc = x1.cc
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : frame before) : frame after := by
    have timer := set_retransmit_cc run
    exact ⟨timer.1.trans prior.1, prior.2.1.trans (ColdKeep.of_eq timer.2.1),
      timer.2.2.1.trans prior.2.2.1, (set_retransmit_cubic run).trans prior.2.2.2⟩
  have hfin : frame d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : frame after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨hfin.1.trans hc1, LossKeep.cold_right hk1 hfin.2.1, hfin.2.2.1.trans he1, hbytes, (fun empty => by rw [hfin.2.2.2]; exact hz1 empty),
    (fun hcub => by rw [hfin.2.2.2]; exact hcall1 hcub),
    fun hreno => by rw [hfin.2.2.2]; exact reno1 hreno, hbytesFin⟩

#print axioms advance_una_inner_cc

end Inner

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep get_at_arrival get_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery, whose congestion record grows nothing counted: SMSS and `recover`
kept, the duplicate count cleared, the final row outside fast recovery,
ssthresh not raised, cwnd not raised unless by CUBIC (whose growth `cubicOn`
does not count), and `round_end` kept or moved to SND.MAX, given the final
row's previous loss window (`adv_prev_loss`). CUBIC's new ACK and an ACK
whose ECN-Echo holds or cuts cwnd (RFC 3168 section 6.1.2) are such
records. -/
theorem adv_cong_sync_quiet
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hms' : c'.congestion.mss = c.congestion.mss)
    (hdup' : c'.congestion.duplicate_acks = 0#u64)
    (hrecover' : c'.congestion.recover = c.congestion.recover)
    (hq : c'.congestion.recovery ≠ .Fast)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : cubicOn (entries inc.log) = true ∨ c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (huna : c.send.una.val < c'.send.una.val)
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
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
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
  have hneu : ∀ e ∈ hs ++ [Entry.congestion t cv], Neutral e :=
    fun e he => (hq3 e he).neutral
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  have htr' : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) := by simp
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, o2, o3, -, -, o6, -, -, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed tr = true ∨
      (lossEpisode inc.agreed tr).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hep : (lossEpisode inc.agreed tr).1 = none := by
    cases h : (lossEpisode inc.agreed tr).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  obtain ⟨-, avoid, rep⟩ := o12
  -- the log observers after the receive and its reaction
  have hdupE : dupAcks inc.agreed ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) =
      0 := by
    rw [htr', dupAcks_append_neutral _ _ _ hneu, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj,
      hnew]
    rfl
  have hlossE : (lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv])).1 = none := by
    rw [htr', lossEpisode_append_neutral _ _ _ hneu]
    exact lossEpisode_fst_snoc_received_none _ _ _ _ hep
  have hrecE : inRecovery inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = false := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion,
      show tr ++ Entry.received x m :: hs = (tr ++ [Entry.received x m]) ++ hs by simp,
      hhs, inRecovery_append_headEs _ _ _ (headEs_quiet3 t optRtt optUrg),
      TcpLayerTopDataProcSnd.inRecovery_snoc_rx, hproj, hnew]
    have oldAck : isDuplicateAck inc.agreed inc.proto x = false := by
      cases duplicate : isDuplicateAck inc.agreed inc.proto x
      · rfl
      · rw [acksNew_false_of_duplicate duplicate] at hnew
        cases hnew
    have frame (base : List (Entry Msg)) (rs : List (Entry Msg))
        (reacts : ∀ e ∈ rs, e.isReaction = true) :
        fastRetransmitRecord inc.agreed (base ++ rs) = fastRetransmitRecord inc.agreed base := by
      induction rs generalizing base with
      | nil => rw [List.append_nil]
      | cons entry rest ih =>
        rw [show base ++ entry :: rest = (base ++ [entry]) ++ rest by simp,
          ih (base ++ [entry]) (fun e member => reacts e (List.mem_cons_of_mem _ member)),
          fastRetransmitRecord_snoc_reaction inc.agreed base entry (reacts entry List.mem_cons_self)]
    rw [frame _ _ (headEs_react t optRtt optUrg), fastRetransmitRecord_snoc_received]
    simp [entersFastRecovery, hproj, oldAck]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hms']; exact o2
  · rw [hagreed, hms', hends]; exact o3
  · rw [hdupE, hdup']; exact Iff.rfl
  · intro _; rw [hdupE, hdup']; rfl
  · rw [hrecE, hlossE]; simp [hq]
  · rw [hrecE]; intro h; cases h
  · rw [hlossE]; intro ep h; cases h
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [htr', rtoRecoveryPoint_append_neutral _ _ _ hneu]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hrpE, hrecover', hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some rp =>
        have hR := (o9.2 rp hr).1
        have hge : c.send.una.val ≤ c.congestion.recover.val + 1 := o9.1 (by rw [hr]; simp)
        by_contra hlt
        have hlt' : c.congestion.recover.val + 1 < c'.send.una.val := by omega
        have hle32 : le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una = true := by
          have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR, TcpLayerArrive.le32_nat]
          simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
          have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
          rw [h32]
          have hd : c'.send.una.val - (c.congestion.recover.val + 1) < 2147483648 := by omega
          have hv : c'.send.una.val = (c.congestion.recover.val + 1) +
              (c'.send.una.val - (c.congestion.recover.val + 1)) := by omega
          have hu := Nat.mod_lt (c.congestion.recover.val + 1) (show 0 < 4294967296 by decide)
          have hm : c'.send.una.val % 4294967296 =
              ((c.congestion.recover.val + 1) % 4294967296 +
                (c'.send.una.val - (c.congestion.recover.val + 1))) % 4294967296 := by
            conv_lhs => rw [hv]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show c'.send.una.val -
              (c.congestion.recover.val + 1) < 4294967296 by omega)]
          omega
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
  · refine ⟨?_, ?_, ?_⟩
    · exact hprevL
    · -- the congestion-avoidance history
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      -- the segment is one of the old log's sends
      have hi' : i < tr.length := by
        by_contra hge
        have hge' : tr.length ≤ i := by omega
        by_cases hlast : i = (tr ++ Entry.received x m :: hs).length
        · rw [hlast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
          cases hget
        have hi0 : i < (tr ++ Entry.received x m :: hs).length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        rw [List.getElem?_append_left hi0] at hget
        rcases index_split hge' with rfl | ⟨j, rfl⟩
        · rw [get_at_arrival] at hget; cases hget
        · rw [get_after_arrival] at hget
          rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? hget)).1 with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      have hget' : tr[i]? = some (.sent s n) := by
        rw [List.append_assoc, List.getElem?_append_left hi'] at hget; exact hget
      rw [htake] at hss
      have hcy : c.send.una.val ≤ y := by omega
      have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
      exact adv_avoid_quiet c inc c'.congestion x m t optRtt optUrg pc hpc hpcw
        (hcw.imp_right Or.inl) hre
        avoid hi' hget' hss hcy hcy2 hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history
      exact adv_repair_quiet c c' inc x m t optRtt optUrg pc hpc hpcw hss hcw hre rep hep
        (Nat.le_of_lt huna) hmax hnotw

#print axioms adv_cong_sync_quiet

/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery with Reno, given the final row's previous loss window
(`adv_prev_loss`). The congestion state is what `congestion.open_ack` left
of the old row's (`hopen`), the cold send state's loss fields are kept,
SND.UNA moved up, SND.MAX, the agreement and the ends are kept, and the window
heard is this segment's. The post-RTO recovery point is the row's
`recover + 1` (`cong_sync`), so the ACK clears it exactly when SND.UNA passes
`recover` (RFC 6675 section 5.1). -/
theorem adv_cong_sync_open_prev
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val)
    (huna : c.send.una.val < c'.send.una.val)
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
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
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
  have hneu : ∀ e ∈ hs ++ [Entry.congestion t cv], Neutral e :=
    fun e he => (hq3 e he).neutral
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  rw [hent, hproto, hagr]
  have hproj : proj tr = inc.proto := rfl
  have htr' : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) := by simp
  -- the old row's field
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, -, -, o6, -, -, o9, -, -, o12⟩ :=
    hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed tr = true ∨
      (lossEpisode inc.agreed tr).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hrec : inRecovery inc.agreed tr = false := by
    cases h : inRecovery inc.agreed tr
    · rfl
    · exact absurd (Or.inl h) hnot
  have hep : (lossEpisode inc.agreed tr).1 = none := by
    cases h : (lossEpisode inc.agreed tr).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  obtain ⟨-, avoid, rep⟩ := o12
  have hopen0 := hopen
  obtain ⟨heq, -, hcwge, hgrow, hround⟩ := hopen
  have hms' : c'.congestion.mss = c.congestion.mss := by rw [heq]
  have hdup' : c'.congestion.duplicate_acks = 0#u64 := by rw [heq]
  have hrecov' : c'.congestion.recovery = .None := by rw [heq]
  have hrecover' : c'.congestion.recover = c.congestion.recover := by rw [heq]
  -- the log observers after the receive and its reaction
  have hdupE : dupAcks inc.agreed ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) =
      0 := by
    rw [htr', dupAcks_append_neutral _ _ _ hneu, TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj,
      hnew]
    rfl
  have hlossE : (lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv])).1 = none := by
    rw [htr', lossEpisode_append_neutral _ _ _ hneu]
    exact lossEpisode_fst_snoc_received_none _ _ _ _ hep
  have hrecE : inRecovery inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = false := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion,
      show tr ++ Entry.received x m :: hs = (tr ++ [Entry.received x m]) ++ hs by simp,
      hhs, inRecovery_append_headEs _ _ _ (headEs_quiet3 t optRtt optUrg),
      TcpLayerTopDataProcSnd.inRecovery_snoc_rx, hproj, hnew]
    have oldAck : isDuplicateAck inc.agreed inc.proto x = false := by
      cases duplicate : isDuplicateAck inc.agreed inc.proto x
      · rfl
      · rw [acksNew_false_of_duplicate duplicate] at hnew
        cases hnew
    have frame (base : List (Entry Msg)) (rs : List (Entry Msg))
        (reacts : ∀ e ∈ rs, e.isReaction = true) :
        fastRetransmitRecord inc.agreed (base ++ rs) = fastRetransmitRecord inc.agreed base := by
      induction rs generalizing base with
      | nil => rw [List.append_nil]
      | cons entry rest ih =>
        rw [show base ++ entry :: rest = (base ++ [entry]) ++ rest by simp,
          ih (base ++ [entry]) (fun e member => reacts e (List.mem_cons_of_mem _ member)),
          fastRetransmitRecord_snoc_reaction inc.agreed base entry (reacts entry List.mem_cons_self)]
    rw [frame _ _ (headEs_react t optRtt optUrg), fastRetransmitRecord_snoc_received]
    simp [entersFastRecovery, hproj, oldAck]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · rw [hagreed, hms']; exact o2
  · rw [hagreed, hms', hends]; exact o3
  · rw [hdupE, hdup']; exact Iff.rfl
  · intro _; rw [hdupE, hdup']; rfl
  · rw [hrecov', hrecE, hlossE]; simp
  · rw [hrecE]; intro h; cases h
  · rw [hlossE]; intro ep h; cases h
  · -- the post-RTO recovery point
    have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
        [Entry.congestion t cv]) = (match rtoRecoveryPoint inc.agreed tr with
        | none => none
        | some rp => if (acksNew inc.agreed (proj tr) x &&
            le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una) = true
            then none else rtoRecoveryPoint inc.agreed tr) := by
      rw [htr', rtoRecoveryPoint_append_neutral _ _ _ hneu]
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hrpE, hrecover', hmax]
    refine ⟨fun hne => ?_, fun rp' hrp' => ?_⟩
    · cases hr : rtoRecoveryPoint inc.agreed tr with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some rp =>
        have hR := (o9.2 rp hr).1
        have hge : c.send.una.val ≤ c.congestion.recover.val + 1 := o9.1 (by rw [hr]; simp)
        by_contra hlt
        have hlt' : c.congestion.recover.val + 1 < c'.send.una.val := by omega
        have hle32 : le32 rp (sndState inc.agreed (proj (tr ++ [.received x m]))).una = true := by
          have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR, TcpLayerArrive.le32_nat]
          simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
          have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
          rw [h32]
          have hd : c'.send.una.val - (c.congestion.recover.val + 1) < 2147483648 := by omega
          have hv : c'.send.una.val = (c.congestion.recover.val + 1) +
              (c'.send.una.val - (c.congestion.recover.val + 1)) := by omega
          have hu := Nat.mod_lt (c.congestion.recover.val + 1) (show 0 < 4294967296 by decide)
          have hm : c'.send.una.val % 4294967296 =
              ((c.congestion.recover.val + 1) % 4294967296 +
                (c'.send.una.val - (c.congestion.recover.val + 1))) % 4294967296 := by
            conv_lhs => rw [hv]
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show c'.send.una.val -
              (c.congestion.recover.val + 1) < 4294967296 by omega)]
          omega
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
  · refine ⟨?_, ?_, ?_⟩
    · exact hprevL
    · -- the congestion-avoidance history
      unfold rowAvoidanceHistory at avoid ⊢
      rw [hagr, hent]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
        simp only [List.length_append, List.length_cons]; omega
      -- the segment is one of the old log's sends
      have hi' : i < tr.length := by
        by_contra hge
        have hge' : tr.length ≤ i := by omega
        by_cases hlast : i = (tr ++ Entry.received x m :: hs).length
        · rw [hlast, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
          cases hget
        have hi0 : i < (tr ++ Entry.received x m :: hs).length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        rw [List.getElem?_append_left hi0] at hget
        rcases index_split hge' with rfl | ⟨j, rfl⟩
        · rw [get_at_arrival] at hget; cases hget
        · rw [get_after_arrival] at hget
          rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? hget)).1 with
            ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      have htake : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take i =
          tr.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi')]
      have hget' : tr[i]? = some (.sent s n) := by
        rw [List.append_assoc, List.getElem?_append_left hi'] at hget; exact hget
      rw [htake] at hss
      have hcy : c.send.una.val ≤ y := by omega
      have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
      exact adv_avoid_old c inc c'.congestion x m t optRtt optUrg pc hpc hpcw hpss hopen0.toShape
        avoid hi' hget' hss hcy hcy2 hocc (stay_of_prefix (by simp [htr]) hstay)
    · -- the repair history
      exact adv_repair_open c c' inc x m t optRtt optUrg pc hpc hpcw hopen0 rep hep
        (Nat.le_of_lt huna) hmax hnotw

#print axioms adv_cong_sync_open_prev

/-- `cong_sync` of the processed row after an advancing ACK outside fast
recovery, for either controller: as `adv_cong_sync_open_prev`, with the
congestion state `congestion.open_ack`'s or CUBIC's new ACK's (`CcAck`), the
final row outside fast recovery, and the cold send state's loss fields as
`LossKeep` has them. -/
theorem adv_cong_sync_open_cc
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val)
    (hq : c'.congestion.recovery ≠ .Fast)
    (huna : c.send.una.val < c'.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hle' : c'.send.una.val ≤ c.send.max.val)
    (hmax : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hloss : LossKeep c c' c'.send.una c.send.max)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  have hprevL := adv_prev_loss_proc (l := l) (nm := nm) (m := m) (t := t) (optRtt := optRtt)
    (optUrg := optUrg)
    (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
    hm hft hestL hnf hnew hnxt huna hle' huna' hflight hloss
  rcases hcc with hopen | ⟨halg, hshape⟩
  · exact adv_cong_sync_open_prev hm hft hestL hact hack hnew hnf hopen huna huna' hle' hmax
      hagreed hends hprevL hwin hlast hflight hnotw
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hm.settings_sync.2.1
    rw [halg] at h
    exact h
  exact adv_cong_sync_quiet hm hft hestL hact hack hnew hnf hshape.mss
    (by rw [hshape.1]) (by rw [hshape.1]) hq hshape.2.1 (Or.inl hcub)
    (Or.inl (by rw [hshape.1])) huna huna' hle' hmax hagreed hends hprevL hwin hlast hflight hnotw

#print axioms adv_cong_sync_open_cc

end CongSync
end TcpLayerTopDataGeneralGoAdvCongCc
