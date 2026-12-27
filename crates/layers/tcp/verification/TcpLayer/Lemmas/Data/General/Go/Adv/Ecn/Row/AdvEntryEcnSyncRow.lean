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
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Frame.ButKarn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvEcnRow

open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3)
open TcpLayerTopDataProcBurst (optCwnd optEntry)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- What the log after the segment `x` says of ECN holds of the row after it: ECN is on once an ECT
mark was sent, and when both sides' SYNs agreed on it (RFC 3168 section 6.1.1). -/
structure EcnAgreed (row : conn.Conn Bf Rn) (before : List Event) (x : Rx) : Prop where
  ect : ectEver before = true → row.agreed.ecn = .On
  mark : ecnMayMark (before ++ [.received x]) = true → row.agreed.ecn = .On
  required : ecnRequired (before ++ [.received x]) = true →
    (peerSyn (before ++ [.received x])).isSome = true → row.agreed.ecn = .On

/-- A segment without SYN leaves the ECN agreement as it was. -/
theorem EcnAgreed.of_no_syn {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (live : HasFourTuple c.state) (noSyn : x.seg.header.flags.syn = false)
    (kept : c'.agreed = c.agreed) : EcnAgreed c' inc.proto x := by
  obtain ⟨ect, mark, required, -⟩ := hm.ecn_sync live
  rw [← kept] at ect mark required
  refine ⟨ect, ?_, ?_⟩
  · rwa [TcpLayerTopDataGeneralGoSameAckFields.ecnMayMark_snoc_nonsyn _ _ noSyn]
  · rwa [TcpLayerTopDataGeneralGoSameAckFields.ecnRequired_snoc_nonsyn _ _ noSyn,
      TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ noSyn]

/-- `RowMatchesInc.ecn_sync` of the processed row after an ACK that moves
SND.UNA, for the record's new log `inc.log ++ .received x m :: (es0 ++
optCwnd red t0)`: `es0` the receive's RTT sample, urgent report and congestion
record, `red` whether the run starts to owe CWR anew (a window reduction on
ECN-Echo, RFC 3168 section 6.1.2). From row facts:

* `hece`: the receive tail's CE and `<CWR>` steps on `ece_owed`;
* `hcase`: no new reduction, with `cwr_owed` and `reduced_until` kept, or a
  new one, recorded as `cwndReduced` answering the ECN-Echo
  (`congestionSignal`), with CWR owed and `reduced_until` at SND.MAX;
* the old row's reduction window comes from its `ecn_sync`;
* `hhold`, `hmono`: the RFC 3168 hold is kept, and it ends no earlier;
* `hfloor`, `hrto'`: on an ECN-Echo at one segment of window outside the
  reduction window, the hold on, and the timer and the end of the hold at least the processed row's
  RTO after the ACK, which is at least the RTO the new log gives;
* `hiss`, `hsyn'`, `hcut`, `hnoNew`: for the reduction marker (clause 11),
  ISS kept, the processed row not in SYN-SENT, a new reduction's data end at
  least ISS + 1, and without a new reduction the receive's own entries keep
  the log's last reduction (`adv_noNew_of_row`). -/
theorem adv_ecn_sync_row {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es0 : List (Entry Msg)} {red : Bool} {t0 : Nat}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hntw : c.state ≠ .TimeWait)
    (before : established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none)
    (hact : x.d.action = .process)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hxt : x.t = c.now.val)
    (hes0 : ∀ e ∈ es0, AdvQuiet e)
    (hagr : c'.agreed.ecn = .On → c.agreed.ecn = .On) (agreed : EcnAgreed c' inc.proto x)
    (huna : c.send.una.val ≤ c'.send.una.val)
    (hspan : c'.send.una.val - c.send.una.val < 2147483648)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin)
    (sent : c.send.iss.val < c.send.max.val)
    (hece : c'.agreed.ecn = .On → c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hcase : (red = false ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (red = true ∧ c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hmono : c'.state ≠ .TimeWait → HoldLater c c')
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd red t0))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hfloor : c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.ecn.hold_end.val : Rat))
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hcut : red = true → c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val)
    (hnoNew : red = false →
      lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ es0) =
        lastReductionOffset inc.agreed (entries inc.log)) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))) := by
  dsimp only [Fld.holds]
  intro _
  have hrsR := adv_entries_react hes0 red t0
  have hrsI := adv_entries_isReaction hes0 red t0
  have hent : entries (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).log =
      entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd red t0) := procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).proto =
      inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0) :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m _
  have hagrI : (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).agreed =
      inc.agreed := rfl
  have hproj : proj (entries inc.log) = inc.proto := rfl
  have hprojRs : proj (es0 ++ optCwnd red t0) = proj (optCwnd red t0 : List (Entry Msg)) := by
    rw [TcpLayerTopDataRfc.proj_append, advQuiet_proj hes0, List.nil_append]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o9, hE, hru, hM⟩ := hm.ecn_sync hft
  have hRW := adv_reduction_window_row (t0 := t0) hU huna' hes0 huna hspan hmax hfin hcase hE
  have hMark := adv_reduction_marker_row (t0 := t0) hes0 hagr hsyn' hiss hmax hfin hcase hcut
    (fun hr _ hset hold => absurd ((hnoNew hr).symm.trans hset) hold)
    hM
  unfold ReductionMarker at hMark
  unfold ReductionWindow at hRW
  have dataEnd := TcpLayerTier1.eceDataEnd_congr hfin hmax
  rw [hent, hproto, hagrI, dataEnd] at hRW
  rw [hent, hagrI, dataEnd] at hMark
  rw [hent, hproto, hagrI, dataEnd]
  have hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly (proj (es0 ++ optCwnd red t0)) :=
    TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hrsR
  -- the protocol observers
  have eEct : ectEver (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) =
      ectEver inc.proto := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list ectEver
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ectEver_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
  have eMay : ecnMayMark (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) =
      ecnMayMark (inc.proto ++ [.received x]) := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list ecnMayMark
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw true t p) _ _ hws]
  have eReq : ecnRequired (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) =
      ecnRequired (inc.proto ++ [.received x]) := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list ecnRequired
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnRequired_cw true t p) _ _ hws]
  have ePs : peerSyn (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) =
      peerSyn (inc.proto ++ [.received x]) := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list peerSyn
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.peerSyn_cw true t p) _ _ hws]
  have eEce : eceOn (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) =
      (if x.d.ceHonored then true
       else if x.seg.header.flags.cwr && x.d.action == .process then false
       else eceOn inc.proto) := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list eceOn
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.eceOn_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
  have eCwr : (red = false → cwrPending inc.agreed
        (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) =
        cwrPending inc.agreed inc.proto) ∧
      (red = true → cwrPending inc.agreed
        (inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0)) = true) := by
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · subst h0
      rw [hprojRs, show proj (optCwnd false t0 : List (Entry Msg)) = [] from rfl, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]
    · subst h1
      rw [hprojRs, show proj (optCwnd true t0 : List (Entry Msg)) = [.cwndReduced t0] from rfl,
        TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_cwndReduced]
  refine ⟨by rw [eEct]; exact agreed.ect, by rw [eMay]; exact agreed.mark,
    by rw [eReq, ePs]; exact agreed.required, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hMark⟩
  · -- ECN-Echo owed (RFC 3168 section 6.1.3)
    intro on
    have on := on.resolve_right hsyn'
    rw [eEce, hece on, hact]
    by_cases hce : x.d.ceHonored = true
    · simp [hce]
    · simp only [hce, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true]
      cases hcwr : x.seg.header.flags.cwr
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact o4 (.inl (hagr on))
      · cases hon : ecnOn c
        · have hoff' : c.agreed.ecn = .Off := by
            unfold ecnOn at hon
            cases h : c.agreed.ecn with
            | Off => rfl
            | On => rw [h] at hon; cases hon
          simp [hoff hoff']
        · simp
  · -- CWR owed
    intro hp
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨-, hc1, -, -⟩
    · rw [hc1]; rw [eCwr.1 h0] at hp; exact o5 hp
    · exact hc1
  · intro hc hev
    rw [eEct] at hev
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨h1, -, -, -⟩
    · rw [eCwr.1 h0]; rw [hc1] at hc; exact o6 hc hev
    · exact eCwr.2 h1
  · -- the reduction window (RFC 3168 section 6.1.2)
    intro hg
    rcases hcase with ⟨h0, -, hc2⟩ | ⟨h1, -, -, hsig⟩
    · subst h0
      rw [hc2] at hg
      have hg0 : c.send.una.val < c.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val :=
        hg.imp (fun h => Nat.lt_of_le_of_lt huna h) id
      obtain ⟨off, hlro, h1, h2⟩ := hE hg0
      rw [show entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd false t0) =
        (entries inc.log ++ [Entry.received x m]) ++ es0 by simp]
      apply reducedThisWindow_append_quiet3 _ _ _ (fun e he => (hes0 e he).quiet3)
      apply reducedThisWindow_snoc_rx_adv _ _ _ _ off (c'.send.una.val - c.send.una.val) hlro
      · rw [hproj]; exact acked_snoc_rx_le _ _ _ _ _ hU huna' huna hspan
      · rcases hg with hg | hg
        · rcases h1 (Nat.lt_of_le_of_lt huna hg) with hs | ha
          · exact Or.inr hs
          · exact Or.inl (Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left (Nat.sub_lt_sub_right huna hg) _) ha)
        · exact Or.inr (h2 hg)
    · subst h1
      rw [show entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd true t0) =
        (entries inc.log ++ Entry.received x m :: es0) ++ [Entry.wire (.cwndReduced t0)] by
          simp [optCwnd]]
      exact TcpLayerTopDataGeneralGoSameAckFields.reducedThisWindow_snoc_cut _ _ _
        (Or.inl ⟨⟨t0, rfl⟩, hsig⟩)
  · -- the RFC 3168 hold at one segment of window
    intro notTimeWait i y my hi hpr hecey hmay hred cv hcv hcw hnote
    by_cases hlt : i < (entries inc.log).length
    · have hi' : (entries inc.log)[i]? = some (.received y my) := by
        rw [List.getElem?_append_left hlt] at hi; exact hi
      have htake : (entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd red t0)).take i =
          (entries inc.log).take i :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [htake] at hmay hred hcv
      rw [TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ rfl hlt]
      obtain ⟨h1, h2, h3⟩ := o9 hntw i y my hi' hpr hecey hmay hred cv hcv hcw
        (fun j hij hjlt e' hj => hnote j hij
          (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hjlt (Nat.le_add_right _ _)) e'
          (by rw [List.getElem?_append_left hjlt]; exact hj))
      exact ⟨hhold h1, (hmono notTimeWait).deadline h1 h2 h3⟩
    · have hge : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        injection hi with hi
        injection hi with hxy hmy
        subst hxy hmy
        have htake : (entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd red t0)).take
            (entries inc.log).length = entries inc.log := List.take_left' rfl
        rw [htake] at hmay hred hcv
        rw [hproj] at hmay
        have hon : c.agreed.ecn = .On := o2 hmay
        have hng : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
          intro g; rw [o7 g] at hred; cases hred
        obtain ⟨hcw0, hsm0⟩ := adv_ecn_prior_window hm hft before cv hcv
        have hfl : c.congestion.cwnd.val ≤ c.congestion.mss.val := by omega
        have hestC : established inc.agreed inc.proto = true :=
          before.elim id (fun h => by rw [h] at hcv; cases hcv)
        have hng' : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c := fun g => g.elim (fun e => by
            have hss := hm.snd_sync hft sent
            unfold established at hestC
            rw [hss.2.2.2.1] at hestC
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hestC
            omega) hng
        obtain ⟨hh, hr, hrEnd⟩ := hfloor notTimeWait hecey hon hng' hfl
        refine ⟨hh, ?_⟩
        rw [rtoAtReaction_head_react _ _ _ _ _ hrsI, hxt]
        have floor := min_le_min_right (seq.FAR.val : Rat)
          (add_le_add (le_refl (c.now.val : Rat)) hrto')
        exact ⟨floor.trans hr, floor.trans hrEnd⟩
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 1 + j :=
          ⟨i - (entries inc.log).length - 1, by omega⟩
        rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hi
        have hr := hrsI _ (List.mem_of_getElem? hi)
        simp [Entry.isReaction] at hr
  · -- the reduction window's offsets (RFC 3168 section 6.1.2)
    exact hRW
  · -- The old flight and the new marker fit inside the reduction ceiling.
    have fromMax : c.send.max.val ≤ TcpLayerTier1.ecnReductionCeiling c'.send := by
      rw [← hmax]
      exact Nat.le_max_left _ _
    rw [TcpLayerTier1.ecnReductionCeiling_eq_max sent] at hru
    rcases hcase with ⟨-, -, hc2⟩ | ⟨-, -, hc2, -⟩
    · rw [hc2]; exact hru.trans fromMax
    · rw [hc2]; exact (TcpLayerTier1.eceDataEnd_le_max c.send).trans fromMax

#print axioms adv_ecn_sync_row

/-- `RowMatchesInc.ecn_sync` of the processed row after an ACK that moves
SND.UNA and enters SACK loss recovery (RFC 6675 section 5), for the record's
new log `inc.log ++ .received x m :: (es0 ++ .lossDetected t0 lost ::
.congestion t0 cv0 :: optCwnd red t0)`: `es0` the receive's RTT sample and
urgent report, `red` whether the reaction records the window reduction
(`cwndReduced`: on an ECN-Echo cut, or the SACK entry's own marker with ECN on,
`reduced_until` at the cut's data end or at SND.MAX). As
`adv_ecn_sync_row`, except that the loss detection is itself a reduction at
the data sent so far (RFC 3168 section 6.1.2), so the window counts as reduced
whether or not the ECN-Echo also cut it, and the RTO at the receive's reaction
is the RTO after its RTT sample and report (`hrto'`: the reaction burst ends at
the loss detection). Generic in the open state; the row facts are those of
`adv_ecn_sync_row`, and for the reduction marker (clause 11) `hiss` (ISS
kept), `hsyn'` (the processed row not in SYN-SENT) and `hcov`: with ECN on
the SACK entry sets `reduced_until` to SND.MAX, which passes ISS
(`enter_sack_recovery`, crates/layers/tcp/src/arrive.rs ~866). -/
theorem adv_entry_ecn_sync_row {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es0 : List (Entry Msg)} {red : Bool} {t0 : Nat} {lost : UInt32}
    {cv0 : CongestionVars}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hntw : c.state ≠ .TimeWait)
    (before : established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none)
    (hact : x.d.action = .process) (hsynx : x.seg.header.flags.syn = false)
    (hxt : x.t = c.now.val)
    (hes0 : ∀ e ∈ es0, AdvQuiet e)
    (hagr : c'.agreed = c.agreed)
    (hmax : c'.send.max = c.send.max) (sent : c.send.iss.val < c.send.max.val)
    (hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hcase : (red = false ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (red = true ∧ c'.ecn.cwr_owed = true ∧
        (c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send ∨
          c'.ecn.reduced_until = c.send.max)))
    (hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hmono : c'.state ≠ .TimeWait → HoldLater c c')
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: es0)).rto ≤ (c'.rtt.rto.val : Rat))
    (hfloor : c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.ecn.hold_end.val : Rat))
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hcov : c.agreed.ecn = .On →
      max (TcpLayerTier1.eceDataEnd c'.send).val (c.send.iss.val + 1) ≤ c'.ecn.reduced_until.val) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (es0 ++
        (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)))) := by
  dsimp only [Fld.holds]
  intro _
  have hrsR : ∀ e ∈ es0 ++ (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 ::
      optCwnd red t0), TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (hes0 e he).react
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t0, lost, rfl⟩)))
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inr (Or.inl ⟨t0, cv0, rfl⟩))
    cases red
    · simp [optCwnd] at he
    · simp only [optCwnd, ↓reduceIte, List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t0, he⟩)))
  have hrsI0 : ∀ e ∈ es0, e.isReaction = true := fun e he => (hes0 e he).isReaction
  have hent : entries (procInc inc (Entry.received x m :: (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)))).log =
      entries inc.log ++ Entry.received x m :: (es0 ++
        (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)) :=
    procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)))).proto =
      inc.proto ++ [.received x] ++ proj (es0 ++
        (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)) :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m _
  have hagrI : (procInc inc (Entry.received x m :: (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)))).agreed =
      inc.agreed := rfl
  have hproj : proj (entries inc.log) = inc.proto := rfl
  have hprojRs : proj (es0 ++ (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 ::
      optCwnd red t0)) = proj (optCwnd red t0 : List (Entry Msg)) := by
    have hp2 : proj (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0 :
        List (Entry Msg)) = proj (optCwnd red t0 : List (Entry Msg)) := rfl
    rw [TcpLayerTopDataRfc.proj_append, advQuiet_proj hes0, List.nil_append, hp2]
  -- the new log's last reduction: the loss detection, at the data sent before the ACK
  have hq3 : ∀ e ∈ es0, Quiet3 e := fun e he => (hes0 e he).quiet3
  have hsrx : sentNew inc.agreed (entries inc.log ++ [Entry.received x m]) =
      sentNew inc.agreed (entries inc.log) :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
  have hs0 := (lastReductionOffset_append_quiet3 inc.agreed
    (entries inc.log ++ [Entry.received x m]) es0 hq3).1
  rw [hsrx] at hs0
  have hlogN : entries inc.log ++ Entry.received x m :: (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)) =
      (entries inc.log ++ [Entry.received x m] ++ es0) ++
        (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0) := by
    simp
  obtain ⟨hsE, hlE⟩ := lastReductionOffset_append_entry inc.agreed
    (entries inc.log ++ [Entry.received x m] ++ es0) t0 lost cv0 red
  have hsN : sentNew inc.agreed (entries inc.log ++ Entry.received x m :: (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      sentNew inc.agreed (entries inc.log) := by
    rw [hlogN, hsE, hs0]
  have hlN : lastReductionOffset inc.agreed (entries inc.log ++ Entry.received x m :: (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      some (sentNew inc.agreed (entries inc.log)) := by
    rw [hlogN, hlE, hs0]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o9, -, hru, -⟩ := hm.ecn_sync hft
  rw [hent, hproto, hagrI, hagr]
  have hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly (proj (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) :=
    TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hrsR
  -- the protocol observers
  have eEct : ectEver (inc.proto ++ [.received x] ++ proj (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      ectEver inc.proto := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list ectEver
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ectEver_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
  have eMay : ecnMayMark (inc.proto ++ [.received x] ++ proj (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      ecnMayMark inc.proto := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list ecnMayMark
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw true t p) _ _ hws,
      TcpLayerTopDataGeneralGoSameAckFields.ecnMayMark_snoc_nonsyn _ _ hsynx]
  have eReq : ecnRequired (inc.proto ++ [.received x] ++ proj (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      ecnRequired inc.proto := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list ecnRequired
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnRequired_cw true t p) _ _ hws,
      TcpLayerTopDataGeneralGoSameAckFields.ecnRequired_snoc_nonsyn _ _ hsynx]
  have ePs : peerSyn (inc.proto ++ [.received x] ++ proj (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      peerSyn inc.proto := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list peerSyn
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.peerSyn_cw true t p) _ _ hws,
      TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ hsynx]
  have eEce : eceOn (inc.proto ++ [.received x] ++ proj (es0 ++
      (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
      (if x.d.ceHonored then true
       else if x.seg.header.flags.cwr && x.d.action == .process then false
       else eceOn inc.proto) := by
    rw [TcpLayerTopDataGeneralGoSameAckReact.cw_list eceOn
        (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.eceOn_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
  have eCwr : (red = false → cwrPending inc.agreed
        (inc.proto ++ [.received x] ++ proj (es0 ++
          (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) =
        cwrPending inc.agreed inc.proto) ∧
      (red = true → cwrPending inc.agreed
        (inc.proto ++ [.received x] ++ proj (es0 ++
          (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))) = true) := by
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · subst h0
      rw [hprojRs, show proj (optCwnd false t0 : List (Entry Msg)) = [] from rfl, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]
    · subst h1
      rw [hprojRs, show proj (optCwnd true t0 : List (Entry Msg)) = [.cwndReduced t0] from rfl,
        TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_cwndReduced]
  refine ⟨by rw [eEct]; exact o1, by rw [eMay]; exact o2, by rw [eReq, ePs]; exact o3, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- ECN-Echo owed (RFC 3168 section 6.1.3)
    intro on
    rw [eEce, hece, hact]
    by_cases hce : x.d.ceHonored = true
    · simp [hce]
    · simp only [hce, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true]
      cases hcwr : x.seg.header.flags.cwr
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact o4 (.inl (on.resolve_right hsyn'))
      · cases hon : ecnOn c
        · have hoff' : c.agreed.ecn = .Off := by
            unfold ecnOn at hon
            cases h : c.agreed.ecn with
            | Off => rfl
            | On => rw [h] at hon; cases hon
          simp [hoff hoff']
        · simp
  · -- CWR owed
    intro hp
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨-, hc1, -⟩
    · rw [hc1]; rw [eCwr.1 h0] at hp; exact o5 hp
    · exact hc1
  · intro hc hev
    rw [eEct] at hev
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨h1, -, -⟩
    · rw [eCwr.1 h0]; rw [hc1] at hc; exact o6 hc hev
    · exact eCwr.2 h1
  · -- the loss detection reduced this window (RFC 3168 section 6.1.2)
    intro _
    unfold reducedThisWindow
    rw [hlN, hsN]
    simp
  · -- the RFC 3168 hold at one segment of window
    intro notTimeWait i y my hi hpr hecey hmay hred cv hcv hcw hnote
    by_cases hlt : i < (entries inc.log).length
    · have hi' : (entries inc.log)[i]? = some (.received y my) := by
        rw [List.getElem?_append_left hlt] at hi; exact hi
      have htake : (entries inc.log ++ Entry.received x m :: (es0 ++
          (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))).take i =
          (entries inc.log).take i :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [htake] at hmay hred hcv
      rw [TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ rfl hlt]
      obtain ⟨h1, h2, h3⟩ := o9 hntw i y my hi' hpr hecey hmay hred cv hcv hcw
        (fun j hij hjlt e' hj => hnote j hij
          (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hjlt (Nat.le_add_right _ _)) e'
          (by rw [List.getElem?_append_left hjlt]; exact hj))
      exact ⟨hhold h1, (hmono notTimeWait).deadline h1 h2 h3⟩
    · have hge : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        injection hi with hi
        injection hi with hxy hmy
        subst hxy hmy
        have htake : (entries inc.log ++ Entry.received x m :: (es0 ++
            (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0))).take
            (entries inc.log).length = entries inc.log := List.take_left' rfl
        rw [htake] at hmay hred hcv
        rw [hproj] at hmay
        have hon : c.agreed.ecn = .On := o2 hmay
        have hng : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
          intro g; rw [o7 g] at hred; cases hred
        obtain ⟨hcw0, hsm0⟩ := adv_ecn_prior_window hm hft before cv hcv
        have hfl : c.congestion.cwnd.val ≤ c.congestion.mss.val := by omega
        have hestC : established inc.agreed inc.proto = true :=
          before.elim id (fun h => by rw [h] at hcv; cases hcv)
        have hng' : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c := fun g => g.elim (fun e => by
            have hss := hm.snd_sync hft sent
            unfold established at hestC
            rw [hss.2.2.2.1] at hestC
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hestC
            omega) hng
        obtain ⟨hh, hr, hrEnd⟩ := hfloor notTimeWait hecey hon hng' hfl
        refine ⟨hh, ?_⟩
        rw [rtoAtReaction_head_stop tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (Entry.received x m) es0 (Entry.lossDetected t0 lost)
          (Entry.congestion t0 cv0 :: optCwnd red t0) hrsI0 rfl, hxt]
        have floor := min_le_min_right (seq.FAR.val : Rat)
          (add_le_add (le_refl (c.now.val : Rat)) hrto')
        exact ⟨floor.trans hr, floor.trans hrEnd⟩
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 1 + j :=
          ⟨i - (entries inc.log).length - 1, by omega⟩
        rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hi
        rcases hrsR _ (List.mem_of_getElem? hi) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ |
          ⟨_, _, h⟩ <;> cases h
  · -- the reduction window's offsets: the loss detection's, with nothing sent since
    intro _
    exact ⟨_, hlN, fun _ => Or.inl (le_of_eq hsN), fun _ => le_of_eq hsN⟩
  · -- The old flight and the new marker fit inside the reduction ceiling.
    have fromMax : c.send.max.val ≤ TcpLayerTier1.ecnReductionCeiling c'.send := by
      rw [← hmax]
      exact Nat.le_max_left _ _
    rw [TcpLayerTier1.ecnReductionCeiling_eq_max sent] at hru
    rcases hcase with ⟨-, -, hc2⟩ | ⟨-, -, hc2 | hc2⟩
    · rw [hc2]; exact hru.trans fromMax
    · rw [hc2]; exact (TcpLayerTier1.eceDataEnd_le_max c.send).trans fromMax
    · rw [hc2]; exact fromMax
  · -- the marker covers the loss detection's offset (RFC 3168 section 6.1.2)
    unfold MarkerCovers
    intro g off hoff
    rw [hlN] at hoff
    obtain rfl := Option.some.inj hoff
    rw [hsN]
    rcases g with hon | hss
    · have hX := hcov hon
      rw [hiss]
      generalize max (TcpLayerTier1.eceDataEnd c'.send).val (c.send.iss.val + 1) = X at hX ⊢
      omega
    · exact absurd hss hsyn'

#print axioms adv_entry_ecn_sync_row

end TcpLayerTopDataGeneralGoAdvEcnRow
