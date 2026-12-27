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
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopDataGeneralGoSameAckFields: ecn_sync over a same-ACK receive and its quiet reaction -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

section Spec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact QuietEntry quietReact_react quietEntry_react
  cw_list rto_append_quiet)
open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj)
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `RowMatchesInc.ecn_sync` of the processed row for the record's new log
`inc.log ++ .received x m :: rs` after a same-ACK arrival with a quiet
reaction `rs`, from the run's row facts: either the reaction records no
`cwndReduced` and the row keeps `cwr_owed` and `reduced_until`, or the
reaction ends with `cwndReduced` and the row owes CWR with `reduced_until` at
SND.MAX (RFC 3168 section 6.1.2). `hfloor` is the run's reset of the
retransmission timer on an ECN-Echo at one segment. The old log need not be
established: one that is not has no congestion record (`hcongL`), so the
ECN-Echo timer clause holds vacuously at the arrival. For the reduction
marker (clause 11): `hiss` (ISS kept), `hsyn'` (the processed row not in
SYN-SENT), `hcov` (a recorded `cwndReduced` has `reduced_until` at least the
data end, which passes ISS), `hin` (with nothing recorded, an ECN-Echo
with ECN on falls in the reduced window) and `hquietRed` (with nothing
recorded and ECN on, no loss detection, and a strict cwnd drop is the first
record and falls in SACK loss recovery). -/
theorem same_ack_ecn_sync_open {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hntw : c.state ≠ .TimeWait)
    (hcongL : established inc.agreed inc.proto = false → congestionNow (entries inc.log) = none)
    (hestL1 : established inc.agreed inc.proto = true →
      established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hsynx : x.seg.header.flags.syn = false)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, QuietEntry e)
    (hagr : c'.agreed = c.agreed) (huna : c'.send.una = c.send.una)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin)
    (sent : c.send.iss.val < c.send.max.val)
    (hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hcase : (proj rs = [] ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (∃ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] ∧ c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until.val ≤ c.send.max.val ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: rs0) = true))
    (hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hmono : HoldLater c c')
    (hfloor : c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ eceGuard c →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.ecn.hold_end.val : Rat))
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hcov : ∀ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val)
    (hin : proj rs = [] → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val ≠ c.send.iss.val →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hissRs : c.send.una.val = c.send.iss.val → ∀ t cv, Entry.congestion t cv ∉ rs)
    (hquietRed : proj rs = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ rs) ∧
      ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  dsimp only [Fld.holds]
  intro _
  have hent : entries (procInc inc (Entry.received x m :: rs)).log =
      entries inc.log ++ Entry.received x m :: rs := procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: rs)).proto =
      inc.proto ++ [.received x] ++ proj rs :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m rs
  have hagrI : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  have hproj : proj (entries inc.log) = inc.proto := rfl
  rw [hent, hproto, hagrI, hagr, huna, TcpLayerTier1.eceDataEnd_congr hfin hmax]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o9, o10⟩ := hm.ecn_sync hft
  have ceiling : c.send.max.val ≤ TcpLayerTier1.ecnReductionCeiling c'.send := by
    rw [← hmax]
    exact Nat.le_max_left _ _
  have marker : c.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling c'.send :=
    o10.2.1.trans ((le_of_eq (TcpLayerTier1.ecnReductionCeiling_eq_max sent)).trans ceiling)
  have hws : CwndOnly (proj rs) := cwndOnly_proj (fun e he => quietEntry_react (hrs e he))
  -- the protocol observers
  have eEct : ectEver (inc.proto ++ [.received x] ++ proj rs) = ectEver inc.proto := by
    rw [cw_list ectEver (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ectEver_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
  have eMay : ecnMayMark (inc.proto ++ [.received x] ++ proj rs) = ecnMayMark inc.proto := by
    rw [cw_list ecnMayMark (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw true t p) _ _
      hws, ecnMayMark_snoc_nonsyn _ _ hsynx]
  have eReq : ecnRequired (inc.proto ++ [.received x] ++ proj rs) = ecnRequired inc.proto := by
    rw [cw_list ecnRequired (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnRequired_cw true t p) _ _
      hws, ecnRequired_snoc_nonsyn _ _ hsynx]
  have ePs : peerSyn (inc.proto ++ [.received x] ++ proj rs) = peerSyn inc.proto := by
    rw [cw_list peerSyn (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.peerSyn_cw true t p) _ _ hws,
      peerSyn_snoc_nonsyn _ _ hsynx]
  have eEce : eceOn (inc.proto ++ [.received x] ++ proj rs) =
      (if x.d.ceHonored then true
       else if x.seg.header.flags.cwr && x.d.action == .process then false
       else eceOn inc.proto) := by
    rw [cw_list eceOn (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.eceOn_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
  have eCwr : (proj rs = [] → cwrPending inc.agreed (inc.proto ++ [.received x] ++ proj rs) =
        cwrPending inc.agreed inc.proto) ∧
      (∀ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] →
        cwrPending inc.agreed (inc.proto ++ [.received x] ++ proj rs) = true) := by
    refine ⟨fun h0 => ?_, fun rs0 t hrs0 => ?_⟩
    · rw [h0, List.append_nil, TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]
    · rw [hrs0, TcpLayerTopDataRfc.proj_append,
        show proj [Entry.wire (Event.cwndReduced t) (Message := Msg)] = [.cwndReduced t] from rfl,
        ← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_cwndReduced]
  refine ⟨by rw [eEct]; exact o1, by rw [eMay]; exact o2, by rw [eReq, ePs]; exact o3, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- ECN-Echo owed
    intro on
    rw [eEce, hece, hact]
    by_cases hce : x.d.ceHonored = true
    · simp [hce]
    · simp only [hce, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true]
      cases hcwr : x.seg.header.flags.cwr
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact o4 (.inl (on.resolve_right hsyn'))
      · cases hon : ecnOn c
        · have hoff' : c.agreed.ecn = .Off := by
            unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
          simp [hoff hoff']
        · simp
  · -- CWR owed
    intro hp
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨rs0, t, hrs0, hc1, -, -⟩
    · rw [hc1]; rw [eCwr.1 h0] at hp; exact o5 hp
    · exact hc1
  · intro hc hev
    rw [eEct] at hev
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨rs0, t, hrs0, -, -, -⟩
    · rw [eCwr.1 h0]; rw [hc1] at hc; exact o6 hc hev
    · exact eCwr.2 rs0 t hrs0
  · -- the reduced window
    intro hg
    rcases hcase with ⟨-, -, hc2⟩ | ⟨rs0, t, hrs0, -, -, hsig⟩
    · rw [hc2] at hg
      have h0 := o7 hg
      rw [show entries inc.log ++ Entry.received x m :: rs =
        (entries inc.log ++ [Entry.received x m]) ++ rs by simp]
      apply reducedThisWindow_append_quiet _ _ _ hrs
      rw [reducedThisWindow_snoc_rx_same _ _ _ _ (by rw [hproj]; exact hun)]
      exact h0
    · rw [hrs0, show entries inc.log ++ Entry.received x m :: (rs0 ++ [Entry.wire (.cwndReduced t)]) =
        (entries inc.log ++ Entry.received x m :: rs0) ++ [Entry.wire (.cwndReduced t)] by simp]
      exact reducedThisWindow_snoc_cut _ _ _ (Or.inl ⟨⟨t, rfl⟩, hsig⟩)
  · -- the ECN-Echo timer
    intro hn' i y my hi hpr hecey hmay hred cv hcv hcw hnote
    have hlen := (entries inc.log).length
    by_cases hlt : i < (entries inc.log).length
    · have hi' : (entries inc.log)[i]? = some (.received y my) := by
        rw [List.getElem?_append_left hlt] at hi; exact hi
      have htake : (entries inc.log ++ Entry.received x m :: rs).take i = (entries inc.log).take i :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [htake] at hmay hred hcv
      rw [TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ rs rfl hlt]
      obtain ⟨h1, h2, h3⟩ := o9 hntw i y my hi' hpr hecey hmay hred cv hcv hcw
        (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e'
          (by rw [List.getElem?_append_left hjlt]; exact hj))
      exact ⟨hhold h1, hmono.deadline h1 h2 h3⟩
    · have hge : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        injection hi with hi
        injection hi with hxy hmy
        subst hxy hmy
        have htake : (entries inc.log ++ Entry.received x m :: rs).take (entries inc.log).length =
            entries inc.log := List.take_left' rfl
        rw [htake] at hmay hred hcv
        rw [hproj] at hmay
        -- an old log with a congestion record is established
        have hestL : established inc.agreed inc.proto = true := by
          cases hE : established inc.agreed inc.proto
          · rw [hcongL hE] at hcv; cases hcv
          · rfl
        have hestL1' := hestL1 hestL
        have hon : c.agreed.ecn = .On := o2 hmay
        have hng : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
          intro g; rw [o7 g] at hred; cases hred
        obtain ⟨⟨cv0, hcv0, hcw0, -, hsm0⟩, -⟩ := hm.cong_sync hft hestL
        rw [hcv] at hcv0
        injection hcv0 with hcv0
        subst hcv0
        have hfl : c.congestion.cwnd.val ≤ c.congestion.mss.val := by omega
        have hng' : ¬ eceGuard c := fun g => g.elim (fun e => by
            have hss := hm.snd_sync hft sent
            have hestL' := hestL
            unfold established at hestL'
            rw [hss.2.2.2.1] at hestL'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hestL'
            omega) hng
        obtain ⟨hh, hr, hrEnd⟩ := hfloor hn' hecey hon hng' hfl
        refine ⟨hh, ?_⟩
        -- the RTO in effect after the arrival and its reaction
        have hrto : rtoAtReaction tcpEndpointConfig.rto inc.agreed
            (entries inc.log ++ Entry.received x m :: rs) (entries inc.log).length =
            (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
          unfold rtoAtReaction
          generalize hn : reactionEnd (entries inc.log ++ Entry.received x m :: rs)
            (entries inc.log).length = n
          have hn1 : (entries inc.log).length + 1 ≤ n := by
            rw [← hn]; unfold reactionEnd; dsimp only; omega
          obtain ⟨k, hk⟩ : ∃ k, n - (entries inc.log).length = k + 1 :=
            ⟨n - (entries inc.log).length - 1, by omega⟩
          rw [List.take_append, List.take_of_length_le (by omega), hk, List.take_succ_cons,
            show entries inc.log ++ Entry.received x m :: List.take k rs =
              (entries inc.log ++ [Entry.received x m]) ++ List.take k rs by simp]
          rw [(rto_append_quiet _ _ _ _ (by
              rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received, hproj]; exact hestL1')
            (fun e he => hrs e (List.mem_of_mem_take he))).1]
          rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _
            (by rw [hproj]; exact hestL) trivial]
        rw [hrto, hxt]
        have bound : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
            (c.rtt.rto.val : Rat) := by
          have read := (hm.rto_sync hft).1
          linarith
        have hstep :
            min ((c.now.val : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto)
              (seq.FAR.val : Rat) ≤
            min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) :=
          min_le_min_right (seq.FAR.val : Rat) (add_le_add (le_refl (c.now.val : Rat)) bound)
        exact ⟨hstep.trans hr, hstep.trans hrEnd⟩
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 1 + j := ⟨i - (entries inc.log).length - 1, by omega⟩
        rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hi
        exact quietEntry_not_received (hrs _ (List.mem_of_getElem? hi)) y my rfl
  · -- the reduction window's offsets (RFC 3168 section 6.1.2)
    rcases hcase with ⟨h0, -, hc2⟩ | ⟨rs0, t, hrs0, -, hru2, hsig⟩
    · have hlrx : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m]) =
          lastReductionOffset inc.agreed (entries inc.log) := by
        unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
      have hsrx : sentNew inc.agreed (entries inc.log ++ [Entry.received x m]) =
          sentNew inc.agreed (entries inc.log) :=
        TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
      have hack : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj rs) =
          ackedStreamOffset inc.agreed inc.proto := by
        rw [h0, List.append_nil, TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received]
        simp only [hun, TcpProtoSpec.SendStream.lt32_self, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
      obtain ⟨hs0, hl0⟩ := reductionOffsets_append_quiet inc.agreed
        (entries inc.log ++ [Entry.received x m]) rs hrs
      rw [show entries inc.log ++ Entry.received x m :: rs =
        (entries inc.log ++ [Entry.received x m]) ++ rs by simp]
      rcases hl0 with hkeep | hset
      · exact TcpLayerTopInv.reductionWindow_keep ⟨o10.1, marker, o10.2.2⟩ (hkeep.trans hlrx) (hs0.trans hsrx) hack
          rfl rfl (by rw [hc2]) rfl (fun g => g.imp id (fun h => absurd h hsyn')) (by rw [hiss])
      · have hl' : lastReductionOffset inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ rs) =
            some (sentNew inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ rs)) := by
          rw [hset, hs0]
        refine ⟨fun _ => ⟨_, hl', fun _ => Or.inl (Nat.le_refl _), fun _ => Nat.le_refl _⟩,
          by rw [hc2]; exact marker, fun g off hoff => ?_⟩
        -- the reduction marker at a reduction the reaction records at the data sent so far
        have g0 : c.agreed.ecn = .On ∨ c.state = .SynSent := g.imp id (fun h => absurd h hsyn')
        rw [hl'] at hoff
        obtain rfl := Option.some.inj hoff
        rw [hc2, hiss, hs0.trans hsrx]
        have hset' : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ rs) =
            some (sentNew inc.agreed (entries inc.log)) := by
          rw [hset, hsrx]
        by_cases hold : lastReductionOffset inc.agreed (entries inc.log) =
            some (sentNew inc.agreed (entries inc.log))
        · exact o10.2.2 g0 _ hold
        · -- with ECN on the quiet reaction moves no reduction (`lastReductionOffset_quiet_keep`)
          have hon : c.agreed.ecn = .On := g.resolve_right hsyn'
          obtain ⟨hloss, hdrop⟩ := hquietRed h0 hon
          exact absurd ((lastReductionOffset_quiet_keep hm hft hrs h0 (hin h0) hissRs hloss hdrop).symm.trans
            hset') hold
    · obtain ⟨hcv1, hcv2⟩ := hcov rs0 t hrs0
      rw [hrs0, show entries inc.log ++ Entry.received x m :: (rs0 ++ [Entry.wire (.cwndReduced t)]) =
        (entries inc.log ++ Entry.received x m :: rs0) ++ [Entry.wire (.cwndReduced t)] by simp]
      refine TcpLayerTopInv.reductionWindow_at_sent ?_ (hru2.trans ceiling)
        (by rw [hiss]; exact Nat.max_le.mpr ⟨hcv2, by omega⟩)
      rw [lastReductionOffset_snoc_cut _ _ _ (Or.inl ⟨⟨t, rfl⟩, hsig⟩),
        TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)]

#print axioms same_ack_ecn_sync_open

/-- `same_ack_ecn_sync_open` on an ESTABLISHED row that stays ESTABLISHED. -/
theorem same_ack_ecn_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hsynx : x.seg.header.flags.syn = false)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, QuietEntry e)
    (hagr : c'.agreed = c.agreed) (huna : c'.send.una = c.send.una)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin) (hsyn' : c'.state ≠ .SynSent)
    (sent : c.send.iss.val < c.send.max.val)
    (hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hcase : (proj rs = [] ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (∃ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] ∧ c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until.val ≤ c.send.max.val ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: rs0) = true))
    (hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hmono : HoldLater c c')
    (hfloor : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.ecn.hold_end.val : Rat))
    (hiss : c'.send.iss = c.send.iss)
    (hcov : ∀ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val)
    (hin : proj rs = [] → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hquietRed : proj rs = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ rs) ∧
      ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  exact same_ack_ecn_sync_open hm hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (fun h => by rw [hestL] at h; cases h) (fun _ => hestL1) hact hsynx hun
    hxt hrs hagr huna hmax hfin sent hece hoff hcase hhold hmono
    (fun _ he ho hng hcw => hfloor he ho (fun g => hng (Or.inr g)) hcw)
    hiss hsyn' hcov (fun hp he ho _ => hin hp he ho)
    (fun e => absurd e (by
      have hss := hm.snd_sync hft sent
      have hestL' := hestL
      unfold established at hestL'
      rw [hss.2.2.2.1] at hestL'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hestL'
      omega))
    hquietRed

#print axioms same_ack_ecn_sync

end Spec

end TcpLayerTopDataGeneralGoSameAckFields
