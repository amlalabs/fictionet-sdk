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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # TcpLayerTopDataGeneralGo: the third duplicate ACK: history, recovery, loss trigger and fast retransmit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

/-! ## The burst of the slice with SEG.ACK = SND.UNA: the endpoint log and the host's reading -/

section SliceTrace

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- SEG.ACK = SND.UNA is an ACK that does not advance SND.UNA. -/
theorem not_lt32_of_eq {u a : UInt32} (h : a = u) : lt32 u a = false := by
  rw [h]; exact TcpProtoSpec.SendStream.lt32_self u

/-- An ACK that does not advance SND.UNA (`lt32 SND.UNA SEG.ACK = false`: SEG.ACK = SND.UNA or
an old ACK below it) lifts to a position at or below SND.UNA. -/
theorem lift_le_una_of_not_lt32 {una ack : U64} {sg : arrive.Seg} {seg : Segment}
    (hsack : seg.header.ack = UInt32.ofNat sg.ack.val)
    (hnoadv : lt32 (UInt32.ofNat una.val) seg.header.ack = false)
    (hU : 4294967296 ≤ una.val) (hU2 : una.val < 2 ^ 62)
    (hlift : seq.lift_seq una sg.ack = ok ack) : ack.val ≤ una.val := by
  obtain ⟨ack', hack', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec una sg.ack hU2)
  rw [hlift] at hack'
  obtain rfl := TcpLayerArrive.ok_inj hack'
  rw [hackv]
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  rw [hsack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not] at hnoadv
  have ha : (UInt32.ofNat sg.ack.val).toNat = sg.ack.val % 4294967296 := by simp
  have hu : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := by simp
  rw [ha, hu] at hnoadv
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  split <;> omega

/-- An ACK lifted to a position at or below SND.UNA does not advance it on the wire. -/
theorem not_lt32_of_lift_le {una ack : U64} {sg : arrive.Seg} {seg : Segment}
    (hsack : seg.header.ack = UInt32.ofNat sg.ack.val) (limit : una.val < 2 ^ 62)
    (hlift : seq.lift_seq una sg.ack = ok ack) (hle : ack.val ≤ una.val) :
    lt32 (UInt32.ofNat una.val) seg.header.ack = false := by
  obtain ⟨lifted, run, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec una sg.ack limit)
  rw [hlift] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rw [value] at hle
  rw [hsack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not]
  simp only [TcpLayerArrive.ofNat32]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hle
  split at hle <;> omega

/-- A processed arrival that does not advance SND.UNA (`lt32 SND.UNA SEG.ACK = false`: SEG.ACK
= SND.UNA, or an old ACK below it) leaves SND.UNA where it was. -/
theorem sndState_una_snoc_rx_at_una (a : Agreed) (p : List Event) (x : Rx)
    (hnoadv : lt32 (sndState a p).una x.seg.header.ack = false) :
    (sndState a (p ++ [.received x])).una = (sndState a p).una := by
  rw [TcpLayerTopDataUserHelpers.sndState_snoc]
  unfold sndStep
  simp only
  split
  · simp only [hnoadv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · split <;> rfl

/-- The receive history records a third duplicate ACK from the actual window
and flight fields. The reported loss position remains outstanding and the
wire flight agrees with the runtime flight even across a sequence wrap. -/
theorem third_duplicate_ack_history (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hflight : c.send.una.val < c.send.max.val)
    (hcount : c.congestion.duplicate_acks.val = 2)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val) :
    let tr := entries inc.log ++ [Entry.received x m]
    let st := sndState inc.agreed (proj tr)
    dupAcks inc.agreed tr = 3 ∧ st.una = UInt32.ofNat c.send.una.val ∧
      outstanding st st.una = true ∧
      flightSize inc.agreed (proj tr) = c.send.max.val - c.send.una.val := by
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val :=
      Nat.lt_of_le_of_lt env.iss_le_una hflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hwindow' := (hm.rx_ack_window_sync hft).symm
  simp only [hseen, ite_true, ← hwindow] at hwindow'
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)
  have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
    intro he
    rw [env.snd_una, env.snd_nxt] at he
    rw [he, UInt32.sub_self] at hdiff
    simp at hdiff
    omega
  have hack_una := huna.trans env.snd_una.symm
  have hdup : isDuplicateAck inc.agreed inc.proto x = true := by
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss
      (by unfold established at hest; exact ((Bool.and_eq_true _ _).mp hest).2) hsyn hfin]
    simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
    exact hne
  have hold_count : dupAcks inc.agreed (entries inc.log) = 2 := by
    have h := (hm.cong_sync hft hest).2.2.2.2.1 (by omega : c.congestion.duplicate_acks.val < 3)
    exact h.symm.trans hcount
  have huna' := sndState_una_snoc_rx_at_una inc.agreed inc.proto x (not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [huna', TcpProtoSpec.SendStream.lt32_self]
  have hs :
      (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true ∧
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val := by
    rw [TcpLayerTopDataUserHelpers.sndState_snoc]
    unfold sndStep
    simp only
    split
    · exact ⟨hiss, env.snd_nxt⟩
    · split <;> exact ⟨hiss, env.snd_nxt⟩
  have heq : proj (entries inc.log ++ [Entry.received x m]) =
      inc.proto ++ [.received x] := by
    exact TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TcpLayerTopDataProcSnd.dupAcks_snoc_rx]
    change (if acksNew inc.agreed inc.proto x then 0
      else if isDuplicateAck inc.agreed inc.proto x then
        dupAcks inc.agreed (entries inc.log) + 1
      else dupAcks inc.agreed (entries inc.log)) = _
    simp [hnew, hdup, hold_count]
  · rw [heq, huna', env.snd_una]
  · rw [heq]
    have he := huna'.trans env.snd_una
    rw [he]
    exact TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ hs.1 he hs.2 hflight env.flight_le
  · rw [heq]
    unfold flightSize
    simp only [hs.1, ite_true, hs.2, huna', env.snd_una]
    exact hdiff

#print axioms third_duplicate_ack_history

/-- A fresh duplicate-ACK loss starts outside an active episode and a
covered timeout. The previous episode's wire window selects the runtime
cap using the row's lifted sequence bounds. -/
theorem third_duplicate_ack_recovery_history (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hfast : c.congestion.recovery ≠ .Fast)
    (hcovered : c.congestion.recover.val < c.send.una.val - 1)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una) :
    let tr := entries inc.log ++ [Entry.received x m]
    rtoRecoveryPoint inc.agreed tr = none ∧
      (lossEpisode inc.agreed tr).1 = none ∧
      (∀ prev, (lossEpisode inc.agreed tr).2 = some prev →
        le32 prev.start (UInt32.ofNat c.send.una.val) = true →
        TcpLayerTopCloseArriveUnaSpec.PrevLossCap c = true) := by
  obtain ⟨_, _, _, _, _, hrec, _, _, hrto, _, _, hhistory⟩ := hm.cong_sync hft hest
  have hno_rto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_contra h
    have := hrto.1 h
    omega
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact (hfast (hrec.mpr (Or.inr (by rw [h]; rfl)))).elim
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [sndState_una_snoc_rx_at_una _ _ _ (not_lt32_of_eq hak), TcpProtoSpec.SendStream.lt32_self]
  have hsteady : lossEpisode inc.agreed (entries inc.log ++ [Entry.received x m]) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.lossEpisode_snoc_rx]
    change (match (lossEpisode inc.agreed (entries inc.log)).1 with
      | some _ => _
      | none => _) = _
    rw [hno_episode]
    cases hprev : (lossEpisode inc.agreed (entries inc.log)).2 with
    | none => rfl
    | some _ => simp only [show proj (entries inc.log) = inc.proto from rfl,
        hnew, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  dsimp only
  refine ⟨?_, by rw [hsteady, hno_episode], ?_⟩
  · rw [(TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received _ _ _ _).2.2.2.2,
      hno_rto]
  · intro prev hprev hstart
    rw [hsteady] at hprev
    have hp := hhistory.1
    unfold rowPreviousLoss at hp
    rw [hprev] at hp
    obtain ⟨hnonzero, hstartEq, _, _, hlt0, _, hspan, -⟩ := hp
    have hlt := hlt0 hno_episode
    have hle : c.send_cold.prev_loss_start.val ≤ c.send.una.val := by
      by_contra h
      have hfalse := TcpLayerTopDataProcPos.le32_ofNat_false (Nat.lt_of_not_ge h)
        (Nat.le_of_lt hspan)
      rw [hstartEq, hstart] at hfalse
      cases hfalse
    simp [TcpLayerTopCloseArriveUnaSpec.PrevLossCap, hnonzero, hle, hlt]

#print axioms third_duplicate_ack_recovery_history

/-- An urgent report is part of the arrival reaction and leaves the loss
trigger's sender observations unchanged. -/
theorem urgent_report_loss_prefix (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (urgent : Option Nat) :
    let tr' := tr ++ TcpLayerTopDataProcBurst.optEntry urgent (fun n => Entry.report t (.urgent n))
    proj tr' = proj tr ∧
      dupAcks a tr' = dupAcks a tr ∧
      lossEpisode a tr' = lossEpisode a tr ∧
      rtoRecoveryPoint a tr' = rtoRecoveryPoint a tr ∧
      congestionNow tr' = congestionNow tr ∧
      cubicOn tr' = cubicOn tr := by
  cases urgent with
  | none => simp [TcpLayerTopDataProcBurst.optEntry]
  | some n =>
    simp only [TcpLayerTopDataProcBurst.optEntry]
    refine ⟨TcpLayerTopDataRfc.proj_snoc_none tr _ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dupAcks
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · unfold lossEpisode
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp [congestionNow]
    · simp [cubicOn, lastCall]

#print axioms urgent_report_loss_prefix

/-- The processed third duplicate ACK justifies a loss trigger after its
potential urgent report. The threshold calculation uses the actual flight. -/
theorem third_duplicate_ack_loss_trigger (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hflight : c.send.una.val < c.send.max.val)
    (hcount : c.congestion.duplicate_acks.val = 2)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val)
    (hfast : c.congestion.recovery ≠ .Fast)
    (hcovered : c.congestion.recover.val < c.send.una.val - 1) :
    let y := UInt32.ofNat c.send.una.val
    let tr := entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    let st := sndState inc.agreed (proj tr)
    outstanding st y = true ∧
      (3 ≤ dupAcks inc.agreed tr ∧ y = st.una) ∧
      rtoRecoveryPoint inc.agreed tr = none ∧
      (lossEpisode inc.agreed tr).1 = none ∧
      flightSize inc.agreed (proj tr) = c.send.max.val - c.send.una.val ∧
      (∀ prev, (lossEpisode inc.agreed tr).2 = some prev →
        le32 prev.start y = true → TcpLayerTopCloseArriveUnaSpec.PrevLossCap c = true) := by
  let rxLog := entries inc.log ++ [Entry.received x m]
  have ⟨hc, hu, ho, hf⟩ := third_duplicate_ack_history lwB lwE (m := m)
    env hm hft hest hflight hcount hact hack hsyn hfin hempty huna hseen hwindow
  have ⟨hrto, hloss, hprev⟩ := third_duplicate_ack_recovery_history lwB lwE (m := m)
    hm hft hest hfast hcovered (huna.trans env.snd_una.symm)
  have ⟨hp, hd, he, hr, _, _⟩ := urgent_report_loss_prefix inc.agreed rxLog x.t optUrg
  rw [show entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        rxLog ++ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by
          simp [rxLog, List.append_assoc]]
  dsimp only
  rw [hp, hd, he, hr, hrto, hloss, hf, hc]
  exact ⟨by simpa only [hu] using ho, ⟨by decide, hu.symm⟩, rfl, rfl, rfl, hprev⟩

#print axioms third_duplicate_ack_loss_trigger

/-- The third duplicate ACK passes the RFC 6582 section 3.2 entry test when
the row covers `recover`. NewReno's recovery end lies at or above SND.UNA
only while the row's `recover` does not yet cover it. -/
theorem third_duplicate_enters_fast (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hflight : c.send.una.val < c.send.max.val)
    (hcount : c.congestion.duplicate_acks.val = 2)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val)
    (hfast : c.congestion.recovery ≠ .Fast)
    (hcovered : c.congestion.recover.val < c.send.una.val - 1)
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1) :
    entersFastRecovery inc.agreed (entries inc.log) x = true := by
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val :=
      Nat.lt_of_le_of_lt env.iss_le_una hflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hwindow' := (hm.rx_ack_window_sync hft).symm
  simp only [hseen, ite_true, ← hwindow] at hwindow'
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)
  have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
    intro he
    rw [env.snd_una, env.snd_nxt] at he
    rw [he, UInt32.sub_self] at hdiff
    simp at hdiff
    omega
  have hack_una := huna.trans env.snd_una.symm
  have hdup : isDuplicateAck inc.agreed inc.proto x = true := by
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss
      (by unfold established at hest; exact ((Bool.and_eq_true _ _).mp hest).2) hsyn hfin]
    simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
    exact hne
  obtain ⟨_, _, _, _, hcount_sync, hrec, _⟩ := hm.cong_sync hft hest
  have hold_count : dupAcks inc.agreed (entries inc.log) = 2 :=
    (hcount_sync (by omega : c.congestion.duplicate_acks.val < 3)).symm.trans hcount
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact (hfast (hrec.mpr (Or.inr (by rw [h]; rfl)))).elim
  have hno_end : newRenoRecoveryEnd inc.agreed (entries inc.log) = none := by
    cases h : newRenoRecoveryEnd inc.agreed (entries inc.log) with
    | none => rfl
    | some e =>
      have := hnewreno e h
      omega
  unfold entersFastRecovery
  rw [show proj (entries inc.log) = inc.proto from rfl, hdup, hold_count, hno_episode, hno_end]
  rfl

#print axioms third_duplicate_enters_fast

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec in
/-- The actual successful ACK check exposes the prepared row and the duplicate
outcome when the ACK advances no bytes. -/
theorem go_slice_duplicate_ack_outcome (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c after : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (established : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c seg)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (unadvanced : ack.val ≤ c.send.una.val) :
    ∃ (mw : U64) (before : conn.Conn B E),
      mw.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) ∧
      (do
        let initial := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        let (prepared, _) ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len
              (((c.send.una ≤ ack) && (ack ≤ c.send.max)) &&
                ((!(match c.congestion.recovery with | .Fast => true | _ => false)) ||
                  (ack > c.congestion.recover))) ack
            ok (next, found)
          else ok (initial, false)
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before ∧
      before.send.una = c.send.una ∧ before.send.max = c.send.max ∧ before.send.iss = c.send.iss ∧
      before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
      before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧ EceAckFrame c.congestion before.congestion ∧
      AckDuplicateOutcome before after seg ack
        ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, row, selected, actualLift, outside, _, _, _, _, _, _, _, _, _⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE c seg sack sack_len
      env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [run] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step row
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    (TcpEffect.AckInside.of_out outside (by intro h; cases h)).window_range
  exact (TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env established run hkf1
    lifted (Nat.not_lt_of_ge unadvanced)).2

#print axioms go_slice_duplicate_ack_outcome

/-- A report and a loss notification keep the sender's segment size cap:
neither is an event, a user call or a receive. -/
theorem smssCap_snoc_report {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (r : Report) :
    smssCap lcfg net a (tr ++ [.report t r]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.report t r]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.report t r]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.report t r]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

theorem smssCap_snoc_lossDetected {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    smssCap lcfg net a (tr ++ [.lossDetected t y]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.lossDetected t y]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.lossDetected t y]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.lossDetected t y]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

#print axioms smssCap_snoc_report

#print axioms smssCap_snoc_lossDetected

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in

/-- Compose the actual ACK writer's fresh loss outcome with endpoint history.
ECE's intermediate congestion can only decrease, so the final cap also
holds relative to the last recorded congestion. -/
theorem go_slice_third_duplicate_loss (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c before after : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    {seg : arrive.Seg} {ack : U64} {ece reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val)
    (hbefore_una : before.send.una = c.send.una)
    (hbefore_max : before.send.max = c.send.max)
    (hbefore_send : before.send_cold =
      { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent })
    (hbefore_alg : before.settings.algorithm = c.settings.algorithm)
    (hframe : EceAckFrame c.congestion before.congestion)
    (hdup : (((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece)
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1)
    (hlimited : limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    let tr := entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
      after.congestion.mss.val⟩
    let rest := Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
      TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd reduced x.t
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed tr inc.start.isReopened offer handed cookie →
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed tr inc.start.isReopened (cookie := cookie) →
    (∀ y ∈ tr, y.time ≤ x.t) →
    ended (proj tr) = false →
    awaitingRstClose (proj tr) = false →
    pendingAbort inc.agreed (proj tr) = false →
    (lastAck inc.agreed (proj tr) = true → ourFinAcked inc.agreed (proj tr) = false) →
    timeWait inc.agreed (proj tr) = false →
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (tr ++ rest) inc.start.isReopened offer handed cookie ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (tr ++ rest) inc.start.isReopened (cookie := cookie) := by
  dsimp only
  intro htr hnp htime hend hrst hab hla htw
  have hbl : before.send_cold.limited_sent = c.send_cold.limited_sent := by rw [hbefore_send]
  have hbps : before.send_cold.prev_loss_start = c.send_cold.prev_loss_start := by
    rw [hbefore_send]
  have hbpe : before.send_cold.prev_loss_end = c.send_cold.prev_loss_end := by
    rw [hbefore_send]
  have hmss0 := hframe.mss_kept
  have hrecover := hframe.recover_kept
  have hrecovery := hframe.recovery_kept
  have hcount := hframe.duplicate_acks_kept
  have hcw := hframe.cwnd_le
  have hss := hframe.ssthresh_le
  have hguards := hguard
  obtain ⟨_, _, hnotfast, htwo, hcovered⟩ := hguards
  rw [hrecovery] at hnotfast
  rw [hcount] at htwo
  rw [hrecover, hbefore_una] at hcovered
  have hflight : c.send.una.val < c.send.max.val := by
    have h := hdup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : before.send.una.val < before.send.max.val := h.1.2
    simpa only [hbefore_una, hbefore_max] using hlt
  obtain ⟨hol, hthree, hnor, hpnone, hflightLog, hprev⟩ :=
    third_duplicate_ack_loss_trigger lwB lwE (m := m) (optUrg := optUrg) env hm hft hest
      hflight htwo hact hack hsyn hfin hempty huna hseen hwindow hnotfast hcovered
  have henters := third_duplicate_enters_fast lwB lwE env hm hft hest
    hflight htwo hact hack hsyn hfin hempty huna hseen hwindow hnotfast hcovered hnewreno
  have hnew : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    show acksNew inc.agreed inc.proto x = false
    unfold acksNew
    rw [sndState_una_snoc_rx_at_una _ _ _ (not_lt32_of_eq (huna.trans env.snd_una.symm)),
      TcpProtoSpec.SendStream.lt32_self]
  obtain ⟨hfr, hls⟩ :=
    TcpLayerTopDataProcBurst.duplicate_loss_observations inc.agreed (entries inc.log) x m optUrg hnew
  have hfr' : fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      x.t (UInt32.ofNat c.send.una.val) = true := by
    rw [← env.snd_una]
    exact hfr.trans henters
  obtain ⟨_, _, _, _, _, _, hmss1, hthreshold, hpostFast0, _⟩ := hout.2.2.2.1 hdup hguard
  have hsmss : after.congestion.mss = c.congestion.mss := hmss1.trans hmss0
  have ⟨pc, hpc, hpcw, hpss, hpsm⟩ := (hm.cong_sync hft hest).1
  have ⟨_, _, _, _, hpCong, hpAlg⟩ :=
    urgent_report_loss_prefix inc.agreed (entries inc.log ++ [Entry.received x m]) x.t optUrg
  have hsplit : entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
      (entries inc.log ++ [Entry.received x m]) ++
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
    simp [List.append_assoc]
  have hprevCong : congestionNow (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) = some pc := by
    rw [hsplit, hpCong, TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hctxAlg : cubicOn (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
        isCubic before.settings.algorithm := by
    rw [hsplit, hpAlg, (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsyn hm.not_ended).2.1,
      hm.settings_sync.2.1, hbefore_alg]
    cases c.settings.algorithm <;> rfl
  have hthrNative := hthreshold
  rw [← hctxAlg, hbefore_una, hbefore_max, hbl, ← hflightLog, ← hmss1] at hthrNative
  have hthreshold' := hthrNative.trans
    (TcpLayerTopDataProcBurst.loss_threshold_flight_mono _ _ (Nat.sub_le _ _))
  have hthrLimited := hthrNative.trans
    (TcpLayerTopDataProcBurst.loss_threshold_flight_mono _ _
      (show flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) -
            c.send_cold.limited_sent.val ≤
          flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) -
            limitedSent inc.agreed (entries inc.log ++ Entry.received x m ::
              TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
        by rw [hls]; omega))
  have hlossOk : (sackAgreed (proj (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) = true ∧
      ((3 ≤ dupAcks inc.agreed (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) ∧
        UInt32.ofNat c.send.una.val = (sndState inc.agreed (proj (entries inc.log ++
          Entry.received x m :: TcpLayerTopDataProcBurst.optEntry optUrg
            (fun n => Entry.report x.t (.urgent n))))).una) ∨
        sackIsLost inc.agreed (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
          (UInt32.ofNat c.send.una.val) = true)) ∨
      (sackAgreed (proj (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) = false ∧
        fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
          x.t (UInt32.ofNat c.send.una.val) = true) := by
    cases hs : sackAgreed (proj (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))))
    · exact Or.inr ⟨rfl, hfr'⟩
    · exact Or.inl ⟨rfl, Or.inl hthree⟩
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr (by exact_flag hnp) htime hend hrst hab hla htw
    ⟨hol, hlossOk.elim (fun ⟨hs, hd⟩ => Or.inl ⟨hs, hd.imp (fun ⟨d, u⟩ => ⟨Or.inl d, u⟩) id⟩) (fun h => Or.inr (Or.inl h)), fun _ => hnor⟩ ?_
    (fun _ => ⟨_, rfl, hthreshold'⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pc, hprevCong, ?_⟩, ?_⟩
    · simp only [hfr', ↓reduceIte]
      have hpostFast : after.congestion.cwnd.val ≤
          after.congestion.ssthresh.val + 3 * after.congestion.mss.val := by
        rw [hmss1]; exact hpostFast0
      exact ⟨hthrLimited, hpostFast⟩
    · have hcapEq : smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
          ((entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log ++ [Entry.received x m]) := by
        rw [smssCap_snoc_lossDetected]
        cases optUrg with
        | none => rfl
        | some n =>
          rw [show entries inc.log ++ Entry.received x m ::
              TcpLayerTopDataProcBurst.optEntry (some n) (fun n => Entry.report x.t (.urgent n)) =
              (entries inc.log ++ [Entry.received x m]) ++ [Entry.report x.t (.urgent n)] by simp,
            smssCap_snoc_report]
      have hcnLoss : congestionNow ((entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          congestionNow (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) := by
        unfold congestionNow; simp
      refine ⟨?_, fun pc' hpc' => Or.inl ?_⟩
      · show after.congestion.mss.val ≤ _
        rw [hcapEq, hsmss]; exact hsmssCap
      · rw [hcnLoss, hprevCong] at hpc'
        obtain rfl := Option.some.inj hpc'
        show after.congestion.mss.val ≤ pc.smss
        rw [hpsm]
        exact Nat.le_of_eq (congrArg (·.val) hsmss)
  · dsimp only
    intro hp
    rcases hp with hactive | ⟨_, prev, hprev_eq, hstart, _⟩
    · simp [hpnone] at hactive
    have hcap : PrevLossCap before = true := by
      simpa only [PrevLossCap, hbefore_una, hbps, hbpe] using hprev prev hprev_eq hstart
    obtain ⟨hcw1, hss1, hlim⟩ := hout.2.2.2.2 hdup hguard hcap
    have hbcw : before.incarnation.congestion.cwnd.val = before.congestion.cwnd.val := rfl
    have hbss : before.incarnation.congestion.ssthresh.val = before.congestion.ssthresh.val := rfl
    refine ⟨_, pc, rfl, hprevCong, ?_, ?_, ?_, hthreshold'⟩
    · rw [hpcw]
      change after.congestion.cwnd.val < c.congestion.cwnd.val ∨
        c.congestion.cwnd.val ≤ after.congestion.mss.val
      omega
    · rw [hpss]
      change after.congestion.ssthresh.val < c.congestion.ssthresh.val ∨
        c.congestion.ssthresh.val ≤ 2 * after.congestion.mss.val
      omega
    · rw [hctxAlg, hpcw]
      cases hAlg : isCubic before.settings.algorithm
      · simp only [hAlg, Bool.false_eq_true, ↓reduceIte] at hlim ⊢
        exact hlim.trans (max_le_max_right _ (Nat.div_le_div_right hcw))
      · simpa only [hAlg, ↓reduceIte] using hlim

#print axioms go_slice_third_duplicate_loss

end SliceTrace

end TcpLayerTopDataGeneralGo
