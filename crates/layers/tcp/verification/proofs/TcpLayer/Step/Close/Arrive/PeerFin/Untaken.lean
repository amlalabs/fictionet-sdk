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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.OtherGoEstAdvCutStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Entry
import TcpLayer.Lemmas.Data.Arrive.OtherGo.FinWait.OtherGoFinWait1AdvStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Fw1.FinAcked
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Fw1.Iss.Adv
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Fw1.Iss.Quiet
import TcpLayer.Lemmas.Data.Arrive.OtherGo.ZeroWindow
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvProcOutNoCut
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseArrivePeerFinUntaken: a peer FIN the run leaves untaken

A segment carrying a FIN whose run does not take it (RFC 9293 section 3.10.7.4, eighth check: the
FIN is processed only once the text before it is in): the FIN lies at or past the receive edge
(case (B)), is held beyond RCV.NXT with its run or dropped with it (case (C)), or comes on a zero
window (the allowance of the first check); or, on a row keeping a FIN (`KeptFin`), the segment has
no text at RCV.NXT and its FIN is ignored (at or past the kept FIN, at or below RCV.NXT, or past
every held run) or cuts the held runs below the kept FIN (native `hold_fin`). The row has not
taken a FIN after the arrival (`PeerFinUntakenCase`). Such an arrival is processed as the same segment
without its FIN would be, but for the FIN's own trace in the receive queue
(`keptPeerFin`), which the `other_go` producers carry (`FinUntaken`). So the step is the
`other_go` slice of its state and ACK class:

- an ACK of nothing new on ESTABLISHED, FIN-WAIT-1 past our SYN, or FIN-WAIT-2:
  `TakesTextQuietSlice`;
- an advancing ACK that takes the SACK entry: `EstAdvEntrySlice` (ESTABLISHED, or FIN-WAIT-1 with
  our FIN not acknowledged), `Fw1FinAckedMarkSlice` (FIN-WAIT-1, our FIN acknowledged);
- an advancing ACK with an ECN-Echo cut and no SACK entry: `EstAdvCutSlice` or
  `Fw1FinAckedMarkSlice` the same way;
- an advancing ACK with neither: `FinWait1AdvSlice` on FIN-WAIT-1; on ESTABLISHED the
  zero-window allowance `EstZeroWindowSlice`, or, accepted, `estAdvNoCutStep` (the advancing
  producer `est_adv_procOut_no_cut`).

A FIN|ACK is never a duplicate ACK (RFC 5681 section 2; native `accept_ack` reads `!FIN`), so in
the duplicate-ACK geometry (no text, SEG.ACK = SND.UNA, data outstanding, the window unchanged)
`TakesTextQuietSlice` takes it as a quiet ACK. On the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left
(SND.UNA = ISS): `Fw1IssQuietSlice` or `Fw1IssAdvSlice`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinUntakenStep PeerFinUntakenCase)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinUntaken

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The ESTABLISHED arm at an accepted advancing ACK without SACK entry or ECN-Echo cut, whose
text stops before a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`). -/
abbrev EstAdvNoCutSlice {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg

/-- **The ESTABLISHED accepted advancing ACK without SACK entry or cut**: the advancing producer
`est_adv_procOut_no_cut`, with `AdvReactionOk` in fast recovery (`adv_fast_reaction_ok_any`) and
outside it (`adv_open_reaction_ok_any`). -/
theorem estAdvNoCutStep : OtherGoKeptStepOf cookieKey deviceMtu @EstAdvNoCutSlice := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hest, hverd, geom, hadv, hno_ent, hncut⟩ := hcase
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg :=
    TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := Or.inl hest
  have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg :=
    TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest
  have hrfin : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.records.2.1.recv_fin_state ht
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hest]; intro h0; cases h0)
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have hverdA : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce := Or.inl hverd
  have hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf (runsLaw laws) c sg.stamps ack tv))
        m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false (inc.own.any Ev.isRebuilt) := by
    obtain ⟨tailCong, tailSend, -⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
      hseg hrst hsyn hack hgo hrun hk hrfin geom hfin.untaken hverdA hbytes
    intro q optUrg
    by_cases hfast : c.congestion.recovery = .Fast
    · exact TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend hiu
        hlift hadv htv hfast hno_ent
    exact TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot
      hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend hiu
      hlift hadv htv hfast hno_ent hncut
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_no_cut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts hrep hdisc
    hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin.untaken hk
    hrfin geom (fun _ => het0.2.2.2.2.1) hverdA hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le
    hreact
  exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩

#print axioms estAdvNoCutStep

/-- **`PeerFinGoPlusStep` on a peer `<FIN>` the run leaves untaken** (`PeerFinUntakenCase`), by
state and ACK class through the `other_go` slices (module docstring). -/
theorem peerFinUntakenStep_holds : (PeerFinUntakenStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts harv
    hrep hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo
    hrun hcw hunt hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hfinOk : FinOk c c' sg arv := Or.inr hunt
  have hsackArg := runSack_arg_of_take c arv.ce hdec hsg (by rw [← harv]; exact hack)
  have hceF : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed c decoded sg arv.ce = true
      then arv.ce else false) = true → arv.ce = true := by
    intro h0; split at h0
    · exact h0
    · cases h0
  have hceB : arv.ce = true → c.agreed.ecn = .On →
      (if TcpLayerTopCloseArriveClosingLastAck.sackUsed c decoded sg arv.ce = true
        then arv.ce else false) = true :=
    fun h0 hecn => sackUsed_ce_back c decoded sg arv.ce h0 hecn
  obtain ⟨ack, hlift, _, hhi⟩ := open_go_ack_lift env hgo
  -- every slice step, at this arrival
  have call : ∀ (S : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) →
      TcpStorageLaws mem → conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival →
      arrive.Seg → U64 → Prop),
      OtherGoKeptStepOf cookieKey deviceMtu S → S M Bf Rn Rw Ow mem laws c c2 c' arv sg ack →
      ∃ ceHon q samp rest inc' urg,
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
          (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg :=
    fun S step hS => step hS hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec
      hsg hbts harv hrep hdisc hceF hceB hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk
      hingress hact hgo hrun hlift hsackArg hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda
      hcnt hother hat
  -- the state: ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 (CLOSE-WAIT has taken the peer's FIN)
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
    cases hs : c.state with
    | Established => exact Or.inl rfl
    | FinWait1 => exact Or.inr (Or.inl rfl)
    | FinWait2 => exact Or.inr (Or.inr rfl)
    | CloseWait => exact (hcw ⟨hs, hrec.records.2.1.recv_fin_state.1 hs⟩).elim
    | _ => exact absurd hst (by rw [hs]; simp [IsOpenDataState])
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hst
  -- no FIN kept, or a kept one and no text at RCV.NXT: `TailGeometry` (no retained FIN, or
  -- `KeptFinEmpty`, or `KeptFinOffNext`)
  have geom : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg := by
    by_cases hk : TcpLayerArrive.KeptFin c
    · obtain ⟨hseg, -, -, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
      have hno : TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment :=
        hunt.2.resolve_left (fun h => h hk)
      unfold TcpLayerTopDataGeneralGoTakesText.NoTextAtNext at hno
      rw [hseg.seq_toNat, ← hseg.text] at hno
      by_cases ht : sg.text.val = 0
      · exact Or.inr (Or.inr (Or.inl ⟨hk, fun h => by change 0 < sg.text.val at h; omega⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨hk, Nat.pos_of_ne_zero ht, ?_⟩))
        rcases hno with h | h
        · exact absurd h ht
        · exact h
    · exact Or.inl hk
  -- the verdict: accepted or the zero-window allowance
  have hverdCase : (rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow := by
    cases hv : rxVerd c arv.segment with
    | accept => exact Or.inl ⟨rfl, geom⟩
    | outsideWindow => exact Or.inr rfl
    | rejectSendAck => exact absurd hv hv1
    | dropMissingTs => exact absurd hv hv2
  -- SND.UNA = ISS only on FIN-WAIT-1 (`syn_una_iss_sync`): the row a CLOSE in SYN-RECEIVED left
  by_cases hui : c.send.una = c.send.iss
  · have hfw1 : c.state = .FinWait1 := by
      rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui with e | e | e | e
      · rcases hst3 with e' | e' | e' <;> rw [e'] at e <;> cases e
      · rcases hst3 with e' | e' | e' <;> rw [e'] at e <;> cases e
      · exact e
      · rcases hst3 with e' | e' | e' <;> rw [e'] at e <;> cases e
    by_cases hadv : c.send.una.val < ack.val
    · exact call _ TcpLayerTopDataArriveOtherGoFw1IssAdv.otherGoFw1IssAdvStep_holds
        ⟨hfw1, hui, hadv, hverdCase⟩
    · exact call _ TcpLayerTopDataArriveOtherGoFw1IssQuiet.otherGoFw1IssQuietStep_holds
        ⟨hfw1, hui, hadv, hverdCase⟩
  have hiu : c.send.iss.val < c.send.una.val := by
    have hle := env.iss_le_una
    rcases Nat.lt_or_eq_of_le hle with h0 | h0
    · exact h0
    · exact absurd (UScalar.eq_of_val_eq h0.symm) hui
  by_cases hadv : c.send.una.val < ack.val
  · -- An advancing ACK: not FIN-WAIT-2 (SND.UNA = SND.MAX there).
    have hnfw2 : c.state ≠ .FinWait2 := by
      intro hfw2
      obtain ⟨hum, -, -, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows
        hslot hcs_nm hmatch0 hfw2
      rw [hum] at hadv; omega
    have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg ∨
        (c.state = .FinWait1 ∧ TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true) := by
      rcases hst3 with hest | hfw1 | hfw2
      · exact Or.inl (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest)
      · cases hacked : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack
        · refine Or.inl ⟨Or.inr hfw1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩,
            Or.inl fun _ => hiu⟩
          · rw [hlift] at ha
            obtain rfl := TcpLayerArrive.ok_inj ha
            exact absurd hadv hna
          · rw [hfw1] at h2; cases h2
        · exact Or.inr ⟨hfw1, rfl⟩
      · exact absurd hfw2 hnfw2
    have hfk : ¬ (c.state = .FinWait1 ∧
        TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true) →
        TcpLayerTopDataGeneralGoTakesText.FinKept c sg := by
      intro hna a ha hfw1
      rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      cases hacked : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack
      · rfl
      · exact absurd ⟨hfw1, hacked⟩ hna
    by_cases hacked : c.state = .FinWait1 ∧ TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true
    · -- FIN-WAIT-1, our FIN acknowledged
      by_cases hmark : advEntered c c2 ack ∨ eceCut c sg
      · exact call _ TcpLayerTopDataArriveOtherGoFw1FinAcked.otherGoFw1FinAckedMarkStep_holds
          ⟨hacked.1, hiu, hadv, hacked.2, hmark, hverdCase⟩
      · exact call _ TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWait1AdvStep_holds
          ⟨hacked.1, hverdCase, hiu, hadv, fun h0 => hmark (Or.inl h0),
            fun h0 => hmark (Or.inr h0)⟩
    have hk' : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg := hk.resolve_right hacked
    have hfk' := hfk hacked
    by_cases hent : advEntered c c2 ack
    · exact call _ TcpLayerTopDataArriveOtherGoEntry.otherGoEstAdvEntryStep_holds
        ⟨hk', hfk', hverdCase, hadv, hent⟩
    by_cases hcut : eceCut c sg
    · exact call _ TcpLayerTopDataArriveOtherGoEceCut.otherGoEstAdvCutStep_holds
        ⟨hk', hfk', hverdCase, hadv, hent, hcut⟩
    rcases hst3 with hest | hfw1 | hfw2
    · rcases hverdCase with ⟨hacc, -⟩ | hout
      · exact call _ estAdvNoCutStep ⟨hest, hacc, geom, hadv, hent, hcut⟩
      · exact call _ TcpLayerTopDataArriveOtherGoZeroWindow.otherGoEstZeroWindowStep_holds
          ⟨hest, hout, fun h0 => hent h0.2⟩
    · exact call _ TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWait1AdvStep_holds
        ⟨hfw1, hverdCase, hiu, hadv, hent, hcut⟩
    · exact absurd hfw2 hnfw2
  · -- An ACK of nothing new.
    have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := hst3
    exact call _ TcpLayerTopDataArriveOtherGoZeroWindow.otherGoTakesTextQuietStep_holds
      ⟨ht, hiu, Or.inl hadv, hverdCase⟩

#print axioms peerFinUntakenStep_holds

end TcpLayerTopCloseArrivePeerFinUntaken
