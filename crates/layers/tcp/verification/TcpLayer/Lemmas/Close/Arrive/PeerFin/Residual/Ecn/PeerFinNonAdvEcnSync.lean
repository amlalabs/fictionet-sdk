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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvEntryEcnSyncRow
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.HoldEnd
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopRowReads (RowReads)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseArrivePeerFinResidual: the ECN state on an accepted peer FIN (tail, advancing, entry and non-advancing) -/

/-- **The ECN state an accepted open-data segment leaves past the ACK check**, for any receive
tail that answers `Reply.None` (text, URG and `<FIN>` steps keep the ECN state): the ACK-check
row's state with the `<CWR>` and CE steps on `ece_owed` (`tailEcnCe`, RFC 3168 section 6.1.3). -/
theorem peerFin_tail_ecn {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hnext2 : c2.recv.next.val < seq.LIMIT.val)
    (_hfromtw2 : c2.reopen.from_tw = false) :
    c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce := by
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
      exact this
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  -- `heard` and `note_timestamp` keep the agreement and the ECN state.
  let view := fun y : conn.Conn Bf Rn => (y.agreed, y.ecn)
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view]
    rw [hc3eq]
  have v4 : view c4 = view c3 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
        (by rw [hc3eq]; change c2.recv.next.val < _; exact hnext2)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  have v42 : view c4 = view c2 := v4.trans v3
  have h4agr : c4.agreed = c2.agreed := (Prod.mk.inj v42).1
  have h4ecn : c4.ecn = c2.ecn := (Prod.mk.inj v42).2
  have htail4 : TcpLayerTopDataGeneralGo.tailEcn c4 sg = TcpLayerTopDataGeneralGo.tailEcn c2 sg := by
    unfold TcpLayerTopDataGeneralGo.tailEcn; rw [h4agr, h4ecn]
  -- The ECN steps.
  have v5 : c5.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      have hb : (ce && ecnOn c2) = true := by
        have h2 := hce.2
        rw [h4agr] at h2
        simp [ecnOn, hce.1, h2]
      unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
      simp only [hb, ↓reduceIte, htail4]
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      have hb : (ce && ecnOn c2) = false := by
        cases hc : ce
        · rfl
        · have := hoff hc
          rw [h4agr] at this
          simp [ecnOn, this]
      unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
      simp only [hb, Bool.false_eq_true, ↓reduceIte, htail4]
  -- The text, URG and `<FIN>` steps keep the ECN state.
  have h6 : c6.ecn = c5.ecn :=
    TcpLayerSackEcn.arrive_text_ecn_eq _ _ _ _ c5 c6 sg bytes hc6
  obtain ⟨-, hcl, hncl⟩ := htail hA
  have h6' : c'.ecn = c6.ecn := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨_, -, hc'⟩ := hncl h6c
      rw [hc']
  rw [h6', h6]
  exact v5

/-- **Our sent FIN lies below SND.MAX on an open-data row.** ESTABLISHED has none
(`RowsInv.est_fin_none`); CLOSE-WAIT has none, having taken the peer's FIN
(`RowReads.recv_fin_state`, `closeWait_fin_not_sent`); FIN-WAIT-2 has it acknowledged, below
SND.UNA = SND.MAX (`finWait2_una_eq_max`); FIN-WAIT-1, CLOSING and LAST-ACK have it
unacknowledged with SND.MAX = FIN + 1 (`fin_unacked_position`). -/
theorem open_fin_lt_max {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrfs : TcpLayerTopRowReads.RecvFinState c)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) :
    ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
  intro at' hsent
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hunacked : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .FinWait1 →
      at'.val < c.send.max.val := by
    intro hcl
    have hinc_mem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, -, -, het0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
    have w_iss_una := ((hRows.slot_wf at_ c hslot).connected hft).iss_le_una
    have w_una_next := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
    have w_next_max := ((hRows.slot_wf at_ c hslot).connected hft).next_le_max
    have hfin_wf := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
    have hmax_buf := hRows.send_max_le_buf at_ c hslot hft
    have hpos := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position hmatch0 hcl at' hsent het0
      w_iss_una (by omega) hfin_wf hmax_buf
    omega
  rcases hst with h0 | h0 | h0 | h0 | h0 | h0
  · rw [hRows.est_fin_none at_ c hslot h0] at hsent; cases hsent
  · exact hunacked (Or.inr (Or.inr h0))
  · obtain ⟨hum, -, at2, hs2, hlt⟩ :=
      TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 h0
    rw [hsent] at hs2
    injection hs2 with he
    subst he
    have hv := congrArg UScalar.val hum
    omega
  · exact absurd hsent
      (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h0 (hrfs.1 h0) at')
  · exact hunacked (Or.inl h0)
  · exact hunacked (Or.inr (Or.inl h0))

/-- **The data end is past ISS on an open-data row** (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT, CLOSING, LAST-ACK; `TcpLayerTier1.eceDataEnd`). With our FIN sent at `at'` the data
end is SND.MAX - 1 ≥ `at'` (`hfinmax`, `open_fin_lt_max`) > ISS (`RowReads.fin_past_iss`).
With none sent, the log has no FIN of ours (`fin_sent_iff`), so the synchronized phase is
established: our SYN is acknowledged, and an unsent SYN (SND.MAX = ISS) would leave no SYN in
the log (`unsent_syn_no_syns`) and so none acknowledged. `handle_ece` (arrive.rs:1582) sets
`reduced_until` to the data end, so the marker then covers ISS + 1 (`MarkerCovers`). -/
theorem peerFin_iss_lt_dataEnd {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val) :
    c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  cases hf : c.send.fin with
  | Sent at' =>
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
    have h1 := hfiniss hft at' hf
    have h2 := hfinmax at' hf
    omega
  | None | Queued =>
    have hns : ∀ x, c.send.fin ≠ conn.Fin.Sent x := fun x hx => by rw [hf] at hx; cases hx
    rw [TcpLayerTier1.eceDataEnd_of_not_sent hns]
    have hof : ourFinSeq inc.proto = none :=
      (hm.fin_sent_iff hft).2 (by first | exact Or.inl hf | exact Or.inr hf)
    by_contra hlt
    have hmax : c.send.max.val = c.send.iss.val := by
      have := env.iss_le_una; have := env.una_le_max; omega
    have hinit := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto
      (hm.unsent_syn_no_syns hft hmax).1
    have hest : established inc.agreed inc.proto = false := by
      unfold established; rw [hinit]; simp [SndState.init]
    have hph := env.phase
    unfold phase at hph
    rw [hof, hest] at hph
    simp only [Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte] at hph
    split at hph
    · cases hph
    · split at hph <;> cases hph

/-- The reduction marker's facts (clause 11, `hcov` and `hin` of `same_ack_ecn_sync_open`) on the
same-ACK quiet reaction `quietReaction c c' t (decide (eceCut c sg))`: a `cwndReduced` last is a
`handle_ece` cut, whose marker is the data end (`hru`), past ISS (`hde`); a reaction that records
no window reduction leaves `handle_ece`'s guard in force under ECN-Echo with ECN on. -/
theorem quiet_marker_facts {c c' : conn.Conn Bf Rn} {sg : arrive.Seg} {t : Nat} {u : Option Nat}
    {f : TcpProtoSpec.Flags} (hfl : f = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (hde : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val)
    (hru : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) :
    (∀ (rs0 : List (Entry Msg)) t',
        TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report t (.urgent n)) ++
          TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t
            (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) =
        rs0 ++ [.wire (.cwndReduced t')] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val) ∧
    (proj (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report (Message := Msg) t (.urgent n)) ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))) = [] →
      f.ece = true → c.agreed.ecn = .On →
      TcpLayerTopDataGeneralGoSameAckFields.eceGuard c) := by
  refine ⟨fun rs0 t' h => ⟨hde, ?_⟩, fun hp hece hon => ?_⟩
  · by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · rw [hru hc]
    · exfalso
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at h
      rw [decide_eq_false hc] at h
      have h0 := congrArg List.getLast? h
      cases u <;> split at h0 <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0
  · rw [TcpProtoSpec.SendStream.proj_append, proj_optEntry_urgent, List.nil_append] at hp
    by_contra hng
    have hb : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece]
    have hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := ⟨hb, hng⟩
    have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) := by
      rintro ⟨-, -, h0⟩
      apply hng
      right; right
      rw [← h0, hru hc]
    unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at hp
    simp only [hne, ↓reduceIte, decide_eq_true hc, TcpLayerTopDataProcBurst.optCwnd] at hp
    simp [proj, Entry.event?] at hp

#print axioms quiet_marker_facts

/-- **`RowMatchesInc.ecn_sync` of the processed row on a non-advancing peer-`<FIN>` arrival**
(SEG.ACK ≤ SND.UNA) on ESTABLISHED, FIN-WAIT-1 or CLOSE-WAIT, at the fixed reaction `pinReaction`
(TIME-WAIT turns the retransmission timer off, `htwFar`). The ACK check is the shared same-ACK walk (`same_ack_ecn_walk`:
`handle_ece`, then the duplicate step, which counts no `<FIN>` and so sends no first segment again,
then the SACK check);
the tail takes the CE and `<CWR>` steps (`hecn'`, `tailEcnCe`). Outside a SACK entry the reaction
is the same-ACK quiet one (`same_ack_ecn_sync_open`; a cut records the congestion values and
`cwndReduced`, RFC 3168 section 6.1.2, its signal read from `hmay`). In a SACK entry (RFC 6675
section 5, `advEntered`; native `accept_ack` enters SACK recovery on `una <= ack`) the reaction is
the entry's loss reaction `entryReaction` and `adv_entry_ecn_sync_row` reads the ECN state: with ECN
on the entry owes CWR and sets `reduced_until` to SND.MAX (`EcnEntry`, `sackEntryEcn`), a
`handle_ece` cut before it sets the data end; `pinEntryRed` records `cwndReduced` exactly then. A cut
at one segment holds the timer and arms it at now + RTO (`same_ack_handle_ece`). -/
theorem peerFin_nonAdv_ecn_sync_gen {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .CloseWait)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hfinx : x.seg.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hagr : c'.agreed = c.agreed)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hfinS : c'.send.fin = c.send.fin) (hrtt : c'.rtt = c.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (htwFar : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (sent : c.send.iss.val < c.send.max.val)
    (hestC : established inc.agreed inc.proto = true ∨
      (congestionNow (entries inc.log) = none ∧ ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack))
    (hestX : established inc.agreed inc.proto = true →
      established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      ecnMayMark (proj (entries inc.log)) = true)
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val)
    (hfastle : TcpLayerTopRowReads.FastUnaLe c)
    (hlargest : TcpLayerTopRowReads.CwndLeLargest c)
    (hcong : c'.congestion = c2.congestion) (optUrg : Option Nat) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)) ++
          pinReaction c c2 c' ack sg c.now.val))) := by
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hnadv
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfinx)
  -- the tail: the CE and `<CWR>` steps on the ACK check's ECN state
  obtain ⟨tc1, tc2, tc3, tc4⟩ := TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce
  rw [← hecn'] at tc1 tc2 tc3 tc4
  -- the ACK check: `handle_ece`, the duplicate step (a `<FIN>` is not counted), the SACK check
  obtain ⟨s1, s2, s3, ece, nsack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
      hecev, hcall, hskip, hframe2, -, e2max, -, -, e2agr, stage, hkeep3, hmono2, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      hopen hgo hlift hle
  obtain ⟨hcut2, hnocut2, hece2, hhold2, -, hfloor2⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece e1ecn e1tim e1cong e1una e1max
      e1fin e1now e1rtt e1iss hecev hcall hskip
  obtain ⟨keep32, rec32, send32⟩ := TcpLayerTopDataGeneralGoSameAckFields.duplicate_stage_quiet
    (by rw [hframe2.mss_kept]; exact env.cong.1)
    (fun _ counts => by rw [bne_eq_false_iff_eq.mpr counts.no_fin] at hfin_u8; cases hfin_u8)
    stage
  -- a SACK entry (`advEntered`) with ECN on leaves the marker at SND.MAX (`sackEntryEcn`,
  -- arrive.rs `enter_sack_recovery`): without the entry the SACK check keeps fast recovery as
  -- `handle_ece` left it (a `<FIN>` is not counted), and a row already in fast recovery has
  -- SND.UNA, so SEG.ACK, at or below `recover` (`FastUnaLe`), which `advEntered` excludes
  have hmarker : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack → c.agreed.ecn = .On →
      c2.ecn.reduced_until = c.send.max := by
    intro hE hon
    rcases hkeep3 with (⟨-, kr⟩ | k) | ⟨hcl, -⟩
    · exfalso
      have hfast : c.congestion.recovery = .Fast := by
        rw [← hframe2.recovery_kept, ← rec32, ← congrArg congestion.Congestion.recovery kr]; exact hE.1
      exact hE.2 ⟨hfast, Nat.le_trans hle (hfastle hft hfast)⟩
    · obtain ⟨ke, -, -, -, -⟩ := k.of_keep keep32 rec32 send32
      have hag : s2.agreed.ecn = .On := e2agr.trans hon
      have hke : c2.ecn = { s2.ecn with cwr_owed := true, reduced_until := s2.send.max } := by
        rw [ke, hag]; rfl
      rw [hke]; exact e2max
    · exfalso
      rcases hst with h0 | h0 | h0 <;> rw [h0] at hcl <;> cases hcl
  -- the ECN state the SACK check leaves: `s2`'s, or the entry's marker with ECN on
  have hc2 : c2.ecn.ece_owed = s2.ecn.ece_owed ∧ c2.ecn.timer_hold = s2.ecn.timer_hold ∧
      c2.timers.retransmit = s2.timers.retransmit ∧ c2.agreed.ecn = c.agreed.ecn ∧
      ((c2.ecn.cwr_owed = s2.ecn.cwr_owed ∧ c2.ecn.reduced_until = s2.ecn.reduced_until) ∨
        (c.agreed.ecn = .On ∧ c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max ∧
          c.congestion.recovery = .None ∧ c2.congestion.recovery = .Fast)) := by
    rcases hkeep3 with (⟨k, -⟩ | k) | ⟨hcl, -⟩
    · obtain ⟨ke, kr, ka⟩ := keep32.trans k
      exact ⟨by rw [ke], by rw [ke], kr, by rw [ka]; exact e2agr,
        Or.inl ⟨by rw [ke], by rw [ke]⟩⟩
    · obtain ⟨ke, kr, ka, kn, kf⟩ := k.of_keep keep32 rec32 send32
      have hrec : c.congestion.recovery = .None := by rw [← hframe2.recovery_kept]; exact kn
      have hag : s2.agreed.ecn = c.agreed.ecn := e2agr
      cases hon : c.agreed.ecn with
      | Off =>
        rw [hon] at hag
        have hke : c2.ecn = s2.ecn := by rw [ke, hag]; rfl
        exact ⟨by rw [hke], by rw [hke], kr, by rw [ka, hag], Or.inl ⟨by rw [hke], by rw [hke]⟩⟩
      | On =>
        rw [hon] at hag
        have hke : c2.ecn = { s2.ecn with cwr_owed := true, reduced_until := s2.send.max } := by
          rw [ke, hag]; rfl
        exact ⟨by simp only [hke], by simp only [hke], kr, by rw [ka, hag],
          Or.inr ⟨rfl, by simp only [hke], by simp only [hke]; exact e2max, hrec, kf⟩⟩
    · exfalso
      rcases hst with h0 | h0 | h0 <;> rw [h0] at hcl <;> cases hcl
  obtain ⟨hce2, hho2, hrt2, hagr2, hsplit⟩ := hc2
  have hon2 : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [hagr2]
  have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
    rw [hagr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed) := by
    rw [tc4, hcex, hon2, hb, hce2, hece2, ← hfl]
  have hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun h => by
    rw [tc3, hho2]; exact hhold2 h
  have notClosing : c.state ≠ .Closing := by
    rcases hst with h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  obtain ⟨holdLater, holdStarted⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_hold_later (runsLaw laws) env.sacked hlim
      env.cong hopen hgo hlift hle (Or.inl notClosing)
  have hmono : HoldLater c c' := by
    intro held
    obtain ⟨timer, holdEnd⟩ := holdLater held
    rw [hecn', TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
    refine ⟨?_, holdEnd⟩
    by_cases htw : c'.state = .TimeWait
    · -- TIME-WAIT turns the retransmission timer off (`seq.FAR`)
      rw [htwFar htw]
      exact (Nat.min_le_left _ _).trans (TcpLayerTopInv.le_far _)
    · rw [hrt' htw]; exact timer
  -- a cut at one segment holds the timer and arms it at now + RTO
  have hfloor : c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.ecn.hold_end.val : Rat) := by
    intro hntw' hecex hon hng hcw
    have hbk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hecex]
    have hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := ⟨hbk, hng⟩
    obtain ⟨hh, hr, -⟩ := hfloor2 hc hcw
    have hsat : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val =
        min (c.now.val + c.rtt.rto.val) seq.FAR.val := by
      rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
        TcpEffect.rtoMs_val]
      by_cases fits : c.rtt.rto.val ≤ seq.FAR.val
      · rw [Nat.min_eq_left fits]
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
          Nat.min_eq_right (Nat.le_add_left _ _),
          Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_ge fits) (Nat.le_add_left _ _))]
    refine ⟨by rw [tc3, hho2]; exact hh, ?_⟩
    have hrEnd := holdStarted hc hcw
    rw [hsat] at hr hrEnd
    rw [hrt' hntw', hrt2, hecn', TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hrEnd⟩
  by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · -- the SACK entry: the loss reaction, the ECN state through `adv_entry_ecn_sync_row`
    have hestL : established inc.agreed inc.proto = true :=
      hestC.resolve_right (fun h => h.2 hE)
    have hestX := hestX hestL
    have hpinR : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg) := by
      unfold pinReaction; exact ite_eq_left hE
    rw [hpinR]
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries inc.log ++ Entry.received x m :: TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))).rto ≤
        (c'.rtt.rto.val : Rat) := by
      have hbase := TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est tcpEndpointConfig.rto
        inc.agreed (entries inc.log) (.received x m) hestL trivial
      have hext : rtoAfter tcpEndpointConfig.rto inc.agreed
          (entries inc.log ++ Entry.received x m :: TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n))) =
          rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.received x m]) := by
        cases optUrg with
        | none => rfl
        | some n =>
          have e : entries inc.log ++ Entry.received x m ::
              TcpLayerTopDataProcBurst.optEntry (some n)
                (fun n => Entry.report (Message := Msg) c.now.val (.urgent n)) =
              (entries inc.log ++ [Entry.received x m]) ++ [Entry.report c.now.val (.urgent n)] := by
            simp [TcpLayerTopDataProcBurst.optEntry]
          rw [e]
          exact TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _
            (by rw [TcpProtoSpec.SendStream.proj_append]; exact hestX) trivial
      rw [hext, hbase, hrtt]
      exact ((hm.rto_sync hft).1)
    refine TcpLayerTopDataGeneralGoAdvEcnRow.adv_entry_ecn_sync_row (es0 := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
      (red := pinEntryRed c c2 sg) (t0 := c.now.val) (lost := UInt32.ofNat c'.send.una.val)
      (cv0 := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      hm.butKarn hft hntw (Or.inl hestL) hact hsyn hxt
      (fun e he => by
        cases optUrg with
        | none => simp [TcpLayerTopDataProcBurst.optEntry] at he
        | some n =>
          rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
          exact Or.inr (Or.inl ⟨_, n, he⟩))
      hagr hmax sent hece hoff
      ?_ hhold (fun _ => hmono) hrto0 (fun hntw' hecex hon hng hcw => by rw [hrtt]; exact hfloor hntw' hecex hon hng hcw)
      hiss hsyn' (fun hon => by
        -- the entry's marker is SND.MAX (`hmarker`)
        rw [tc2, hmarker hE hon]
        have hde := TcpLayerTier1.eceDataEnd_le_max c'.send
        have hmv : c'.send.max.val = c.send.max.val := by rw [hmax]
        exact Nat.max_le.mpr ⟨by omega, by omega⟩)
    cases hr : pinEntryRed c c2 sg
    · -- no reduction recorded: no cut and no entry marker, so CWR and the marker are kept
      have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
        intro hc
        unfold pinEntryRed at hr
        rw [decide_eq_true hc, Bool.true_or] at hr
        cases hr
      obtain ⟨hk1, -⟩ := hnocut2 hnc
      rcases hsplit with ⟨a1, a2⟩ | ⟨hon, hcw2, hru2, -, -⟩
      · exact Or.inl ⟨rfl, by rw [tc1, a1, hk1], by rw [tc2, a2, hk1]⟩
      · exfalso
        unfold pinEntryRed at hr
        have hon' : ecnOn c = true := by simp [ecnOn, hon]
        rw [decide_eq_false hnc, hon', hcw2, decide_eq_true hru2] at hr
        simp at hr
    · -- the reduction recorded: a `handle_ece` cut, the entry's marker, or a marker already there
      refine Or.inr ⟨rfl, ?_⟩
      rcases hsplit with ⟨a1, a2⟩ | ⟨-, hcw2, hru2, -, -⟩
      · by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
        · obtain ⟨b1, b2⟩ := hcut2 hc
          exact ⟨by rw [tc1, a1, b1], Or.inl (by rw [tc2, a2, b2])⟩
        · unfold pinEntryRed at hr
          rw [decide_eq_false hc, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hr
          obtain ⟨⟨-, hcw2⟩, hru2⟩ := hr
          refine ⟨by rw [tc1]; exact hcw2, Or.inr (by rw [tc2]; exact hru2)⟩
      · exact ⟨by rw [tc1]; exact hcw2, Or.inr (by rw [tc2]; exact hru2)⟩
  · -- no SACK entry: the same-ACK quiet reaction
    have hpinR : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
      unfold pinReaction; rw [ite_eq_right hE, ite_eq_right hnadv]
    rw [hpinR]
    obtain ⟨hkept, hc23⟩ : c2.congestion.recovery = c.congestion.recovery ∧
        c2.congestion = s3.congestion := by
      rcases hkeep3 with (⟨-, hc⟩ | k) | ⟨hcl, -⟩
      · exact ⟨by rw [hc, rec32]; exact hframe2.recovery_kept, hc⟩
      · obtain ⟨-, -, -, kn, kf⟩ := k.of_keep keep32 rec32 send32
        have hn := hframe2.recovery_kept.symm.trans kn
        exact absurd ⟨kf, fun h => by rw [hn] at h; cases h.1⟩ hE
      · exact absurd hcl notClosing
    have hkeep : c2.ecn.cwr_owed = s2.ecn.cwr_owed ∧ c2.ecn.reduced_until = s2.ecn.reduced_until := by
      rcases hsplit with h | ⟨-, -, -, hrec, hfast⟩
      · exact h
      · rw [hkept, hrec] at hfast
        cases hfast
    -- the marker's facts (clause 11): a cut's marker is the data end, past ISS
    have hmk := quiet_marker_facts (t := c.now.val) (u := optUrg) hfl
      (peerFin_iss_lt_dataEnd env hm hopen hfiniss hfinmax)
      (fun hc => by rw [tc2, hkeep.2, (hcut2 hc).2])
    -- at SND.UNA = ISS neither a cut nor the duplicate step runs, so the row keeps its congestion
    have hcongK : c.send.una.val = c.send.iss.val → c'.congestion = c.congestion := fun e => by
      rw [hcong, hc23, stage.row_of_not fun atUna => Nat.ne_of_lt atUna.2.2 e.symm]
      exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece_cong e1ecn e1cong e1una e1max
        e1fin e1iss hecev hcall hskip
        (TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (sg := sg) e)
    have hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false :=
      TcpLayerTopDataGeneralGo.not_lt32_of_lift_le hseg.ack
        (by rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]; exact hlim)
        hlift hle
    have hcongL : ∀ pc, congestionNow (entries inc.log) = some pc →
        pc.cwnd = c.congestion.cwnd.val := by
      intro pc hpc
      rcases hestC with hestL | ⟨hnone, -⟩
      · obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := hm.cong_sync hft hestL
        rw [h0] at hpc
        cases hpc
        exact hcw
      · rw [hnone] at hpc; cases hpc
    refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (x := x)
      hm hft hntw
      (fun h => hestC.elim (fun e => by rw [e] at h; cases h) (fun e => e.1)) hestX hact hsyn hun hxt
      (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries c.now.val optUrg _
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val _))
      hagr huna hmax hfinS sent hece hoff ?_ hhold hmono hfloor hiss hsyn' hmk.1
      (fun hp he ho hne => (TcpLayerTopDataGeneralGoSameAckFields.eceGuard_iff_of_ne hne).mp
        (hmk.2 hp he ho))
      (fun e t cv hmem0 => by
        -- SND.UNA = ISS: no cut (`handle_ece`'s guard), the row keeps its congestion state and
        -- marker, so the quiet reaction is empty; the urgent report is no congestion record
        have hmem : Entry.congestion t cv ∈ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c'
            c.now.val (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
          rcases List.mem_append.mp hmem0 with h | h
          · cases optUrg with
            | none => simp [TcpLayerTopDataProcBurst.optEntry] at h
            | some n =>
              rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at h
              cases h
          · exact h
        have hnc := TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (sg := sg) e
        have hcK := hcongK e
        have hru : c'.ecn.reduced_until = c.ecn.reduced_until := by
          rw [tc2, hkeep.2, (hnocut2 hnc).1]
        unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at hmem
        split at hmem
        · cases hmem
        · rename_i hne
          exact absurd ⟨by rw [hcK], by rw [hcK], hru⟩ hne)
      (fun hp _ => TcpLayerTopDataGeneralGoSameAckFields.quietReaction_quietRed (u := optUrg) rfl
        hcongL (fun hd hlt => TcpLayerTopDataGeneralGoSameAckFields.same_ack_quiet_drop_sack
          (bufLaw laws) (runsLaw laws) env hm hseg hgo hopen (fun h => absurd h notClosing) hnoadv
          (fun _ g => Bool.noConfusion (hfin_u8.symm.trans g.2.2.2.2)) hkept (hlargest hft).1
          (of_decide_eq_false hd) (by rw [← hcong]; exact hlt)) hp)
    by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · -- a `handle_ece` cut: the congestion record and `cwndReduced` (RFC 3168 section 6.1.2)
      right
      obtain ⟨hcw2, hru2⟩ := hcut2 hc
      have hru' : c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send := by
        rw [tc2, hkeep.2, hru2]
      have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
          c'.congestion.ssthresh = c.congestion.ssthresh ∧
          c'.ecn.reduced_until = c.ecn.reduced_until) := by
        rintro ⟨-, -, hru⟩
        apply hc.2
        right; right
        rw [← hru, hru']
      have hecex : x.seg.header.flags.ece = true := by
        have hb0 := hc.1
        unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock at hb0
        simp only [Bool.and_eq_true] at hb0
        rw [hfl, ← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]; exact hb0.2
      have hmk : ecnMayMark (proj (entries inc.log)) = true := hmay hc
      refine ⟨TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)) ++
        [Entry.congestion c.now.val ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩], c.now.val, ?_, by rw [tc1, hkeep.1]; exact hcw2,
        by rw [hru']; exact TcpLayerTier1.eceDataEnd_le_max c.send, ?_⟩
      · unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
        simp only [hne, ↓reduceIte, decide_eq_true hc, List.append_assoc]
        rfl
      · unfold congestionSignal
        rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by
            rcases List.mem_append.mp he with h | h
            · cases optUrg with
              | none => simp [TcpLayerTopDataProcBurst.optEntry] at h
              | some n =>
                rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at h
                rw [h]; rfl
            · rw [List.mem_singleton] at h; rw [h]; rfl)]
        simp [hact, hecex, hmk]
    · -- no cut: CWR debt and the marker kept, no `cwndReduced`
      left
      have hn := hnocut2 hc
      refine ⟨?_, by rw [tc1, hkeep.1, hn.1], by rw [tc2, hkeep.2, hn.1]⟩
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      rw [decide_eq_false hc]
      cases optUrg <;> split <;> rfl

#print axioms peerFin_nonAdv_ecn_sync_gen

/-- `peerFin_nonAdv_ecn_sync_gen` on an established log. -/
theorem peerFin_nonAdv_ecn_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .CloseWait)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hfinx : x.seg.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hagr : c'.agreed = c.agreed)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hfinS : c'.send.fin = c.send.fin) (hrtt : c'.rtt = c.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (htwFar : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (sent : c.send.iss.val < c.send.max.val)
    (hestL : established inc.agreed inc.proto = true)
    (hestX : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      ecnMayMark (proj (entries inc.log)) = true)
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val)
    (hfastle : TcpLayerTopRowReads.FastUnaLe c)
    (hlargest : TcpLayerTopRowReads.CwndLeLargest c)
    (hcong : c'.congestion = c2.congestion) (optUrg : Option Nat) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)) ++
          pinReaction c c2 c' ack sg c.now.val))) :=
  peerFin_nonAdv_ecn_sync_gen env hm hst hseg hsyn hfinx hgo hlift hnadv hagr huna hmax hfinS hrtt hecn'
    hrt' htwFar sent (Or.inl hestL) (fun _ => hestX) hact hcex hxt hun hoff hmay hiss hsyn' hfiniss
    hfinmax hfastle hlargest hcong optUrg

#print axioms peerFin_nonAdv_ecn_sync

end PerSlice
end TcpLayerTopCloseArrivePeerFinResidual
