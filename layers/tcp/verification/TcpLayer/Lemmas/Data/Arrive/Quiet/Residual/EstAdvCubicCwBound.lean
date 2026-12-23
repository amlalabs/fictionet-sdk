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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Cookie.Tag
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction adv_ece_no_eceCut_congestion)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row
  ece_bit)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section DischargedSubObligations

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The SACK entry's budget on an advancing ACK** (RFC 6675 section 5, RFC 5681
section 4.3): when the ACK to `ack` above SND.UNA takes the SACK entry (`advEntered`),
the new episode's segment budget the processed row `c'` carries (the ACK check's cold
send state, `hcold`) is at most half the outstanding segments of the record's log after
the arrival and any entries `rest` that leave the send stream alone (`hrest`), and at
least one. `init_recovery_budget` bounds it by the data flight SND.MAX - `ack` in
largest-flight-segment units (`adv_entry_row`; the ACK check keeps the largest flight
segment below SND.MAX, `arrive_ack_with_go_sender_kept`); every octet of that flight lies
in a send of the record's log within one largest flight segment of its start
(`FlightCover`, `flight_le_outstandingSegments` from the new SND.UNA), and those sends are
still outstanding after the arrival. -/
theorem adv_entry_budget {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {rest : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcover : TcpLayerTopRowRecovery.FlightCover c inc)
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hrest : proj rest = [])
    (hcold : c'.send_cold = c2.send_cold)
    (hent : advEntered c c2 ack) :
    c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ Entry.received x m :: rest) / 2) 1 := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  -- the ACK lies within the window: SND.UNA - MAX.SND.WND <= ack <= SND.MAX
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    (TcpEffect.AckInside.of_out outside (by intro h; cases h)).window_range
  have hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    intro hF
    have := env.max_lim
    have := hsaved hF
    have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  -- the row the SACK entry leaves: the budget against the flight SND.MAX - `ack`
  obtain ⟨-, -, -, -, -, -, hlt, -, -, -, -, hrow, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim
      env.cong notSynReceived notTimeWait hiu env.next_lim env.send_shift hgo hlift hadv range.2
      env.cold hsum hent
  obtain ⟨-, -, -, -, hkeep⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept iR iM eR eM c c2 sg sack sack_len hgo
  have hL : c2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment :=
    hkeep ack hlift hlt
  -- the log after the arrival and `rest`
  set T : List (Entry Msg) := entries inc.log ++ Entry.received x m :: rest with hT
  have hprojT : proj T = inc.proto ++ [.received x] := by
    rw [hT, show entries inc.log ++ Entry.received x m :: rest =
        (entries inc.log ++ [Entry.received x m]) ++ rest by simp,
      TcpLayerTopDataRfc.proj_append, hrest, List.append_nil,
      TcpLayerTopRowRecovery.proj_snoc_received]
    rfl
  have hiss0 : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).1]; rfl
  have hissT : (sndState inc.agreed (proj T)).iss.isSome = true := by
    rw [hprojT, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).1]
    exact hiss0
  have hunaT : (sndState inc.agreed (proj T)).una = UInt32.ofNat ack.val := by
    rw [hprojT]; exact huna'
  have hnxtT : (sndState inc.agreed (proj T)).nxt = UInt32.ofNat c.send.max.val := by
    rw [hprojT, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2]
    exact env.snd_nxt
  have hcov := flight_le_outstandingSegments (u := ack) hcover hft
    ⟨Entry.received x m :: rest, rfl⟩ hissT hunaT hnxtT (Nat.le_of_lt hadv)
    (by have := env.flight_le; omega) (by have := env.iss_le_una; omega)
  have hsyn0 : TcpLayerTopCloseArriveCcSpec.recoverySynLen c ack c.send.max = 0 := by
    unfold TcpLayerTopCloseArriveCcSpec.recoverySynLen
    rw [ite_eq_right_iff]
    rintro ⟨h1, -⟩
    have : c.send.iss.val = c.incarnation.send.iss.val := rfl
    omega
  rw [hsyn0, Nat.zero_add] at hcov
  refine third_budget_of_gt_one (fun hgt => ?_)
  rw [hcold] at hgt ⊢
  obtain ⟨hpos, hb⟩ := hrow hgt
  rw [hL] at hpos hb
  exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)

#print axioms adv_entry_budget

/-- **`honce` (`RttSamplingPossible`) for an advancing ACK on any open-data, CLOSING or LAST-ACK
row**, Timestamps on or off and Karn active or not, for the decision `x` of any CE mark and
queue whose receive moves SND.UNA to the ACK (`hunaq`, `adv_post_una_any`):
`TcpLayerTopDataGeneralGoRttInputs.honce_open` from the row's `RowRecovery` (its `karn_after`),
its log's trace (`HostReads`), the timestamp offset of the pair (`ts_offset_of_pair`) and the
arrival's ports (`connectionPortsOk_snoc_rx`). A non-SYN arrival leaves whether Timestamps are
in use. -/
theorem adv_honce_any {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hunaq : (sndState inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))])).una =
        UInt32.ofNat ack.val) :
    ∀ i s0 n,
      let xq := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      (inc.own.any Ev.isRebuilt = false ∨ s0.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received xq])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received xq m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  let xq := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
  have hsynx : xq.seg.header.flags.syn = false := hsyn
  have hsyn' : xq.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received xq]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := connectionPortsOk_snoc_rx (x := xq) hR hmatch0.in_names hmem ⟨hdst, hsrc⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  exact TcpLayerTopDataGeneralGoRttInputs.honce_open (x := xq) (m := m) hmatch0 hrec.1 hft htr
    env.ts_now tsAfter env.snd_una env.snd_nxt env.una_le_max (by have := env.flight_le; omega)
    hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows hslot hft (hmatch0.pair_eq hft)
      hnet' hdst hsrc)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received xq, List.mem_singleton_self _, rfl⟩)))
    htv

#print axioms adv_honce_any

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck CubicShape adv_open_congestion_cc cc_ack_hyAcked_of) in
/-- **Universal `CcAck` and Reno `OpenAck` on an advancing ACK outside fast recovery**, in every
state but SYN-RECEIVED and TIME-WAIT, whether or not the SYN was acknowledged earlier, for ECN
on or off and any `prev_loss_end`. The receive tail after the ACK check enters only as
`hkeep` (it keeps the congestion state: `go_slice_ack_view_with_retransmit` for an
ESTABLISHED row). -/
theorem adv_cc_ack_of_no_eceCut
    {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hkeep : c'.congestion = c2.congestion)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val ∧
      (c.settings.algorithm = .Reno →
        OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val) := by
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  have hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val := by
    by_cases hece_on : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
    · obtain ⟨pass, r, hc2, -⟩ := adv_ece_no_eceCut_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (runsLaw laws) env.sacked hlim env.cong notSynReceived notTimeWait env.next_lim
        env.send_shift hgo hlift hadv hack_le hnf hece_on.1 hece_on.2 hncut hquiet
      left
      have hfr := (TcpEffect.hyAcked_frame c.congestion ack c.send.max pass r).1
      have hle := TcpLayerTopDataGeneralGoAdvCong.hyAcked_ssthresh_le c.congestion ack c.send.max pass r
      have hcw := TcpLayerTopDataGeneralGoAdvCong.hyAcked_cwnd c.congestion ack c.send.max pass r
      have hre := TcpLayerTopDataGeneralGoAdvCong.hyAcked_round_end c.congestion ack c.send.max pass r
      rw [hkeep, hc2]
      refine ⟨?_, hle, by rw [hcw]; exact Nat.min_le_left _ _,
        by rw [hcw]; exact Nat.le_add_right _ _, Or.inl ⟨hre, fun _ => hcw⟩⟩
      conv_lhs => rw [hfr]
      simp only [hcw, hre]
    · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
        cases h1 : c.agreed.ecn
        · exact Or.inl rfl
        · cases h2 : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
          · exact Or.inr rfl
          · exact (hece_on ⟨h1, h2⟩).elim
      obtain ⟨_, _, r, cg, hcg, hc2, -, -, _⟩ := adv_open_congestion_cc
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (runsLaw laws) env.sacked hlim env.cong.1 notSynReceived notTimeWait env.next_lim
        env.send_shift hgo hlift hadv hack_le hnf hnoece env.cold hquiet
      rw [hkeep, hc2]
      exact cc_ack_hyAcked_of hcg
  refine ⟨hcc, fun hreno => ?_⟩
  rcases hcc with hopen | ⟨halg, _⟩
  · exact hopen
  · rw [hreno] at halg; cases halg

open TcpLayerTopDataGeneralGoAdvCongCc (adv_open_epoch) in
/-- **The CUBIC call of an advancing ACK outside fast recovery** (`arrive.rs`
`advance_una_cubic`): the ACK check either keeps cwnd and CUBIC's stage (an ECN-Echo it does
not cut on, or an application-limited ACK),
stays in slow start with at most one SMSS of growth,
or leaves the congestion and CUBIC state `congestion::cubic_new_ack` gives of the row's,
for a native ACKed count at most `ack - SND.UNA` (`ackedText_le`). -/
theorem adv_open_cubic_call
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    (c2.congestion.cwnd = c.congestion.cwnd ∧ TcpLayerCubic.EpochKept c.cc.cubic c2.cc.cubic) ∨
    (c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val) ∨
    ∃ (acked ack' rtt_ms now' : U64) (app : Bool),
      congestion.cubic_new_ack c.congestion c.cc.cubic acked ack' rtt_ms now' app =
        ok (c2.congestion, c2.cc.cubic) ∧ acked.val ≤ ack.val - c.send.una.val := by
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  rcases adv_open_epoch (runsLaw laws) env.sacked hlim env.cong notSynReceived notTimeWait
      env.next_lim env.send_shift hgo hlift hadv hack_le hnf hquiet env.cold hncut with
    ⟨epoch, window⟩ | ⟨reno, _⟩ | ⟨-, hss, hle⟩ | ⟨acked, _, bytes, ack', rtt, now', app, run⟩
  · exact Or.inl ⟨window, epoch⟩
  · rw [hcub_alg] at reno
    cases reno
  · exact Or.inr (Or.inl ⟨hss, hle⟩)
  · exact Or.inr (Or.inr ⟨acked, ack', rtt, now', app, run, bytes⟩)

theorem cubic_hcw_bound_hyAcked {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {cg : congestion.Congestion}
    {cb' : congestion.Cubic} {ackSample acked ack rtt_ms now : U64} {app : Bool}
    {pass : Bool} {r : Option U64} {pc : CongestionVars}
    (hcs : rowCubicSync c inc) (hft : HasFourTuple c.state) (hntw : c.state ≠ .TimeWait)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hpc : congestionNow (entries inc.log) = some pc) (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hpss : pc.ssthresh = c.congestion.ssthresh.val) (hpsm : pc.smss = c.congestion.mss.val)
    (hcub : cubicOn (entries inc.log) = true)
    (hnew : acksNew inc.agreed (proj (entries inc.log)) x = true)
    (hnorec : inRecovery inc.agreed (entries inc.log) = false)
    (hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
      (∀ t, e ≠ .timerExpired t))
    (run : congestion.cubic_new_ack (TcpEffect.hyAcked c.congestion ackSample c.send.max pass r)
      c.cc.cubic acked ack rtt_ms now app = ok (cg, cb'))
    (hacked : acked.val ≤ ((sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una -
      (sndState inc.agreed (proj (entries inc.log))).una).toNat) :
    c.congestion.cwnd.val < cg.cwnd.val →
      (cg.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          cg.cwnd.val ≤ (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        cg.cwnd.val ≤ (cubicCaBounds inc.agreed (entries inc.log ++ Entry.received x m :: es)).1) := by
  by_cases hss : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
  · intro _
    have hssHy : (TcpEffect.hyAcked c.congestion ackSample c.send.max pass r).cwnd.val ≤
        (TcpEffect.hyAcked c.congestion ackSample c.send.max pass r).ssthresh.val := by
      rw [TcpLayerTopDataGeneralGoAdvCong.hyAcked_cwnd]
      rcases (TcpEffect.hyAcked_frame c.congestion ackSample c.send.max pass r).2 with same | ⟨lowered, _⟩
      · rw [same]; exact hss
      · rw [lowered]
    have hnfHy : (TcpEffect.hyAcked c.congestion ackSample c.send.max pass r).recovery ≠ .Fast := by
      rw [TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery]; exact hnf
    have hle := TcpLayerCubic.cubic_new_ack_slow_start_le _ _ _ _ _ _ _ _ _ run hnfHy hssHy
    rw [TcpLayerTopDataGeneralGoAdvCong.hyAcked_cwnd,
      TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss] at hle
    exact ⟨Or.inl hle, fun hlt => absurd hss (by omega)⟩
  · have hoff := TcpLayerTopDataGeneralGoAdvCong.hyAcked_of_le c.congestion ackSample c.send.max pass r
      (by omega)
    rw [hoff] at run
    exact TcpLayerTopCubicSync.cubic_hcw_bound hcs hft hntw hnf hpc hpcw hpss hpsm hcub hnew
      hnorec hnoep hes run hacked

/-- **The cwnd bound of a CUBIC advancing ACK outside fast recovery** (`CongestionStepOk`'s
CUBIC branch, RFC 9438 section 4): when the ACK grows cwnd, the new cwnd is at most one SMSS
above the old one or, in congestion avoidance, within the log's `W_est` bound; in congestion
avoidance it is also within the log's concave/convex bound. From the native call
(`adv_open_cubic_call`) and the row's CUBIC state against the log (`rowCubicSync`, through
`TcpLayerTopCubicSync.cubic_hcw_bound`). -/
theorem est_adv_cubic_cw_bound
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hsync : rowCubicSync c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state) (notSynReceived : c.state ≠ .SynReceived)
    (notTimeWait : c.state ≠ .TimeWait) (htailCong : c'.congestion = c2.congestion)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hestL : established inc.agreed inc.proto = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hAeq : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
      (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val) :
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg)).1) := by
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hmatch0.settings_sync.2.1
    rw [hcub_alg] at h
    exact h
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, hfastIff, -⟩ := hmatch0.cong_sync hft hestL
  have hno := fun h => hnf (hfastIff.mpr h)
  have hnorec : inRecovery inc.agreed (entries inc.log) = false := by
    cases hr : inRecovery inc.agreed (entries inc.log) with
    | false => rfl
    | true => exact absurd (Or.inl hr) hno
  have hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hr : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact absurd (Or.inr (by rw [hr]; rfl)) hno
  have hes : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)),
      (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
        (∀ t, e ≠ .timerExpired t) := by
    intro e he
    simp only [headEs, List.mem_append] at he
    rcases he with he | he
    · cases optRtt with
      | none => simp [optEntry] at he
      | some r => simp only [optEntry, List.mem_singleton] at he; subst he; simp
    · cases optUrg with
      | none => simp [optEntry] at he
      | some n => simp only [optEntry, List.mem_singleton] at he; subst he; simp
  rcases adv_open_cubic_call env hgo notSynReceived notTimeWait hlift hadv hcub_alg hnf hno_ent hncut with
    hkeepw | ⟨hss, hle⟩ | ⟨acked, ack', rtt', now', app, hrun', hacked⟩
  · intro hlt
    rw [htailCong, hkeepw.1] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  · intro _
    rw [htailCong]
    exact ⟨Or.inl hle, fun hlt => absurd hss (by omega)⟩
  · rw [htailCong]
    exact TcpLayerTopCubicSync.cubic_hcw_bound hsync hft notTimeWait hnf hpc
      hpcw hpss hpsm hcub hnew hnorec hnoep hes hrun' (hacked.trans_eq hAeq.symm)

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- On an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK `.Go` step
whose SEG.ACK does not pass SND.UNA, without `eceCut`, without `SameAckFirst` (for a segment
with no `<FIN>`, the only one `duplicate` handles),
keeping recovery (`c2.congestion.recovery = c.congestion.recovery`), and outside fast
recovery (`c.congestion.recovery ≠ .Fast`), `arrive_ack_with` leaves both `cwnd` and
`ssthresh` unchanged (`c2.congestion.cwnd = c.congestion.cwnd` and
`c2.congestion.ssthresh = c.congestion.ssthresh`). -/
theorem same_ack_no_eceCut_not_fast_cong_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {position : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok position)
    (unadvanced : position.val ≤ c.send.una.val)
    (hncut : ¬ eceCut c seg)
    (hquiet : position = c.send.una → ((seg.flags &&& arrive.FIN) != 0#u8) = false →
      ¬ SameAckFirst c seg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.ssthresh = c.congestion.ssthresh := by
  have notAdvanced : ¬ c.incarnation.send.una < position := fun advanced =>
    Nat.not_lt.mpr unadvanced (show c.send.una.val < position.val from advanced)
  have hopen' : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- one run of the proof per state; each reduces the state matches the same way
  rcases hopen' with h | h | h | h | h | h
  all_goals
    have hgo := (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => notAdvanced due.2)).1
    unfold arrive.Conn.accept_ack at hgo
    obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
    rw [← h] at hgo
    obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
    have hs1e : s1 = c.agreed.sack := by
      cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
    subst hs1e
    obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
    simp only [uncurry_apply_pair] at hgo
    have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
        self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.fin = c.send.fin ∧
        self1.agreed.ecn = c.agreed.ecn ∧ self1.state = c.state ∧
        self1.has_rx_ack_window = c.has_rx_ack_window ∧
        self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.iss = c.send.iss := by
      split at h1
      · obtain ⟨⟨r1, b_r1⟩, hr1, h1⟩ := bind_ok_inv h1
        have hr1e : r1 = c.congestion.recovery := by
          cases hk : c.congestion.recovery <;> rw [hk] at hr1 <;> exact (Prod.mk.inj (ok_inj hr1)).1.symm
        subst hr1e
        obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
        obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            ({ c with
                incarnation.state := c.incarnation.state,
                incarnation.agreed := { c.agreed with sack := c.agreed.sack },
                incarnation.send := { c.send with max_window := mw },
                incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
                recovery_exit := none } : conn.Conn B E)
            sack sack_len _ position hsacked hlim
        rw [hrun] at hing
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1ecn, e1cong, e1una, e1max, finKept, ecnKept, e1st, e1has, e1last, e1iss⟩ := hself1
    obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
    have hee : e = self1.agreed.ecn ∧ (b2 = true ↔ self1.agreed.ecn = .On) := by
      cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
    obtain ⟨hee1, hee2⟩ := hee
    subst hee1
    have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
        conn.Conn B E) = self1 := rfl
    obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
    rw [TcpLayerHas.has_eq] at hb3
    have hb3e := (ok_inj hb3).symm
    subst hb3e
    have hece : eceBlock c seg = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
      unfold eceBlock
      congr 1
      cases hk : b2
      · cases hc' : c.agreed.ecn
        · simp [ecnOn, hc']
        · exfalso
          have := hee2.mpr (by rw [ecnKept, hc'])
          rw [hk] at this; cases this
      · have := hee2.mp hk
        rw [ecnKept] at this
        simp [ecnOn, this]
    obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
    rw [hs1eta] at h2
    have hs2eq : self1 = self2 := by
      split at h2
      · rename_i hb
        have hbc : eceBlock c seg = true := hece.trans hb
        have hg : eceGuard c := by
          by_contra hng; exact hncut ⟨hbc, hng⟩
        have hg1 : self1.incarnation.send.una.val = self1.incarnation.send.iss.val ∨
            self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd self1.incarnation.send).val ≤ self1.incarnation.ecn.reduced_until.val := by
          change self1.send.una.val = self1.send.iss.val ∨ self1.send.una.val < self1.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val
          rw [e1una, e1iss, e1ecn, TcpLayerTier1.eceDataEnd_congr finKept e1max]
          exact hg
        obtain ⟨rg, -, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2
        exact (hg1.elim (fun e => rsame (UScalar.eq_of_val_eq e)) rg).symm
      · exact ok_inj h2
    subst hs2eq
    obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
    have hnoadv : ((self1.send.una < position) && (position <= self1.send.max)) = false := by
      rw [e1una]
      have noAdvance : ¬ c.send.una < position := notAdvanced
      simp [noAdvance]
    rw [hnoadv] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
      bind_ok] at h3
    have hmss1 : self1.congestion.mss.val ≤ 65535 := by rw [e1cong]; exact hwf.1
    have h3facts : self3.state = c.state ∧
        self3.congestion.cwnd = c.congestion.cwnd ∧
        self3.congestion.ssthresh = c.congestion.ssthresh ∧
        self3.congestion.recovery = c.congestion.recovery ∧
        self3.congestion.mss = c.congestion.mss := by
      split at h3
      · rename_i hd
        have hst3 : self3.state = c.state :=
          (TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ _ h3).2.1.trans e1st
        have hdv := hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
        have htxt : seg.text = 0#usize := hdv.1.1.1.2
        have hfl : c.send.una.val < c.send.max.val := by
          have := hdv.1.2; rw [e1max, e1una] at this; exact this
        obtain ⟨hw_moved, hw_same⟩ := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss1 h3
        have hfin0 : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by
          cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
          · rfl
          · simp [hx] at hd
        by_cases hw : self1.has_rx_ack_window = true ∧ self1.last_rx_ack_window = seg.window
        · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard self1.congestion self1.send.una := by
            intro hg
            apply hquiet (hdv.1.1.1.1.trans e1una) hfin0
            refine ⟨htxt, hfl, ⟨e1has.symm.trans hw.1, e1last.symm.trans hw.2, ?_⟩, ?_⟩
            · unfold TcpLayerTopCloseArriveCcSpec.DupFirstGuard at hg
              rw [e1cong, e1una] at hg; exact hg
            · have issued := hdv.2
              rw [e1iss, e1una] at issued
              exact ⟨issued, hfin0⟩
          obtain ⟨hq, -, -⟩ := hw_same hw.1 hw.2 hng
          have hcw : self3.congestion.cwnd = c.congestion.cwnd := by
            rw [hq.2.2.2.1 (by rw [e1cong]; exact hnf), e1cong]
          have hss : self3.congestion.ssthresh = c.congestion.ssthresh := by
            rw [(congrArg congestion.Congestion.ssthresh hq.1), e1cong]
          have hrec : self3.congestion.recovery = c.congestion.recovery := by
            rw [(congrArg congestion.Congestion.recovery hq.1), e1cong]
          have hms : self3.congestion.mss = c.congestion.mss := by
            rw [(congrArg congestion.Congestion.mss hq.1), e1cong]
          exact ⟨hst3, hcw, hss, hrec, hms⟩
        · have hmoved : self1.has_rx_ack_window = false ∨ self1.last_rx_ack_window ≠ seg.window := by
            cases hh : self1.has_rx_ack_window
            · exact Or.inl rfl
            · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
          have heq3 : self3 = self1 := (hw_moved hmoved).1 (by rw [e1cong]; exact hnf)
          rw [heq3, e1cong]
          exact ⟨e1st, rfl, rfl, rfl, rfl⟩
      · have heq3 : self3 = self1 := (ok_inj h3).symm
        rw [heq3, e1cong]
        exact ⟨e1st, rfl, rfl, rfl, rfl⟩
    obtain ⟨-, hcw3, hss3, hrec3, hms3⟩ := h3facts
    have hmss3 : self3.congestion.mss.val ≤ 65535 := by rw [hms3]; exact hwf.1
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have hentry : self4.state = self3.state ∧
        (self4.congestion = self3.congestion ∨
          ∃ row1 : conn.Conn B E, row1.congestion = self3.congestion ∧
            TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
              row1 row1.sacked self4.congestion) := by
      have keep (h : self4 = self3) : self4.state = self3.state ∧
          (self4.congestion = self3.congestion ∨
            ∃ row1 : conn.Conn B E, row1.congestion = self3.congestion ∧
              TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
                row1 row1.sacked self4.congestion) := by
        subst h; exact ⟨rfl, Or.inl rfl⟩
      split at h4
      · split at h4
        · split at h4
          · obtain ⟨row1, dup, -, -, -, kstate, kout⟩ :=
              TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong hmss3 h4
            obtain ⟨_, _, hrow1⟩ := dup.exists_shape
            have hrc : row1.congestion = self3.congestion := by rw [hrow1]
            exact ⟨kstate, kout.imp (fun h => by rw [h, hrc]) (fun h => ⟨row1, hrc, h⟩)⟩
          · exact keep (ok_inj h4).symm
        · exact keep (ok_inj h4).symm
      · exact keep (ok_inj h4).symm
    have hrest : c2.congestion = self4.congestion := by
      obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
      have e5 : self5.congestion = self4.congestion := by
        split at h5
        · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
          exact (TcpLayerTopDataGeneralGoReactCong.take_window_cong h5).1
        · rw [← ok_inj h5]
      obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
      have e6 : self6.congestion = self5.congestion := by
        split at h6
        · exact (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h6).1
        · rw [← ok_inj h6]
      obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
      obtain ⟨self7, h7, hgo⟩ := bind_ok_inv hgo
      have e7 : self7.congestion = self6.congestion ∧ self7.state = self6.state := by
        split at h7
        · obtain ⟨idl, w, hrun, -⟩ :=
            TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
          rw [hrun] at h7
          rw [← ok_inj h7]; exact ⟨rfl, rfl⟩
        · rw [← ok_inj h7]; exact ⟨rfl, rfl⟩
      obtain ⟨a1, -, -⟩ :=
        TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo
      exact a1.trans (e7.1.trans (e6.trans e5))
    rcases hentry.2 with hsame | ⟨row1, hrc, hsec⟩
    · rw [hrest, hsame]; exact ⟨hcw3, hss3⟩
    · exfalso
      obtain ⟨enone, -, -, -, efast, -⟩ := hsec
      rw [hrc, hrec3] at enone
      rw [← hrest, hkept, enone] at efast
      cases efast

/-- **An ACK of nothing new on the row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS on a row
that takes text): the row is FIN-WAIT-1 (`syn_una_iss_sync`; RFC 9293 section 3.10.4), our SYN is
in flight (ISS < SND.MAX <= ISS + 2: `iss_lt_max_of_slot`, `fw1_iss_max_le`), the row is outside
fast recovery (`takesText_iss_lt_una_of_fast`), and `arrive_ack_with` runs `accept_ack` alone,
counting no duplicate: it keeps the recovery state and starts no CUBIC epoch
(`fw1_iss_dup_cong`). -/
theorem fw1_iss_quiet_ack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {seg : Segment}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg seg)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) seg.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    c.state = .FinWait1 ∧ c.send.iss.val < c.send.max.val ∧
      c.send.max.val ≤ c.send.iss.val + 2 ∧ c.congestion.recovery ≠ .Fast ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have hfw1 : c.state = .FinWait1 := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui with e | e | e | e <;>
      rcases hest with h0 | h0 | h0 <;> rw [h0] at e <;> first | exact h0 | cases e
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inr (Or.inl hfw1)
  have hissMax : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6
      (by rw [hcs_nm]; simp) hmatch0
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  have hnf : c.congestion.recovery ≠ .Fast := fun hfast => by
    have := takesText_iss_lt_una_of_fast hRows hslot env hrec hest hfast
    omega
  obtain ⟨ack, lifted, unadvanced, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack0, step', c2', hstep', hl0, hout, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [lifted] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have hlo : c.send.una.val - c.send.max_window.val ≤ ack.val :=
    (TcpEffect.AckInside.of_out hout (by intro h; cases h)).window_low
  have hsd : c.send_cold.sack_dups.val < 3 := by
    have hnsyn : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
      change (sndState inc.agreed inc.proto).synAcked = false
      rw [(hmatch0.snd_sync hft hissMax).2.2.2.1, hui]; simp
    have hle := hrec.2.2.2.sack_dups_le hft
    rw [TcpLayerTopHandshakeSynRecvGoCong.sackDupAcks_zero_of_not_synAcked _ _ hnsyn] at hle
    omega
  obtain ⟨-, d_rec, -, -, -, -, d_ep⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) hgo (Or.inl hfw1) hui
      env.sacked env.cong env.max_lim env.una_le_max hmax2 lifted hlo unadvanced hsd
  exact ⟨hfw1, hissMax, hmax2, hnf, d_rec, d_ep.1⟩

end DischargedSubObligations

#print axioms adv_cc_ack_of_no_eceCut
#print axioms same_ack_no_eceCut_not_fast_cong_eq
end TcpLayerTopDataArriveQuietResidual
