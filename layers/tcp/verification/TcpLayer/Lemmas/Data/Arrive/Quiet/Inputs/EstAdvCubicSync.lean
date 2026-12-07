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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe.ZwpOfProbeSync
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataArriveQuiet (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow
  effNow_route_eq una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords SavedEst LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietInputs

/-- When `ce = true → arvCe = true` and `arvCe = true → c.agreed.ecn = .On → ce = true`,
`(ce && ecnOn c)` agrees with `(arvCe && ecnOn c)`. -/
theorem ce_and_ecnOn_eq {B E : Type} (c : conn.Conn B E) {ce arvCe : Bool}
    (hfwd : ce = true → arvCe = true)
    (hback : arvCe = true → c.agreed.ecn = .On → ce = true) :
    (ce && ecnOn c) = (arvCe && ecnOn c) := by
  cases hecn : c.agreed.ecn with
  | Off =>
    simp [ecnOn, hecn]
  | On =>
    simp only [ecnOn, hecn, Bool.and_true]
    cases h1 : ce <;> cases h2 : arvCe
    · rfl
    · exact absurd (hback h2 hecn) (by simp [h1])
    · exact absurd (hfwd h1) (by simp [h2])
    · rfl

/-- Moving a row's clock forward preserves `RowRecovery` against the same incarnation. -/
theorem rowRecovery_of_now_bump {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64} (h : RowRecovery row inc) :
    RowRecovery { row with now := now' } inc :=
  TcpLayerTopRowRecovery.rowRecovery_frame h [] (by rr_parts_by []) TcpLayerTopRowRecovery.RFld.all
    (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f) (by rr_fields)

/-- Moving a row's clock forward preserves `RowPathCong` against the same incarnation. -/
theorem rowPathCong_of_now_bump {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64} (h : RowPathCong row inc) :
    RowPathCong { row with now := now' } inc :=
  ⟨h.path_sync, h.mss_path, h.path_floor⟩

/-- Moving a row's clock forward preserves `RowSackCong` against the same incarnation. -/
theorem rowSackCong_of_now_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (h : RowSackCong lwE row inc) :
    RowSackCong lwE { row with now := now' } inc :=
  ⟨h.sack_board, h.sack_right, h.sack_above, h.sack_hist, h.sack_crossed, h.first_owed⟩

/-- Moving a row's clock forward preserves `SavedEst` against the same record list. -/
theorem savedEst_of_now_bump {Bf Rn : Type} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now' : U64} (h : SavedEst row L) (hle : row.now.val ≤ now'.val) :
    SavedEst { row with now := now' } L :=
  fun st ftw sv pre prev inc hsv hL =>
    let h0 := h st ftw sv pre prev inc hsv hL
    ⟨h0.1, h0.2.mono hle⟩

/-- Moving a row's clock forward preserves `RowRecords` against the same incarnation. -/
theorem rowRecords_of_now_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (h : RowRecords lwE row inc) (hle : row.now.val ≤ now'.val) :
    RowRecords lwE { row with now := now' } inc :=
  ⟨rowRecovery_of_now_bump h.1,
    TcpLayerTopChallengeWire.rowReads_of_now_bump h.2.1 hle,
    rowPathCong_of_now_bump h.2.2.1,
    rowSackCong_of_now_bump h.2.2.2⟩

/-- Moving a row's clock forward preserves `LastRecords` against the same record list. -/
theorem lastRecords_of_now_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {L : List (Inc Msg)} {now' : U64}
    (h : LastRecords lwE row L) (hle : row.now.val ≤ now'.val) :
    LastRecords lwE { row with now := now' } L :=
  ⟨fun inc hlast => rowRecords_of_now_bump (h.last inc hlast) hle,
    savedEst_of_now_bump h.saved hle⟩

variable {M Bf Rn Rw Ow : Type}

/-- Bumping slot `at_`'s row clock to `now'` while keeping all other slots and
all `cs` records preserves `RecordsInv`. -/
theorem recordsInv_of_now_bump
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now' : U64}
    (hold : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hle : row.now.val ≤ now'.val)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := now' })) :
    RecordsInv laws s' cs :=
  TcpLayerTopRowsInvPlus.recordsInv_step hold count other (fun _ _ => rfl) hslot at_row
    (fun hlast => lastRecords_of_now_bump hlast hle)

/-- Observational row-table equality (`TcpObsEq`) preserves `RecordsInv`. -/
theorem recordsInv_of_obsEq
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {a b : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hobs : TcpObsEq mem a b) (hrec : RecordsInv laws b cs) :
    RecordsInv laws a cs := by
  intro i row ⟨n, hcnt, hi, hrow⟩
  exact hrec i row ⟨n, hobs.2.1.symm.trans hcnt, hi, (hobs.2.2 i).symm.trans hrow⟩

/-- Observational row-table equality (`TcpObsEq`) preserves `TcpTopInvPlus`. -/
theorem tcpTopInvPlus_of_obsEq
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {a b : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hobs : TcpObsEq mem a b) (hRel : TcpTopInvPlus mem laws config key b l h) :
    TcpTopInvPlus mem laws config key a l h := by
  obtain ⟨cs, hR, hRows, hNb, hDue, hRec⟩ := hRel.witness_records
  obtain ⟨relA, rowsA, nbA, dueA⟩ :=
    tcpTopRel_of_obsEq_with_records hobs hRel.toRel hR hRows hNb hDue
  exact ⟨relA.kept, relA.clock_inv, relA.host_queue,
    ⟨cs, hR, ⟨rowsA, recordsInv_of_obsEq hobs hRec⟩, nbA, dueA⟩, relA.no_wire_close, relA.no_rtt_cleared, relA.open_first⟩

section OpenGoUniversal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Bundled per-row facts read off `RowRecords` (`RowsInvPlus`) and `TcpTopRel`
for any `IsOpenDataState` row. -/
structure OpenGoRecordsBundle (_s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (now : U64) (at_ : Usize) (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (net : Network) (bts : Bytes) (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) : Prop where
  w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate
  ecn_off_quiet : c.agreed.ecn = .Off → c.ecn.ece_owed = false
  ecn_may_mark : eceCut c sg → ecnMayMark inc.proto = true
  ka_off_probes : c.keep_alive_ms = seq.FAR → c.probes_unanswered = 0#u8
  probe_sync : TcpLayerTopDataGeneralGoProcProbe.ProbeSync c inc
  routes_empty : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none
  smss_cap : established inc.agreed inc.proto = true →
    arv.returnRoute = none →
    ∀ (ceHon : Bool) (samp : Option UInt32) (optRtt optUrg : Option Nat) (q : List UInt32),
      c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
          headEs c.now.val optRtt optUrg)
  newreno : c.send.iss.val < c.send.max.val →
    ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1
  limited : established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1 = none →
    dupAcks inc.agreed (entries inc.log) < 3 →
    limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val
  old_deadlines : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).clock l now) →
    ∀ idx r, inc.proto[idx]? = some (.received r) →
      needsAck inc.agreed (inc.proto.take idx) r = true →
      r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
      (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
      AckDeferredBelow l (slotRecordId at_ c) r

/-- Unconditional discharge of `OpenGoRecordsBundle` from `RowRecords` and `TcpTopRel`. -/
theorem open_go_records_bundle {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (hnet : network inc.pair = some net)
    (hsyn : arv.segment.header.flags.syn = false) :
    OpenGoRecordsBundle (config := config) (key := key)
      s l now at_ c inc net bts arv m sg := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0
    · exact open_data_has_four_tuple h0
    all_goals (rw [h0]; trivial)
  have hne : c.state ≠ .Closed ∧ c.state ≠ .TimeWait ∧ c.state ≠ .Listen ∧
      c.state ≠ .SynReceived ∧ c.state ≠ .SynSent := by
    rcases hst with h0 | h0 | h0
    · exact open_data_state_ne h0
    all_goals (rw [h0]; simp)
  have hroutes := routes_of_rel hrel hR hcs_nm hmatch0
  refine
    { w_rtt_contained := hrec.1.rto_est_sync hft
      ecn_off_quiet := hrec.2.1.ecn_off_quiet hft
      ecn_may_mark := fun hcut => by
        have hon : c.agreed.ecn = .On := by
          have hb := hcut.1
          unfold eceBlock ecnOn at hb
          cases he : c.agreed.ecn <;> simp [he] at hb
          rfl
        exact hrec.2.1.ecn_may_mark hft hne.2.2.2.2
          (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hne.2.2.2.1) hon
      ka_off_probes := hrec.2.1.ka_off_probes hft
      probe_sync := hrec.2.1.probe_sync
      routes_empty := hroutes
      smss_cap := fun hestL hrr ceHon samp optRtt optUrg q =>
        hcap_open config.receive_bytes key net
          (xOf := fun q0 => openRx c c.now.val bts arv .process ceHon q0 samp)
          m optRtt hmatch0 hrec.2.2.1 hroutes hft hne.2.1 hne.2.2.2.2 hestL hnet
          (fun _ => hsyn) (fun _ => hrr) q optUrg
      newreno := hrec.1.newreno hft
      limited := hrec.1.limited_sync hft
      old_deadlines := old_ack_deadlines hrel hR hRows hslot hne.1 hcs_nm hmatch0 }

/-- Outside `FinWait1` (`Established`, `FinWait2`, `CloseWait`), `SND.UNA = ISS` is
impossible, so settled crossing options while `SND.UNA = ISS` holds vacuously. -/
theorem open_go_settled_of_not_finWait1 {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hnfw1 : c.state ≠ .FinWait1) :
    c.send.una = c.send.iss →
      crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
  fun hu => absurd hu (una_ne_iss_of_not_finWait1 hRows hslot hst hnfw1)

end OpenGoUniversal

section EstablishedDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Once `Fld.snd_sync` holds on `procInc inc [Entry.received x m]` for a non-`TimeWait`
row whose SYN is acknowledged (`ISS < SND.UNA ≤ SND.MAX`), `adoptedZero` on
`inc.proto ++ [.received x]` agrees with `c'.send.window = 0#u64`. -/
theorem adoptedZero_of_snd_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c' : conn.Conn B E} {l1 : List (CallsEv Msg)} {nm' : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hsnd1 : Fld.snd_sync.holds lwB lwE l1 nm' c'
      (procInc inc [Entry.received x m]))
    (hft' : HasFourTuple c'.state) (hnot_tw : c'.state ≠ .TimeWait)
    (hiu' : c'.send.iss.val < c'.send.una.val)
    (hum' : c'.send.una.val ≤ c'.send.max.val) :
    adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔ c'.send.window = 0#u64 := by
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
  have hss := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
  rw [hp1, ha1] at hss
  have hsa_t : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu'
  have hwnd_some :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed
      (inc.proto ++ [.received x]) hsa_t
  cases hw : (sndState inc.agreed (inc.proto ++ [.received x])).wnd with
  | none => rw [hw] at hwnd_some; cases hwnd_some
  | some w =>
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
    have hadz : adoptedZero inc.agreed (inc.proto ++ [.received x]) =
        (c'.send.window.val == 0) := by
      unfold adoptedZero effectiveWindow
      dsimp only
      rw [hw]
      simp only [Option.map_some, Option.any_some]
      rw [hw_eq]
    rw [hadz]
    constructor
    · intro hz
      have hzv : c'.send.window.val = 0 := by simpa using hz
      exact UScalar.eq_of_val_eq hzv
    · intro hz
      rw [hz]; rfl

end EstablishedDischarges

section EstablishedProcOut

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional bound `c.send_cold.loss_flight ≤ 1073741821` for any established row in
fast recovery, read from the active loss episode's detection prefix in `HostReads`. -/
theorem est_adv_saved_loss_flight {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hfast : c.congestion.recovery = .Fast) :
    c.send_cold.loss_flight.val ≤ 1073741821 := by
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  obtain ⟨_, _, _, _, _, fastEq, recovery, episodeSync, _⟩ := hmatch0.cong_sync hft hestL
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fastEq.mp hfast with recovering | episode
    · exact recovery recovering
    · exact episode
  obtain ⟨ep, recorded⟩ := Option.isSome_iff_exists.mp active
  have saved := (episodeSync ep recorded).2.1
  obtain ⟨before, _, _, occurrence, readFlight⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.lossEpisode_flight_source inc.agreed (entries inc.log) recorded
  obtain ⟨_, log⟩ := TcpProtoSpec.SendStream.prefixes_split occurrence
  obtain ⟨net0, _, _, endpoint⟩ := valid
  have wire := endpoint.2.2.2.2.1
  have beforeEvents : ∀ pe ∈ withPrefix (proj before),
      EventOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed pe := by
    intro pe member
    apply wire.2.2.2.2.2.2.2.2.2.2
    rw [log, TcpProtoSpec.SendStream.proj_append]
    exact TcpProtoSpec.SendStream.withPrefix_append_mem member
  rw [← saved, readFlight]
  unfold flightSize
  dsimp only
  split
  · rename_i selected
    have width := TcpLayerTopDataUserHelpers.sndFlight_le_window_max_of_eventOk beforeEvents
      selected
    have control : (if (ourFinSeq (proj before)).isSome then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact width.trans (by omega)
  · omega

/-- Advance the CUBIC epoch across the ordinary ACK record or show that fast
recovery kept the epoch inactive. -/
theorem est_adv_cubic_sync {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (last : cs (slotRecordId at_ c) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (state : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (issued : c.send.iss.val < c.send.una.val)
    (establishedOld : established inc.agreed inc.proto = true)
    (establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true)
    (go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advances : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (noEntry : ¬ advEntered c c2 ack) (noCut : ¬ eceCut c sg)
    (congestion : c'.congestion = c2.congestion) (cc : c'.cc = c2.cc)
    (algorithm : c'.settings.algorithm = c.settings.algorithm)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = ack)
    (unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    rowCubicSync c' (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
      [.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩]))) := by
  have four : HasFourTuple c.state := state.hasFourTuple
  have live : c.state ≠ .TimeWait := state.takesText.ne_timeWait
  have notSynReceived : c.state ≠ .SynReceived := state.takesText.ne_synReceived
  have limit := env.una_le_max.trans_lt env.max_lim
  by_cases fast : c.congestion.recovery = .Fast
  · have saved := est_adv_saved_loss_flight reads last matched four establishedOld fast
    have sum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have maximum := env.max_lim
      have bound : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      rw [bound] at maximum
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) env.sacked limit env.cong
        notSynReceived live issued go lifted advances within fast env.cold sum
    intro _ _ active
    rw [cc] at active
    exact ((matched.cubic_sync four live (epoch active)).2.2.1 fast).elim
  have quiet : c2.congestion.recovery ≠ .Fast := fun h => noEntry ⟨h, fun ⟨h0, _⟩ => fast h0⟩
  obtain ⟨⟨old, oldRecord, oldWindow, oldThreshold, oldMss⟩, _, _, _, _, syncFast, _⟩ :=
    matched.cong_sync four establishedOld
  have noLoss := fun h => fast (syncFast.mpr h)
  have noRecovery : inRecovery inc.agreed (entries inc.log) = false := by
    cases recovery : inRecovery inc.agreed (entries inc.log)
    · rfl
    · exact (noLoss (Or.inl recovery)).elim
  have noEpisode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases episode : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact (noLoss (Or.inr (by rw [episode]; rfl))).elim
  have counted : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
      (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
    rw [unaRx, env.snd_una]
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat advances.le (by have := env.flight_le; omega)
  have newAck : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32, counted, Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have enable : c.settings.algorithm = .Cubic → cubicOn (entries inc.log) = true := by
    intro cubic
    have read := matched.settings_sync.2.1
    rw [cubic] at read
    exact read
  let head : List (Entry Msg) := headEs x.t optRtt optUrg
  let record : Entry Msg :=
    .congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  let inc' := procInc inc (Entry.received x m :: (head ++ [record]))
  have quietHead (e : Entry Msg) (member : e ∈ head) :
      (∀ y n, e ≠ .received y n) ∧ (∀ k cv, e ≠ .congestion k cv) ∧
      (∀ k, e ≠ .timerExpired k) ∧ (∀ k cv, e ≠ .idleRestart k cv) := by
    obtain ⟨kind, noRecord⟩ :=
      TcpLayerTopDataGeneralGoAdvCong.headEs_quiet3 x.t optRtt optUrg e member
    rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact (noRecord _ _ rfl).elim
  have beforeRecord : congestionNow (entries inc.log ++ Entry.received x m :: head) = some old := by
    rw [show entries inc.log ++ Entry.received x m :: head =
        (entries inc.log ++ [Entry.received x m]) ++ head by simp,
      TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong _ head
        (fun e member => (quietHead e member).2.1) (fun e member => (quietHead e member).2.2.2),
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact oldRecord
  have log : entries inc'.log = (entries inc.log ++ Entry.received x m :: head) ++ [record] := by
    rw [show inc' = procInc inc (Entry.received x m :: (head ++ [record])) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    simp [List.append_assoc]
  have establishedNew : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log, show (entries inc.log ++ Entry.received x m :: head) ++ [record] =
        (entries inc.log ++ [Entry.received x m]) ++ (head ++ [record]) by simp]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react
    · intro e member
      rcases List.mem_append.mp member with headMember | tailMember
      · simp only [head, headEs, List.mem_append] at headMember
        rcases headMember with sample | urgent
        · cases optRtt with
          | none => simp [optEntry] at sample
          | some rtt => exact Or.inl ⟨x.t, rtt, List.mem_singleton.mp sample⟩
        · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg x.t e urgent
      · have eq := List.mem_singleton.mp tailMember
        exact Or.inr (Or.inr (Or.inl ⟨_, _, eq⟩))
    · rw [TcpProtoSpec.SendStream.proj_append]
      exact establishedRx
  have retained : c'.congestion.recovery ≠ .Fast := by rwa [congestion]
  change rowCubicSync c' inc'
  rcases TcpLayerTopDataGeneralGoAdvCongCc.adv_open_epoch (runsLaw laws) env.sacked limit env.cong
      notSynReceived live env.next_lim env.send_shift go lifted advances within fast quiet env.cold
      noCut with ⟨epoch, window⟩ | ⟨reno, epoch⟩ | ⟨hoff, -, -⟩ | ⟨bytes, cubic, bound, ack', rtt, now', app, call⟩
  · exact TcpLayerTopCubicSync.rowCubicSync_ack_record (inc' := inc') (t := x.t)
      matched.cubic_sync four live fast retained
      oldRecord oldWindow oldThreshold oldMss enable newAck noRecovery noEpisode
      (fun e member => ⟨(quietHead e member).1, (quietHead e member).2.1, (quietHead e member).2.2.1⟩)
      beforeRecord rfl log establishedNew algorithm iss (by rw [una]; exact advances.le)
      (by rw [una]; omega)
      (Or.inl ⟨by rw [cc]; exact epoch, by rw [congestion]; exact window⟩)
  · exact TcpLayerTopCubicSync.rowCubicSync_ack_record (inc' := inc') (t := x.t)
      matched.cubic_sync four live fast retained
      oldRecord oldWindow oldThreshold oldMss enable newAck noRecovery noEpisode
      (fun e member => ⟨(quietHead e member).1, (quietHead e member).2.1, (quietHead e member).2.2.1⟩)
      beforeRecord rfl log establishedNew algorithm iss (by rw [una]; exact advances.le)
      (by rw [una]; omega)
      (Or.inr (Or.inl ⟨reno, by rw [cc]; exact epoch⟩))
  · exact TcpLayerTopCubicSync.rowCubicSync_of_epoch_false (by rw [cc]; exact hoff)
  · exact TcpLayerTopCubicSync.rowCubicSync_ack_record (inc' := inc') (t := x.t)
      matched.cubic_sync four live fast retained
      oldRecord oldWindow oldThreshold oldMss enable newAck noRecovery noEpisode
      (fun e member => ⟨(quietHead e member).1, (quietHead e member).2.1, (quietHead e member).2.2.1⟩)
      beforeRecord rfl log establishedNew algorithm iss (by rw [una]; exact advances.le)
      (by rw [una]; omega)
      (Or.inr (Or.inr ⟨bytes, ack', rtt, now', app, cubic,
        by rw [congestion, cc]; exact call, by rwa [counted]⟩))

theorem adv_open_fields {P : Fld → Prop} (haor : P .ack_owed_read)
    (h1 : P .cong_sync) (h2 : P .ecn_sync) (h3 : P .owed_sync) (h4 : P .alive_sync)
    (h5 : P .tw_retransmit_clear) (h6 : P .settings_reads) (h7 : P .crossing_offers)
    (h8 : P .kept_fin_backed) (h9 : P .syn_recv_crossing_offer) (cubic : P .cubic_sync)
    (h10 : P .early_fin_below_edge) (hsc : P .stream_closed) (hsato : P .syn_ack_ts_offer) :
    ∀ f : Fld, f ≠ .snd_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
      f ≠ .receive_mss_ok → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_reopen_log → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max → f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack →
      f ≠ .syn_probe_unanswered →
      f ≠ .sent_le_now → f ≠ .fin_sent_iff → f ≠ .no_abort_call → f ≠ .fin_called_iff →
      f ≠ .settings_sync → f ≠ .path_room → f ≠ .our_syns_ws → f ≠ .rx_ack_window_sync →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_owed_rst →
      f ≠ .listening_eq → f ≠ .phase_eq →
      f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync →
      f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor → f ≠ .state_sync →
      f ≠ .live_sync → f ≠ .agreed_sync → f ≠ .ts_sync → f ≠ .ack_timer_unacked →
      f ≠ .no_pending_obl → f ≠ .ack_allowance_sync → f ≠ .sent_before →
      f ≠ .rto_sync → f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
      f ≠ .last_send_rto → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest →
      P f := by
  intro f
  cases f <;> intros <;> first | assumption | contradiction

end EstablishedProcOut

/-! ## Section 5: Quiet arrival producers -/

/-- Strengthened `DataQuietGoStep` furnished on the `TcpTopInvPlus` take path:
additionally carries `RowRecords (runsLaw laws) c inc`, `arv.segment = takeSeg hdec`,
`arv.ce = true → c.agreed.ecn = .On → ce = true`, and `arv.returnRoute = none`. -/
def DataQuietGoPlusStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    arv.segment = takeSeg hdec →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (ce = true → arv.ce = true) →
    (arv.ce = true → c.agreed.ecn = .On → ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment ≠ .rejectSendAck →
    rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    -- the SACK blocks the run hands the ACK check: the decoded options' blocks, or none when
    -- SACK is off or the segment carries none (`TcpLayerTopCloseArriveClosingGo.runSack_arg`)
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c') →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

section Producers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Phase 2 `DataArrive` obligation over `TcpTopInvPlus` (parallel to `CloseInputs` in
`tcp_meets_rfc_plus_of_close_plus`). -/
def DataArrivePlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl),
    TcpTopInvPlus mem laws config key s l h →
    IsPhase2Arrival mem s b →
    ArriveObl mem laws config key s l h now b

end Producers

#print axioms ce_and_ecnOn_eq
#print axioms rowRecovery_of_now_bump
#print axioms rowPathCong_of_now_bump
#print axioms rowSackCong_of_now_bump
#print axioms savedEst_of_now_bump
#print axioms rowRecords_of_now_bump
#print axioms lastRecords_of_now_bump
#print axioms recordsInv_of_now_bump
#print axioms recordsInv_of_obsEq
#print axioms tcpTopInvPlus_of_obsEq
#print axioms open_go_records_bundle
#print axioms open_go_settled_of_not_finWait1
#print axioms adoptedZero_of_snd_sync
#print axioms est_adv_saved_loss_flight
end TcpLayerTopDataArriveQuietInputs
