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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.RtoMs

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
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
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

/-- **SND.UNA past ISS on a row whose ACK keeps its state** (`AdvKept`): on ESTABLISHED by
`RowsInv.syn_una_iss_sync` (`peerFin_iss_lt_una_of_not_finWait1`), on FIN-WAIT-1 by `TextAckKept`. -/
theorem advKept_iss_lt_una {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg)
    (hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg) :
    c.send.iss.val < c.send.una.val := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hk.textIss_of hni
  rcases hk.1 with hE | hF
  · exact TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env
      (by simp [IsOpenDataState, hE]) (by rw [hE]; intro h0; cases h0)
  · exact hkiss (by rw [hF]; intro h0; cases h0)

/-- The finite retransmission deadline after a same ACK covers the last send. -/
theorem same_ack_rtimer_armed_of_finite {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hiu : c.send.iss.val < c.send.una.val) :
    core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) ≠ seq.FAR →
    c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val : Rat) := by
  intro finite _ hfl t0 r0 hls
  have deadlineLt : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val <
      seq.FAR.val :=
    lt_of_le_of_ne (TcpLayerTopTimersTickRow.u64_val_le_far _)
      (fun equal => finite (UScalar.eq_of_val_eq equal))
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
    TcpEffect.rtoMs_val] at deadlineLt
  have hclock : c.now.val + c.rtt.rto.val < seq.FAR.val := by
    simp only [conn.Conn.rtt] at *; omega
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  obtain ⟨e, he, rfl⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ hls
  have het : e.time ≤ c.now.val := htime e he
  have hss0 := hmatch0.snd_sync hft (Nat.lt_trans hiu hfl)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) = true :=
    TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hss0.1]; rfl)
      hss0.2.1 hss0.2.2.1 hfl env.flight_le
  have hr0_le : r0 ≤ (c.rtt.rto.val : Rat) := by
    exact (hmatch0.last_send_rto hft hestL _ _ _ hout hls).trans (hmatch0.rto_sync hft).1
  have hsat : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val =
      c.now.val + c.rtt.rto.val := by
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpEffect.rtoMs_val]
    have : min c.rtt.rto.val seq.FAR.val = c.rtt.rto.val := Nat.min_eq_left (by omega)
    rw [this]; exact Nat.min_eq_left (by omega)
  rw [hsat]
  have het' : (e.time : Rat) ≤ (c.now.val : Rat) := by exact_mod_cast het
  have hcast : ((c.now.val + c.rtt.rto.val : Nat) : Rat) = (c.now.val : Rat) + (c.rtt.rto.val : Rat) := by
    exact_mod_cast rfl
  rw [hcast]
  linarith

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- Native readback of `c2.retrans` and `c2.outstanding_since` across `arrive_ack_with` on a
`.Go` step of an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose
SEG.ACK (lifted to `a`) does not pass SND.UNA: the same ACK or an old one
(`hlift : seq.lift_seq c.send.una seg.ack = ok a`, `a ≤ SND.UNA`):
- if `c.send.window = 0#u64 ∨ c2.send.window = 0#u64`, Step 5 runs `zwp_acked`, so
  `c2.retrans.una_since = c.now`, `c2.retrans.probe_since = seq.FAR`,
  `c2.retrans.r1_advised = false`, and `c2.outstanding_since = c.now`;
- if `c.send.window ≠ 0#u64 ∧ c2.send.window ≠ 0#u64`, neither Step 4 nor Step 5 runs `zwp_acked`,
  so `c2.retrans = c.retrans` and `c2.outstanding_since = c.outstanding_since`.
`after_ack` keeps both on every `.Go` (`after_ack_go_rk`). -/
theorem same_ack_retrans_walk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    (c.send.iss.val < c.send.una.val →
      (c.send.window = 0#u64 ∨ c2.send.window = 0#u64) →
      c2.retrans.una_since = c.now ∧ c2.retrans.probe_since = seq.FAR ∧
      c2.retrans.r1_advised = false ∧ c2.outstanding_since = c.now) ∧
    (c.send.window ≠ 0#u64 → c2.send.window ≠ 0#u64 →
      c2.retrans = c.retrans ∧ c2.outstanding_since = c.outstanding_since) ∧
    (c.send.una.val ≤ c.send.iss.val →
      c2.retrans.una_since = c.retrans.una_since ∧
      c2.retrans.r1_advised = c.retrans.r1_advised ∧
      c2.outstanding_since = c.outstanding_since ∧
      (c2.send.window = 0#u64 → c2.retrans.probe_since = seq.FAR)) := by
  have hopen' : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- SEG.ACK does not pass SND.UNA
  have hna : ¬ (c.incarnation.send.una < a) := fun h =>
    absurd (show c.send.una.val < a.val from h) (Nat.not_lt.mpr hle)
  -- one run of the proof per state; each reduces the state matches the same way
  rcases hopen' with h | h | h | h | h | h
  all_goals
    have hgo := (TcpEffect.accept_of_go_not_due iR iM eR eM hgo hlift (fun due => hna due.2)).1
    unfold arrive.Conn.accept_ack at hgo
    obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
    -- the TIME-WAIT match: not TIME-WAIT
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
    rw [← h] at hgo
    obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
    have hs1e : s1 = c.agreed.sack := by
      cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
    subst hs1e
    obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
    simp only [uncurry_apply_pair] at hgo
    have rk1 : RetKeep c self1 := by
      split at h1
      · obtain ⟨⟨r0, b0⟩, hr0, h1⟩ := bind_ok_inv h1
        have hr0e : r0 = c.congestion.recovery := by
          cases hk : c.congestion.recovery <;> rw [hk] at hr0 <;> exact (Prod.mk.inj (ok_inj hr0)).1.symm
        subst hr0e
        simp only [uncurry_apply_pair] at h1
        obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
        obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            ({ c with
                incarnation.state := c.incarnation.state,
                incarnation.agreed := { c.agreed with sack := c.agreed.sack },
                incarnation.send := { c.send with max_window := mw },
                incarnation.congestion := { c.congestion with recovery := c.congestion.recovery },
                recovery_exit := none } : conn.Conn B E)
            sack sack_len _ a hsacked hlim
        rw [hrun] at hing
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
    have hee1 : e = self1.agreed.ecn := by
      cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
    subst hee1
    have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
        conn.Conn B E) = self1 := rfl
    obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
    rw [TcpLayerHas.has_eq] at hb3
    have hb3e := (ok_inj hb3).symm
    subst hb3e
    obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
    rw [hs1eta] at h2
    have rk2 : RetKeep c self2 := by
      split at h2
      · exact rk1.trans (handle_ece_rk h2)
      · rw [← ok_inj h2]; exact rk1
    obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
    have hnoadv : ((self2.send.una < a) && (a <= self2.send.max)) = false := by
      have hna2 : ¬ (c.send.una < a) := hna
      rw [rk2.2.2.2.2.1]
      simp only [hna2, decide_false, Bool.false_and]
    rw [hnoadv] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq,
      bind_ok] at h3
    have rk3 : RetKeep c self3 := by
      split at h3
      · exact rk2.trans (duplicate_rk h3)
      · rw [← ok_inj h3]; exact rk2
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have rk4 : RetKeep c self4 := by
      split at h4
      · split at h4
        · split at h4
          · exact rk3.trans (enter_sack_recovery_rk h4)
          · rw [← ok_inj h4]; exact rk3
        · rw [← ok_inj h4]; exact rk3
      · rw [← ok_inj h4]; exact rk3
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have h5_keep : self5.now = c.now ∧ self5.send.iss = c.send.iss ∧ self5.send.una = c.send.una ∧
        (self5.send.window ≠ 0#u64 → self5.retrans = c.retrans ∧
          self5.outstanding_since = c.outstanding_since) ∧
        (c.send.una.val ≤ c.send.iss.val →
          { self5.retrans with probe_since := seq.FAR } = { c.retrans with probe_since := seq.FAR } ∧
          self5.outstanding_since = c.outstanding_since) := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        obtain ⟨clock, iss, una, kept, beforeSyn⟩ := take_window_rk h5
        have oldIss := rk4.2.2.2.2.2.2.2.2
        have oldUna := rk4.2.2.2.2.1
        refine ⟨clock.trans rk4.2.2.1, iss.trans oldIss, una.trans oldUna, ?_, ?_⟩
        · intro nonzero
          obtain ⟨r, o⟩ := kept nonzero
          exact ⟨r.trans rk4.1, o.trans rk4.2.1⟩
        · intro unacked
          obtain ⟨r, o⟩ := beforeSyn (by rw [oldUna, oldIss]; exact unacked)
          rw [rk4.1] at r
          exact ⟨r, o.trans rk4.2.1⟩
      · rw [← ok_inj h5]
        exact ⟨rk4.2.2.1, rk4.2.2.2.2.2.2.2.2, rk4.2.2.2.2.1, fun _ => ⟨rk4.1, rk4.2.1⟩,
          fun _ => ⟨by rw [rk4.1], rk4.2.1⟩⟩
    obtain ⟨clock, iss, una, kept, beforeSyn⟩ := h5_keep
    obtain ⟨self6, h6, tail⟩ := bind_ok_inv hgo
    have e6 : self6.send = self5.send ∧
        (c.send.iss.val < c.send.una.val →
          (c.send.window = 0#u64 ∨ self6.send.window = 0#u64) →
          self6.retrans.una_since = c.now ∧ self6.retrans.probe_since = seq.FAR ∧
          self6.retrans.r1_advised = false ∧ self6.outstanding_since = c.now) ∧
        (c.send.window ≠ 0#u64 → self6.send.window ≠ 0#u64 →
          self6.retrans = c.retrans ∧ self6.outstanding_since = c.outstanding_since) ∧
        (c.send.una.val ≤ c.send.iss.val →
          self6.retrans.una_since = c.retrans.una_since ∧
          self6.retrans.r1_advised = c.retrans.r1_advised ∧
          self6.outstanding_since = c.outstanding_since ∧
          (self6.send.window = 0#u64 → self6.retrans.probe_since = seq.FAR)) := by
      rw [rk4.2.2.2.2.2.2.1] at h6
      split at h6
      · rename_i zero
        have zw : c.send.window = 0#u64 ∨ self5.send.window = 0#u64 := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq] using zero
        by_cases acked : c.send.iss.val < c.send.una.val
        · obtain ⟨_, run, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM self5
            (by rw [iss, una]; exact acked)
          rw [run] at h6
          rw [← ok_inj h6]
          exact ⟨rfl, fun _ _ => ⟨clock, rfl, rfl, clock⟩,
            fun old new => (zw.elim old new).elim, fun early => (Nat.not_le_of_gt acked early).elim⟩
        · have unacked := Nat.le_of_not_gt acked
          obtain ⟨_, run, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_before_syn_ack iR iM eR eM self5
            (by rw [iss, una]; exact unacked)
          rw [run] at h6
          rw [← ok_inj h6]
          obtain ⟨r, o⟩ := beforeSyn unacked
          have hr_una := congrArg conn.RetransLimits.una_since r
          have hr_r1 := congrArg conn.RetransLimits.r1_advised r
          exact ⟨rfl, fun early => (acked early).elim, fun old new => (zw.elim old new).elim,
            fun _ => ⟨hr_una, hr_r1, o, fun _ => rfl⟩⟩
      · rename_i nonzero
        rw [← ok_inj h6]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at nonzero
        obtain ⟨r, o⟩ := kept nonzero.2
        exact ⟨rfl, fun _ hz => (hz.elim nonzero.1 nonzero.2).elim, fun _ _ => ⟨r, o⟩,
          fun _ => ⟨congrArg conn.RetransLimits.una_since r, congrArg conn.RetransLimits.r1_advised r,
            o, fun zero => (nonzero.2 zero).elim⟩⟩
    obtain ⟨b4, -, tail⟩ := bind_ok_inv tail
    obtain ⟨self7, h7, after⟩ := bind_ok_inv tail
    have e7 : self7.retrans = self6.retrans ∧ self7.outstanding_since = self6.outstanding_since ∧
        self7.send = self6.send := by
      split at h7
      · obtain ⟨idl, w, run, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
        rw [run] at h7
        rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
      · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨a_ret, a_os, a_send⟩ := after_ack_go_rk after
    rw [a_ret, a_os, a_send, e7.1, e7.2.1, e7.2.2]
    exact e6.2

/-- Unconditional `CrossingAckCompatible` on any `IsOpenDataState` row (`Established`,
`FinWait2`, `CloseWait`, or `FinWait1` with `c.send.iss.val < c.send.una.val`, and on initial
`FinWait1` with `SND.UNA = ISS` given `c.agreed.scaling = .Off → c.agreed.send_shift.val = 0`),
read directly from `RowMatchesInc.crossing_offers`. -/
theorem open_data_crossingAckCompatible {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hsendShiftOff : c.state = .FinWait1 → c.send.una = c.send.iss →
      c.agreed.scaling = .Off → c.agreed.send_shift.val = 0) :
    CrossingAckCompatible inc.agreed inc.proto x :=
  TcpLayerTopCloseArrivePeerFinInputs.peerFin_crossingAckCompatible
    (mem := mem) (laws := laws) (config := config) (key := key)
    hRows hslot hst hmatch0 env
    (hmatch0.crossing_offers (open_data_has_four_tuple hst)) hsendShiftOff

end DischargedSubObligations

/-- The `ProcOut` of a step in the arm `slice` of
`dataQuietGoPlusStep_of_arms`, with its premises. -/
def OtherGoKeptStepOf (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (slice : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop)
    (finOk : (Bf Rn : Type) → conn.Conn Bf Rn → conn.Conn Bf Rn → arrive.Seg → Arrival → Prop :=
      fun _ _ => FinOk) :
    Prop :=
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
      {ack : U64},
      slice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack →
      TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      SlotSome mem s at_ c →
      IsOpenDataState c.state →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords deviceMtu (runsLaw laws) c inc →
      OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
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
      arv.segment.header.flags.ack = true → finOk Bf Rn c c' sg arv →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      -- the SACK blocks the run hands the ACK check: the decoded options' blocks, or none when
      -- SACK is off or the segment carries none (`TcpLayerTopCloseArriveClosingGo.runSack_arg`)
      ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
        (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
      s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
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
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
          (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- A step proved for the wider FIN premise `KeptFinStepOk` holds for `FinOk`. -/
theorem OtherGoKeptStepOf.of_keptStep
    {S : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop}
    (h : OtherGoKeptStepOf cookieKey deviceMtu S (fun _ _ => KeptFinStepOk)) : OtherGoKeptStepOf cookieKey deviceMtu S := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l hh now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hS
  intros
  apply h hS <;> first | assumption | exact FinOk.keptStep ‹_›

/-- The `ProcOut` of a `KeptJoinCase` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptQuiet.otherGoKeptJoinStep_holds`; passed to
the dispatcher `dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinCase

/-- The `ProcOut` of a `CloseWaitClassSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoCloseWait.otherGoCloseWaitStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoCloseWaitStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @CloseWaitClassSlice

/-- The `ProcOut` of an `EstSackEntrySlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoSackEntry.otherGoEstSackEntryStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstSackEntryStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @EstSackEntrySlice

/-- The `ProcOut` of an `EstZeroWindowSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoZeroWindow.otherGoEstZeroWindowStep_holds`). -/
def OtherGoEstZeroWindowStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @EstZeroWindowSlice
/-- The `ProcOut` of a `FinWaitSameSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWaitSameStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoFinWaitSameStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @FinWaitSameSlice

/-- The `ProcOut` of an `EstAdvCutSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoEceCut.otherGoEstAdvCutStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstAdvCutStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @EstAdvCutSlice

/-- The `ProcOut` of an `EstQuietCutSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoEceCut.otherGoEstQuietCutStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstQuietCutStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @EstQuietCutSlice

/-- The `ProcOut` of a `TakesTextQuietSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoZeroWindow.otherGoTakesTextQuietStep_holds`). -/
def OtherGoTakesTextQuietStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @TakesTextQuietSlice

/-- The `ProcOut` of an `EstAdvEntrySlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoEntry.otherGoEstAdvEntryStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstAdvEntryStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @EstAdvEntrySlice

/-- The `ProcOut` of a `FinWait1AdvSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWait1AdvStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoFinWait1AdvStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @FinWait1AdvSlice

/-- The `ProcOut` of an `Fw1IssQuietSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms`. -/
def OtherGoFw1IssQuietStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @Fw1IssQuietSlice

/-- The `ProcOut` of an `Fw1IssAdvSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms`. -/
def OtherGoFw1IssAdvStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @Fw1IssAdvSlice

/-- The `ProcOut` of an `Fw1FinAckedMarkSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms`. -/
def OtherGoFw1FinAckedMarkStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @Fw1FinAckedMarkSlice

/-- The `ProcOut` of a `KeptJoinFw1QuietSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet.otherGoKeptJoinFw1Quiet`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinFw1QuietStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinFw1QuietSlice

/-- The `ProcOut` of a `KeptJoinFw2Slice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptFinWait2.otherGoKeptJoinFw2`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinFw2Step (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinFw2Slice

/-- The `ProcOut` of a `KeptJoinFw1IssSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep.otherGoKeptJoinFw1Iss`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinFw1IssStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop := OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinFw1IssSlice

variable {M Bf Rn Rw Ow : Type}

/-- **The arms of `other_go` cover every open-data `.Go` step** with the verdict accepted or of
the zero-window allowance (the other two verdicts are excluded): by state, verdict and ACK
position. CLOSE-WAIT: `CloseWaitClassSlice`. An ACK of nothing new (on FIN-WAIT-2 every ACK) past
our SYN, accepted with `TailGeometry` or outside the window: `TakesTextQuietSlice`. An advancing
ACK on a row the ACK keeps in its state (`AdvKept`): the SACK entry `EstAdvEntrySlice`, the
ECN-Echo cut `EstAdvCutSlice`, otherwise on FIN-WAIT-1 `FinWait1AdvSlice`, on ESTABLISHED the
dispatcher's advancing producers (`hestAdv`, `hb1`); outside the window on ESTABLISHED
`EstZeroWindowSlice`. Accepted text reaching a retained FIN on ESTABLISHED: `KeptJoinCase`. -/
theorem other_go_unreachable {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64} {nm : Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : IsOpenDataState c.state)
    (geom : EstJoinGeomCase deviceMtu) (geomFw1 : Fw1JoinGeomCase deviceMtu) (geomFw2 : Fw2JoinGeomCase deviceMtu)
    (geomFw1Iss : Fw1IssJoinGeomCase deviceMtu) (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hfw1fin : c.state = .FinWait1 → c.recv.fin = false)
    (hseg : SegRel sg arv.segment) (hsyn : arv.segment.header.flags.syn = false)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hestAdv : c.state = .Established → rxVerd c arv.segment = .accept →
      ¬ TcpLayerArrive.KeptFin c → c.send.una.val < ack.val → ¬ advEntered c c2 ack →
      ¬ eceCut c sg → False)
    (hb1 : ¬ (c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
      TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
      c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg))
    (hb2 : ¬ KeptJoinCase laws c c2 c' arv sg ack)
    (hb3 : ¬ CloseWaitClassSlice laws c c2 c' arv sg ack)
    (hzw : ¬ EstZeroWindowSlice laws c c2 c' arv sg ack)
    (hcs : ¬ EstAdvCutSlice laws c c2 c' arv sg ack)
    (htq : ¬ TakesTextQuietSlice laws c c2 c' arv sg ack)
    (hce' : ¬ EstAdvEntrySlice laws c c2 c' arv sg ack)
    (hfa : ¬ FinWait1AdvSlice laws c c2 c' arv sg ack)
    (hq5 : ¬ Fw1IssQuietSlice laws c c2 c' arv sg ack)
    (ha5 : ¬ Fw1IssAdvSlice laws c c2 c' arv sg ack)
    (hmk : ¬ Fw1FinAckedMarkSlice laws c c2 c' arv sg ack)
    (hfwk : ¬ KeptJoinFw1QuietSlice laws c c2 c' arv sg ack)
    (hfw2k : ¬ KeptJoinFw2Slice laws c c2 c' arv sg ack)
    (hfwi : ¬ KeptJoinFw1IssSlice laws c c2 c' arv sg ack) : False := by
  have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
    cases h0 : rxVerd c arv.segment
    · exact absurd h0 hv1
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd h0 hv2
  have h4 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait := by
    cases hs : c.state <;> rw [hs] at hst <;>
      first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hst (by simp [IsOpenDataState])
  have hiu_nf1 : c.state ≠ .FinWait1 → c.send.iss.val < c.send.una.val := fun hn =>
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hst hn
  rcases h4 with hE | hF1 | hF2 | hCW
  · -- ESTABLISHED
    have hiu := hiu_nf1 (by rw [hE]; intro h0; cases h0)
    have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg :=
      TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hE
    have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg :=
      TcpLayerTopDataGeneralGoTakesText.FinKept.of_established hE
    rcases hverd with hacc | hout
    · by_cases tg : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg
      · by_cases hadv : c.send.una.val < ack.val
        · by_cases hent : advEntered c c2 ack
          · exact hce' ⟨hk, hfk, Or.inl ⟨hacc, tg⟩, hadv, hent⟩
          by_cases hcut : eceCut c sg
          · exact hcs ⟨hk, hfk, Or.inl ⟨hacc, tg⟩, hadv, hent, hcut⟩
          by_cases kf : TcpLayerArrive.KeptFin c
          · exact hb1 ⟨hE, kf, hacc, tg, hadv, hent, hcut⟩
          · exact hestAdv hE hacc kf hadv hent hcut
        · exact htq ⟨Or.inl hE, hiu, Or.inl hadv, Or.inl ⟨hacc, tg⟩⟩
      · by_cases hj : KeptJoinCase laws c c2 c' arv sg ack
        · exact hb2 hj
        · exact absurd (geom hm env hseg hsyn hE hacc (hRows.est_recv_fin at_ c hslot hE) tg) hj
    · by_cases hae : c.send.una.val < ack.val ∧ advEntered c c2 ack
      · exact hce' ⟨hk, hfk, Or.inr hout, hae.1, hae.2⟩
      · exact hzw ⟨hE, hout, hae⟩
  · -- FIN-WAIT-1
    by_cases hbad : rxVerd c arv.segment = .accept ∧
        ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg
    · by_cases hiu0 : c.send.iss.val < c.send.una.val
      · exact hfwk (geomFw1 hm env hseg hsyn hF1 hiu0 hbad.1 (hfw1fin hF1) hbad.2)
      · exact hfwi (geomFw1Iss hm env hseg hsyn hF1
          (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)) hbad.1 (hfw1fin hF1) hbad.2)
    have hvc' : (rxVerd c arv.segment = .accept ∧
          TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
        rxVerd c arv.segment = .outsideWindow := by
      rcases hverd with hacc | hout
      · exact Or.inl ⟨hacc, Classical.not_not.mp (fun ntg => hbad ⟨hacc, ntg⟩)⟩
      · exact Or.inr hout
    by_cases hiu : c.send.iss.val < c.send.una.val
    · by_cases hadv : c.send.una.val < ack.val
      · by_cases hent : advEntered c c2 ack
        · cases hnacked : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack
          · have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg := by
              refine ⟨Or.inr hF1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩,
                Or.inl fun _ => hiu⟩
              · rw [hlift] at ha
                obtain rfl := TcpLayerArrive.ok_inj ha
                exact absurd hadv hna
              · rw [hF1] at h2; cases h2
            have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg := fun a ha _ => by
              rw [hlift] at ha
              obtain rfl := TcpLayerArrive.ok_inj ha
              exact hnacked
            exact hce' ⟨hk, hfk, hvc', hadv, hent⟩
          · exact hmk ⟨hF1, hiu, hadv, hnacked, Or.inl hent, hvc'⟩
        by_cases hcut : eceCut c sg
        · cases hnacked : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack
          · have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg := by
              refine ⟨Or.inr hF1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩,
                Or.inl fun _ => hiu⟩
              · rw [hlift] at ha
                obtain rfl := TcpLayerArrive.ok_inj ha
                exact absurd hadv hna
              · rw [hF1] at h2; cases h2
            have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg := fun a ha _ => by
              rw [hlift] at ha
              obtain rfl := TcpLayerArrive.ok_inj ha
              exact hnacked
            exact hcs ⟨hk, hfk, hvc', hadv, hent, hcut⟩
          · exact hmk ⟨hF1, hiu, hadv, hnacked, Or.inr hcut, hvc'⟩
        · exact hfa ⟨hF1, hvc', hiu, hadv, hent, hcut⟩
      · exact htq ⟨Or.inr (Or.inl hF1), hiu, Or.inl hadv, hvc'⟩
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv : c.send.una.val < ack.val
      · exact ha5 ⟨hF1, hui, hadv, hvc'⟩
      · exact hq5 ⟨hF1, hui, hadv, hvc'⟩
  · -- FIN-WAIT-2
    have hiu := hiu_nf1 (by rw [hF2]; intro h0; cases h0)
    rcases hverd with hacc | hout
    · by_cases tg : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg
      · exact htq ⟨Or.inr (Or.inr hF2), hiu, Or.inr hF2, Or.inl ⟨hacc, tg⟩⟩
      · exact hfw2k (geomFw2 hm env hseg hsyn hF2 hacc tg)
    · exact htq ⟨Or.inr (Or.inr hF2), hiu, Or.inr hF2, Or.inr hout⟩
  · exact hb3 hCW

/-- Three arms of `other_go` proved one by one give their union. -/
theorem otherGoKeptStepOf_or3
    {P Q R : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop}
    {F : (Bf Rn : Type) → conn.Conn Bf Rn → conn.Conn Bf Rn → arrive.Seg → Arrival → Prop}
    (hp : OtherGoKeptStepOf cookieKey deviceMtu P F) (hq : OtherGoKeptStepOf cookieKey deviceMtu Q F) (hr : OtherGoKeptStepOf cookieKey deviceMtu R F) :
    OtherGoKeptStepOf cookieKey deviceMtu (fun M Bf Rn Rw Ow mem laws c c2 c' arv sg ack =>
      P M Bf Rn Rw Ow mem laws c c2 c' arv sg ack ∨ Q M Bf Rn Rw Ow mem laws c c2 c' arv sg ack ∨
        R M Bf Rn Rw Ow mem laws c c2 c' arv sg ack) F := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
  rcases hcase with hc | hc | hc
  · exact hp hc
  · exact hq hc
  · exact hr hc

#print axioms same_ack_rtimer_armed_of_finite
#print axioms same_ack_retrans_walk
#print axioms open_data_crossingAckCompatible
end TcpLayerTopDataArriveQuietResidual
