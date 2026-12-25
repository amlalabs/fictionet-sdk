import TcpLayer.Inv.TopInv.RtoFloor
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Timers
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitTimers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Timers of the row a FIN-WAIT receive leaves when its text reaches a retained FIN
(`TcpLayerTopDataArriveOtherGoKeptFinWaitTimers`)

RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 and FIN-WAIT-2 STATE. The FIN-WAIT analog of
`TcpLayerTopDataArriveOtherGoKeptFin.kept_join_timers`. The text stage takes the retained FIN
(`arrive_fin`, arrive.rs) and then counts the text (`text_taken`, arrive.rs), which may arm the
delayed-ACK timer after `enter_time_wait` cleared it. So on the move into TIME-WAIT the row has the
TIME-WAIT timers of `enter_time_wait` (retransmission, persist and idle off, the 2 MSL timer
started, the keep-alive and user-timeout deadlines off), but its ACK timer is the old one or the
row has unacknowledged octets, as on ESTABLISHED. On the move into CLOSING the retransmission and
persist timers are the ACK check's and the idle timer is re-armed as on ESTABLISHED.
-/

/-- **Timers and host fields of the row a FIN-WAIT-1 / FIN-WAIT-2 receive leaves when its in-order
text reaches a retained FIN** (`KeptJoinTextFw`): the row is in CLOSING or TIME-WAIT; into
TIME-WAIT the timers `enter_time_wait` leaves (all off but the 2 MSL one, the keep-alive and
user-timeout deadlines off) except the ACK timer, which `text_taken` may arm afterwards; into
CLOSING the ACK check's retransmission and persist timers. In both the ACK deadline is the old one
or the row has unacknowledged octets, the idle state and keep-alive clauses hold, no keep-alive
probe is owed, and the wake time is the earliest timer. -/
theorem kept_join_timers_fw
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hkf1 : TextAckKept c sg)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg)
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧ c'.owes = true ∧ c'.generation = c.generation ∧
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    (c'.state = .TimeWait →
      c'.timers.retransmit = seq.FAR ∧ c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
      c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (c'.state ≠ .TimeWait →
      c'.timers.retransmit = c2.timers.retransmit ∧ c'.timers.persist = c2.timers.persist ∧
      c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
    (c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val) ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + rtoFloorOf c') seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.keep_alive_owed = .No ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.probe_answered = c2.probe_answered ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) ∧
    c'.outstanding_since = c2.outstanding_since := by
  obtain ⟨hfw, hkept, hverd, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hopen : IsOpenDataState c.state := by
    rcases hfw with h | h <;> simp [IsOpenDataState, h]
  have ht : TakesText c.state := by
    rcases hfw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have o_kam := (hRows.slot_wf at_ c hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ c hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ c hslot).idle_off_iff
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_lh := (hwf.connected hft).last_heard
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept hseg hsyn
      env.next_lim lifted textLifted inOrder newText (by
        have hroomK := (hwf.connected hft).window_storage
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega))
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL hgo).recv_kept
  -- The ACK stage (`arrive_ack_with`) on the timers, the clock and the idle state.
  obtain ⟨-, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, inactiveTimer, -, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo hfw2_um
      (fun h0 => by rcases hfw with h | h <;> rw [h] at h0 <;> cases h0) holdClock hclk
  have hackfs : c2.generation = c.generation ∧ c2.nagle = c.nagle ∧ c2.opened = c.opened ∧
      c2.tos = c.tos ∧ c2.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have inRangeFacts := hin2' (TcpEffect.AckInside.of_out hout' (by intro h; cases h))
    have hn2 := inRangeFacts.nagle_kept
    have hop2 := inRangeFacts.opened_kept
    have hgen2 := inRangeFacts.generation_kept
    have htos2 := inRangeFacts.tos_kept
    have hhop2 := inRangeFacts.hop_limit_kept
    exact ⟨hgen2, hn2, hop2, htos2, hhop2⟩
  -- `heard`, the Timestamps and ECN steps (`c5`).
  obtain ⟨hc5shape, _, h5ecn, h5rt, -, h5tw, h5pers, h5wake, _, _, h5off, h5on, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a (fun h0 => hc5b (fun hc => h0 hA hc))
  have hidle5 : c5.idle = c.idle := by rw [hc5shape]; exact hidle2
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [hc4b (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  -- The text stage takes the retained FIN.
  obtain ⟨hkeep, -, -, -, h5c2⟩ := TcpLayerTopDataGeneralGo.go_stage_rx (bufLaw laws) (runsLaw laws)
    env ht hgo hkf1 hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  have h5fw : c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rcases h5st with e | ⟨-, e⟩
    · rw [e]; exact hfw
    · exact Or.inr e
  have mask5 : ColdMaskSound c5 :=
    TcpLayerTopDataGeneralGo.go_stage_mask (bufLaw laws) (runsLaw laws) env hgo hc3 (hc4a hA)
      (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨-, -, -, -, -, -, owed6, -, -, unack6, -, -, -, mask6, -⟩ :=
    TcpLayerTopDataGeneralGoKeptJoinFw.go_text_stage_joins_retained_fin_fw (bufLaw laws)
      (runsLaw laws) h5recv h5fw stageRing stageRuns stageFin mask5
      hwf.recv_ring hwf.early_runs hedge' hrfin hkept lifted textLifted inOrder newText hfin0
      hbytes reaches hc6
  have keptC5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, stageFin]
    exact hkept
  obtain ⟨beforeFin, afterFin, final, arrived, finish, atFin, bState, -, -, -, -, -,
    -, -, -, -, -, shapeBefore, shapeFinal⟩ :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.arrive_text_reaches_backed_fin_past
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws)
      c5 sg bytes position textPosition (Or.inr h5fw) mask5
      (by rw [stageRing]; exact hwf.recv_ring) (by rw [stageRuns, h5recv, stageRing]; exact hwf.early_runs)
      keptC5 (by rw [h5recv]; exact hedge') (by rw [h5recv]; exact hrfin)
      (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
      (by rw [h5recv]; exact newText)
      (hfin0.imp id (fun ⟨f1, f2, f3, f4, f5⟩ => ⟨f1, f2, by rw [stageFin]; exact f3,
        by rw [h5recv, stageRing]; exact f4, f5⟩)) hbytes
      (by rw [stageRuns, h5recv, stageRing, stageFin]; exact reaches)
  rw [hc6] at arrived
  obtain rfl := TcpLayerArrive.ok_inj arrived
  obtain ⟨ao, tm, shape6, tmRt, tmTw, tmP, tmI, tmWake⟩ := shapeFinal
  obtain ⟨-, -, hncl⟩ := htail hA
  obtain ⟨_u, uRun, uShape, -, bfShape, -⟩ := shapeBefore
  rw [uShape] at bfShape
  have bfNext : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [atFin, stageFin]; exact Nat.lt_trans hkept.2 hedge'
  have bfFin : beforeFin.recv.fin = false :=
    (congrArg (fun x : conn.Conn Bf Rn => x.recv.fin) bfShape).trans
      (by change c5.recv.fin = false; rw [h5recv]; exact hrfin)
  obtain ⟨af, afRun, -, afSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    beforeFin bfNext
  rw [finish] at afRun
  obtain rfl := TcpLayerArrive.ok_inj afRun
  obtain ⟨next1, _, cm, _, hcms1, -, hfw1F, hfw2F, -⟩ := afSpec bfFin
  let c1 : conn.Conn Bf Rn :=
    { beforeFin with
      incarnation.cold_mask := cm,
      incarnation.recv := { beforeFin.incarnation.recv with next := next1, fin := true },
      early := { beforeFin.early with len := 0#usize, dropped := 0#u64 } }
  have bState' : beforeFin.state = .FinWait1 ∨ beforeFin.state = .FinWait2 := by
    rw [bState]; exact h5fw
  -- `arrive_fin` from FIN-WAIT-1 / FIN-WAIT-2: CLOSING (idle Off kept, idle On rearmed) or
  -- TIME-WAIT (`enter_time_wait`).
  have hcase :
      (beforeFin.idle = .Off ∧
        afterFin = { c1 with
          incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }) ∨
      (beforeFin.idle = .On ∧ ∃ idl w : U64,
        let c2f : conn.Conn Bf Rn := { c1 with
          incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
        afterFin = { c2f with
          incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
          incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal c2f,
          incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal c2f } ∧
        idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal c2f).val
          (TcpLayerTopCloseArriveSpec.userTimeoutVal c2f).val ∧
        w.val = min c1.incarnation.timers.retransmit.val
          (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val
            (min c1.incarnation.timers.persist.val idl.val)))) ∨
      (∃ tm0 : conn.Timers,
        afterFin = { c1 with
          incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true,
          incarnation.timers := tm0,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far :=
            decide (beforeFin.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm0.retransmit = seq.FAR ∧ tm0.ack = seq.FAR ∧ tm0.persist = seq.FAR ∧
        tm0.idle = seq.FAR ∧
        tm0.time_wait.val = min (beforeFin.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm0.wake = tm0.time_wait) := by
    rcases bState' with h1 | h2
    · obtain ⟨huns, hsent⟩ := hfw1F h1
      cases hf : beforeFin.incarnation.send.fin with
      | None => exact (by
          obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
          cases hid : beforeFin.idle with
          | Off => exact Or.inl ⟨rfl, hoff hid⟩
          | On => exact Or.inr (Or.inl ⟨rfl, hon hid⟩))
      | Queued => exact (by
          obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
          cases hid : beforeFin.idle with
          | Off => exact Or.inl ⟨rfl, hoff hid⟩
          | On => exact Or.inr (Or.inl ⟨rfl, hon hid⟩))
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : beforeFin.send.una.val > at0.val
        · exact Or.inr (Or.inr (hacked hgt))
        · exact (by
            obtain ⟨hoff, hon⟩ := hpend hgt
            cases hid : beforeFin.idle with
            | Off => exact Or.inl ⟨rfl, hoff hid⟩
            | On => exact Or.inr (Or.inl ⟨rfl, hon hid⟩))
    · exact Or.inr (Or.inr (hfw2F h2))
  have hnc6 : c6.state ≠ .Closed := by
    rw [shape6]
    rcases hcase with ⟨-, e⟩ | ⟨-, _, _, e, -⟩ | ⟨_, e, -⟩ <;> rw [e] <;> intro h <;> cases h
  obtain ⟨_w, -, hc'eq⟩ := hncl hnc6
  have waiting_enters_time_wait (waiting : c2.state = .FinWait2) : c'.state = .TimeWait := by
    obtain ⟨_, entered, _⟩ := hfw2F (bState.trans (h5c2.trans waiting))
    rw [hc'eq, shape6, entered]
  -- The fields of `c'` the tail and `arrive_fin` leave as `beforeFin` (so `c5`) had them.
  have hk : c'.now = beforeFin.now ∧
      c'.idle = beforeFin.idle ∧
      c'.keep_alive_ms = beforeFin.keep_alive_ms ∧
      c'.user_timeout_ms = beforeFin.user_timeout_ms ∧
      c'.keep_alive_owed = beforeFin.keep_alive_owed ∧
      c'.keep_alive_from = beforeFin.keep_alive_from ∧
      c'.last_heard = beforeFin.last_heard ∧
      c'.probes_unanswered = beforeFin.probes_unanswered ∧
      c'.rtt = beforeFin.rtt ∧
      c'.retrans = beforeFin.retrans ∧
      c'.outstanding_since = beforeFin.outstanding_since ∧
      c'.reopen = beforeFin.reopen ∧
      c'.send = beforeFin.send ∧
      c'.agreed = beforeFin.agreed ∧
      c'.ack_delay_ms = beforeFin.ack_delay_ms ∧
      c'.challenge = beforeFin.challenge ∧
      c'.tx_base_sum = beforeFin.tx_base_sum ∧
      c'.tx_max_len = beforeFin.tx_max_len ∧
      c'.nagle = beforeFin.nagle ∧
      c'.opened = beforeFin.opened ∧
      c'.tos = beforeFin.tos ∧
      c'.hop_limit = beforeFin.hop_limit ∧
      c'.probe_answered = beforeFin.probe_answered ∧
      c'.generation = beforeFin.generation ∧
      c'.ecn.timer_hold = beforeFin.ecn.timer_hold ∧
      c'.timers = tm := by
    rw [hc'eq, shape6]
    rcases hcase with ⟨-, e⟩ | ⟨-, _, _, e, -⟩ | ⟨_, e, -⟩ <;> rw [e] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k_now0, k_idle0, k_kam0, k_utm0, k_kao0, k_kaf0, k_lh0, k_pr0, k_rtt0, k_retrans0, k_os0, k_reopen0, k_send0, k_agreed0, k_ad0, k_ch0, k_sum0, k_len0, k_nag0, k_op0, k_tos0, k_hop0, k_pa0, k_gen0,
    k_hold0, k_tm⟩ := hk
  have k_now : c'.now = c5.now :=
    k_now0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.now) bfShape).trans rfl)
  have k_idle : c'.idle = c5.idle :=
    k_idle0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.idle) bfShape).trans rfl)
  have k_kam : c'.keep_alive_ms = c5.keep_alive_ms :=
    k_kam0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.keep_alive_ms) bfShape).trans rfl)
  have k_utm : c'.user_timeout_ms = c5.user_timeout_ms :=
    k_utm0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.user_timeout_ms) bfShape).trans rfl)
  have k_kao : c'.keep_alive_owed = c5.keep_alive_owed :=
    k_kao0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.keep_alive_owed) bfShape).trans rfl)
  have k_kaf : c'.keep_alive_from = c5.keep_alive_from :=
    k_kaf0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.keep_alive_from) bfShape).trans rfl)
  have k_lh : c'.last_heard = c5.last_heard :=
    k_lh0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.last_heard) bfShape).trans rfl)
  have k_pr : c'.probes_unanswered = c5.probes_unanswered :=
    k_pr0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.probes_unanswered) bfShape).trans rfl)
  have k_rtt : c'.rtt = c5.rtt :=
    k_rtt0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.rtt) bfShape).trans rfl)
  have k_hold : c'.ecn.timer_hold = c5.ecn.timer_hold :=
    k_hold0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.ecn.timer_hold) bfShape).trans rfl)
  have k_retrans : c'.retrans = c5.retrans :=
    k_retrans0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.retrans) bfShape).trans rfl)
  have k_os : c'.outstanding_since = c5.outstanding_since :=
    k_os0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.outstanding_since) bfShape).trans rfl)
  have k_reopen : c'.reopen = c5.reopen :=
    k_reopen0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.reopen) bfShape).trans rfl)
  have k_send : c'.send = c5.send :=
    k_send0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.send) bfShape).trans rfl)
  have k_agreed : c'.agreed = c5.agreed :=
    k_agreed0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.agreed) bfShape).trans rfl)
  have k_ad : c'.ack_delay_ms = c5.ack_delay_ms :=
    k_ad0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.ack_delay_ms) bfShape).trans rfl)
  have k_ch : c'.challenge = c5.challenge :=
    k_ch0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.challenge) bfShape).trans rfl)
  have k_sum : c'.tx_base_sum = c5.tx_base_sum :=
    k_sum0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.tx_base_sum) bfShape).trans rfl)
  have k_len : c'.tx_max_len = c5.tx_max_len :=
    k_len0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.tx_max_len) bfShape).trans rfl)
  have k_nag : c'.nagle = c5.nagle :=
    k_nag0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.nagle) bfShape).trans rfl)
  have k_op : c'.opened = c5.opened :=
    k_op0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.opened) bfShape).trans rfl)
  have k_tos : c'.tos = c5.tos :=
    k_tos0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.tos) bfShape).trans rfl)
  have k_hop : c'.hop_limit = c5.hop_limit :=
    k_hop0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.hop_limit) bfShape).trans rfl)
  have k_pa : c'.probe_answered = c5.probe_answered :=
    k_pa0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.probe_answered) bfShape).trans rfl)
  have k_gen : c'.generation = c5.generation :=
    k_gen0.trans ((congrArg (fun x : conn.Conn Bf Rn => x.generation) bfShape).trans rfl)
  have bNow : beforeFin.now = c5.now :=
    (congrArg (fun x : conn.Conn Bf Rn => x.now) bfShape).trans rfl
  have bIdle : beforeFin.idle = c5.idle :=
    (congrArg (fun x : conn.Conn Bf Rn => x.idle) bfShape).trans rfl
  have bTimers : beforeFin.timers = c5.timers :=
    (congrArg (fun x : conn.Conn Bf Rn => x.timers) bfShape).trans rfl
  have bTwf : beforeFin.incarnation.tw_at_far = c5.incarnation.tw_at_far :=
    (congrArg (fun x : conn.Conn Bf Rn => x.incarnation.tw_at_far) bfShape).trans rfl
  have bKa : beforeFin.keep_alive_at = c5.keep_alive_at :=
    (congrArg (fun x : conn.Conn Bf Rn => x.keep_alive_at) bfShape).trans rfl
  have bUt : beforeFin.user_timeout_at = c5.user_timeout_at :=
    (congrArg (fun x : conn.Conn Bf Rn => x.user_timeout_at) bfShape).trans rfl
  have h5now : c5.now = c.now := by rw [hc5shape]; exact hnow2
  have hnow' : c'.now = c.now := k_now.trans h5now
  have hidle' : c'.idle = c.idle := k_idle.trans hidle5
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by rw [k_kam, hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by rw [k_utm, hc5shape]; exact hutm2
  have hrtt' : c'.rtt = c2.rtt := by rw [k_rtt, hc5shape]
  have holdKept : c2.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun held => by
    rw [k_hold, h5ecn]
    exact held
  have hretrans' : c'.retrans = c2.retrans := by rw [k_retrans, hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by rw [k_os, hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by rw [k_reopen, hc5shape]
  have hsend' : c'.send = c2.send := by rw [k_send, hc5shape]
  have hagr' : c'.agreed = c2.agreed := by rw [k_agreed, hc5shape]
  have had' : c'.ack_delay_ms = c2.ack_delay_ms := by rw [k_ad, hc5shape]
  have hch' : c'.challenge = c2.challenge := by rw [k_ch, hc5shape]
  have hsum' : c'.tx_base_sum = c2.tx_base_sum := by rw [k_sum, hc5shape]
  have hlen' : c'.tx_max_len = c2.tx_max_len := by rw [k_len, hc5shape]
  have hpa' : c'.probe_answered = c2.probe_answered := by rw [k_pa, hc5shape]
  have hgen' : c'.generation = c.generation := by rw [k_gen, hc5shape]; exact hackfs.1
  have hnag' : c'.nagle = c.nagle := by rw [k_nag, hc5shape]; exact hackfs.2.1
  have hop' : c'.opened = c.opened := by rw [k_op, hc5shape]; exact hackfs.2.2.1
  have htos' : c'.tos = c.tos := by rw [k_tos, hc5shape]; exact hackfs.2.2.2.1
  have hhop' : c'.hop_limit = c.hop_limit := by rw [k_hop, hc5shape]; exact hackfs.2.2.2.2
  have hcms' : ColdMaskSound c' := by rw [hc'eq]; exact mask6
  have howes' : c'.owes = true := by
    rw [hc'eq]
    simp [TcpLayerTopDataGeneralGo.tailOwes, owed6]
  have hunack' : 0 < c'.recv.unacknowledged.val := by
    have cap : UScalar.max UScalarTy.U8 = 255 :=
      UScalar.max_UScalarTy_U8_eq.trans U8.max_eq
    have one : (1#u8).val = 1 := rfl
    have e6 : c'.recv.unacknowledged = c6.recv.unacknowledged := by rw [hc'eq]
    rw [e6, unack6, core.num.U8.saturating_add_val_eq, cap, one]
    omega
  -- Keep-alive state, idle Off and idle On.
  have hkao_no_all : c.idle = .Off → c'.keep_alive_owed = .No := by
    intro hoff0
    obtain ⟨-, -, -, e_kao, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    rw [k_kao, e_kao, hkao2]; exact (d_off hoff0).2.2
  have hkao_on_all : c.idle = .On →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧ c'.last_heard = c.now ∧
      c'.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨e_kao, e_kaf, e_lh, _⟩ := h5on (hidle2.trans hon0)
      (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
      (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hon0; cases hon0)
      hisu2 (by rw [hnow2]; exact hos2)
    exact ⟨by rw [k_kao]; exact e_kao, by rw [k_kaf, e_kaf]; exact hnow2,
      by rw [k_lh, e_lh]; exact hnow2, by rw [k_pr]; exact hpr5_on hon0⟩
  have hkao_tw : c'.keep_alive_owed = .No := by
    cases hid0 : c.idle with
    | Off => exact hkao_no_all hid0
    | On => exact (hkao_on_all hid0).1
  have hkaf_le' : c'.keep_alive_from.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e_kaf, -, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', k_kaf, e_kaf, hkaf2]; exact o_kaf
    | On => rw [(hkao_on_all hid0).2.1, hnow']
  have hlh_le' : c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, -, e_lh, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', k_lh, e_lh, hlh2]; exact o_lh
    | On => rw [(hkao_on_all hid0).2.2.1, hnow']
  -- The c5 timers against the ACK check's.
  have h5wake' : c5.timers.wake.val = min c5.timers.retransmit.val
      (min c5.timers.ack.val (min c5.timers.time_wait.val
        (min c5.timers.persist.val c5.timers.idle.val))) := by
    rcases h5wake with hw | hw
    · exact hw
    · rw [hw]
      rcases hwake2 with hw2 | hw2
      · exact hw2
      · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot
  -- Now the timer and idle clauses by `arrive_fin`'s three shapes.
  have htimers :
      (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
      (c'.state = .TimeWait →
        c'.timers.retransmit = seq.FAR ∧ c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
        c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c'.timers.persist = c2.timers.persist ∧
        c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
      (c'.timers.retransmit ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧
          min (t_arm + rtoFloorOf c') seq.FAR.val ≤ c'.timers.retransmit.val) ∧
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s'.clock c' ∧
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
      c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) := by
    rcases hcase with ⟨hoffB, e⟩ | ⟨honB, idl, w, e, hidlv, hwv⟩ |
        ⟨tm0, e, t_rt, t_ack, t_p, t_i, t_tw, t_wk⟩
    · -- CLOSING, idle Off.
      have hoff0 : c.idle = .Off := by rw [← hidle5, ← bIdle]; exact hoffB
      obtain ⟨e_tm, e_ka, e_ut, -, -, -, -⟩ := h5off (hidle2.trans hoff0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hoff0
      have hst' : c'.state = .Closing := by rw [hc'eq, shape6, e]
      have hntw' : c'.state ≠ .TimeWait := by rw [hst']; intro h; cases h
      have afT : afterFin.timers = c5.timers := by rw [e]; exact bTimers
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by
        rw [k_tm, tmRt, afT]; exact h5rt
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [k_tm, tmP, afT]; exact h5pers
      obtain ⟨htw2, htwf2⟩ := inactiveTimer (Or.inl (fun waiting =>
        hntw' (waiting_enters_time_wait waiting)))
      have htw' : c'.timers.time_wait = seq.FAR := by
        rw [k_tm, tmTw, afT]; exact h5tw.trans htw2
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, shape6, e]; change beforeFin.incarnation.tw_at_far = _
        rw [bTwf, hc5shape]; exact htwf2
      have ka' : c'.keep_alive_at = seq.FAR := by
        rw [hc'eq, shape6, e]; change beforeFin.keep_alive_at = _; rw [bKa]; exact e_ka.trans w2
      have ut' : c'.user_timeout_at = seq.FAR := by
        rw [hc'eq, shape6, e]; change beforeFin.user_timeout_at = _; rw [bUt]; exact e_ut.trans w3
      have idl' : c'.timers.idle = seq.FAR := by rw [k_tm, tmI, afT, e_tm]; exact w1
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [k_tm]
        rcases tmWake with hw | htmEq
        · exact hw
        · rw [htmEq, afT]; exact h5wake'
      exact ⟨Or.inl hst', fun h => absurd h hntw', fun _ => ⟨hrt', hpers', htw', htwf'⟩,
        by rw [hrt', hnow']; exact fun finite => rtoFloorOf_kept holdKept hrtt' (hrto2 finite),
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        fun h => absurd ut' h, fun h => absurd idl' h,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => hkao_tw,
          fun _ => ⟨ka', ut', hkao_tw⟩, fun hon => by rw [hidle', hoff0] at hon; cases hon⟩,
        hwake'⟩
    · -- CLOSING, idle On: the idle timer re-armed.
      have hon0 : c.idle = .On := by rw [← hidle5, ← bIdle]; exact honB
      have hst' : c'.state = .Closing := by rw [hc'eq, shape6, e]
      have hntw' : c'.state ≠ .TimeWait := by rw [hst']; intro h; cases h
      have hft' : HasFourTuple c'.state := by rw [hst']; trivial
      have afRt : afterFin.timers.retransmit = c5.timers.retransmit := by
        rw [e]; change beforeFin.timers.retransmit = _; rw [bTimers]
      have afP : afterFin.timers.persist = c5.timers.persist := by
        rw [e]; change beforeFin.timers.persist = _; rw [bTimers]
      have afTw : afterFin.timers.time_wait = c5.timers.time_wait := by
        rw [e]; change beforeFin.timers.time_wait = _; rw [bTimers]
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by
        rw [k_tm, tmRt, afRt]; exact h5rt
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [k_tm, tmP, afP]; exact h5pers
      obtain ⟨htw2, htwf2⟩ := inactiveTimer (Or.inl (fun waiting =>
        hntw' (waiting_enters_time_wait waiting)))
      have htw' : c'.timers.time_wait = seq.FAR := by
        rw [k_tm, tmTw, afTw]; exact h5tw.trans htw2
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, shape6, e]; change beforeFin.incarnation.tw_at_far = _
        rw [bTwf, hc5shape]; exact htwf2
      have hka_eq' : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c' := by
        rw [hc'eq, shape6, e]; rfl
      have hut_eq' : c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c' := by
        rw [hc'eq, shape6, e]; rfl
      have hidl_eq' : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val := by
        rw [k_tm, tmI, hc'eq, shape6, e]; exact hidlv
      obtain ⟨e_kao, e_kaf, _, e_pr0⟩ := hkao_on_all hon0
      have hcl' := idleClauses_of_rearm c' (hidle'.trans hon0) hft'
        (by rw [hkam']; exact o_kam) (by rw [hutm']; exact o_utm)
        e_kao e_pr0 (e_kaf.trans hnow'.symm) (by rw [hos', hnow']; exact hos2)
        (by rw [hsend']; exact hisu2) hka_eq' hut_eq' hidl_eq'
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [k_tm]
        rcases tmWake with hw | htmEq
        · exact hw
        · rw [htmEq, e]; exact hwv
      exact ⟨Or.inl hst', fun h => absurd h hntw', fun _ => ⟨hrt', hpers', htw', htwf'⟩,
        by rw [hrt', hnow']; exact fun finite => rtoFloorOf_kept holdKept hrtt' (hrto2 finite),
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, fun _ => e_kao,
          (fun hoff => by rw [hidle', hon0] at hoff; cases hoff),
          fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩⟩,
        hwake'⟩
    · -- TIME-WAIT (`enter_time_wait`); `text_taken` may arm the ACK timer afterwards.
      have hst' : c'.state = .TimeWait := by rw [hc'eq, shape6, e]
      have afT : afterFin.timers = tm0 := by rw [e]
      have hrt' : c'.timers.retransmit = seq.FAR := by rw [k_tm, tmRt, afT]; exact t_rt
      have hpers' : c'.timers.persist = seq.FAR := by rw [k_tm, tmP, afT]; exact t_p
      have hidl' : c'.timers.idle = seq.FAR := by rw [k_tm, tmI, afT]; exact t_i
      have htwv : c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val := by
        rw [k_tm, tmTw, afT, t_tw, bNow, h5now]
      have ka' : c'.keep_alive_at = seq.FAR := by rw [hc'eq, shape6, e]
      have ut' : c'.user_timeout_at = seq.FAR := by rw [hc'eq, shape6, e]
      have htwf' : c'.incarnation.tw_at_far =
          decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
        rw [hc'eq, shape6, e]; change decide (beforeFin.now.val + 2 * TcpProtoSpec.mslMs = _) = _
        rw [bNow, h5now]
      have hle_far : c'.timers.time_wait.val ≤ seq.FAR.val := by
        rw [htwv]; exact Nat.min_le_right _ _
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rcases tmWake with hw | htmEq
        · rw [k_tm]; exact hw
        · have hwk : c'.timers.wake = c'.timers.time_wait := by
            rw [k_tm, htmEq, afT]; exact t_wk
          have hak : c'.timers.ack = seq.FAR := by rw [k_tm, htmEq, afT]; exact t_ack
          rw [hwk, hrt', hak, hpers', hidl']
          have hle' : (seq.FAR.val : Nat) ≥ c'.timers.time_wait.val := hle_far
          simp only [Nat.min_self, Nat.min_eq_left hle', Nat.min_eq_right hle']
      exact ⟨Or.inr hst', fun _ => ⟨hrt', hpers', hidl', htwv, ka', ut', htwf'⟩,
        fun h => absurd hst' h,
        fun h => absurd hrt' h, fun h => absurd hpers' h, fun h => absurd hpers' h,
        fun h => absurd ut' h, fun h => absurd hidl' h,
        ⟨by rw [hidl', ka', ut', Nat.min_self], fun _ => hkao_tw,
          fun _ => ⟨ka', ut', hkao_tw⟩,
          fun _ => ⟨by rw [ka']; simp [keepAliveDeadline, hst'],
            by rw [ut']; simp [userTimeoutDeadline, hst']⟩⟩,
        hwake'⟩
  obtain ⟨hst'2, htw_cl, hntw_cl, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
    hwake_eq⟩ := htimers
  exact ⟨hcms', howes', hgen', hst'2, htw_cl, hntw_cl, Or.inr hunack', hrto_fl, hpers_fl,
    hpers_w, hut_v, hidle_pos, hidle_ex, hwake_eq,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hkaf_le', by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hlh_le',
    by rw [hretrans', hnow']; exact hps2,
    hidle', had', hch', hsum', hlen', hnag', hop', htos', hhop', hkam', hutm', hkao_tw,
    fun hon => by
      have hon0 : c.idle = .On := by rw [← hidle']; exact hon
      obtain ⟨_, hkaf, hlh, hpr0⟩ := hkao_on_all hon0
      exact ⟨hpr0, hlh, hkaf⟩,
    hpa',
    fun hoff0 => by
      obtain ⟨-, -, -, -, -, -, e_pr⟩ := h5off (hidle2.trans hoff0)
      rw [k_pr, e_pr]; exact hpr2,
    hos'⟩

end TcpLayerTopDataArriveOtherGoKeptFinWaitTimers
