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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

/-! # Timer clauses of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoTimers`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The native run: `arrive_ack_with` on the SYN-RECEIVED row is `accept_ack` on
the row `synAckedRow` makes (ESTABLISHED, or FIN-WAIT-1 when a CLOSE queued a
FIN, section 3.10.4), `after_ack` leaves the ACK stage's row as it is or moves
FIN-WAIT-1 to FIN-WAIT-2 (`TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_detail_spec`),
and the receive tail runs on its result
(`TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape`; the pre-text steps by
`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape`, the text stage by
`TcpLayerTopDataProcText.TakeTextBytesPost`).

`synRecv_go_timer_clauses`: the timer, idle, persist and reopen clauses of
`ProcRowOk` for the processed row `c'` (`rto_floor`, `persist_floor`,
`persist_at_una`, `time_wait_only`, `user_timeout_valid`,
`idle_positive_and_eligible`, `idle_deadlines_exact`, `timers_wake_eq`,
`from_tw_clear`: the ACK of our SYN clears a TIME-WAIT reopen's flag) and
the timer and clock rows of `slot_wf`, from the old row's clauses (the
slot's row with its clock step, given as `old_*`, as in
`TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_row_clauses`), and the RTT
configuration (`NotBeforeInv.rtt_min_floor`). The RTO range after the ACK of
our SYN (SND.UNA = ISS) comes from
`TcpLayerTopCloseArriveAckSyncSpec.accept_ack_syn_observation_spec`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (IdleClauses IdleView)
open TcpLayerTopDataProcText (ArriveTextOpenPost TakeTextBytesPost)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopCloseArriveSpec (keepAliveVal userTimeoutVal)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoTimers

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- A deadline at least now plus the RTO is the RTO floor `NotBeforeInv.rto_floor` states,
armed now. -/
private theorem floor_of_deadline {B E : Type} (x : conn.Conn B E) (now rt : U64)
    (lo : 1000 ≤ x.rtt.rto.val)
    (h : (core.num.U64.saturating_add now (TcpEffect.rtoMs x)).val ≤ rt.val) :
    min (now.val + max 1000 x.rtt.rto.val) seq.FAR.val ≤ rt.val := by
  change 1000 ≤ x.incarnation.rtt.rto.val at lo
  show min (now.val + max 1000 x.incarnation.rtt.rto.val) seq.FAR.val ≤ rt.val
  rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val] at h
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have uintMax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [uintMax, far] at h
  rw [far, max_eq_right lo]
  omega

/-- **The timer clauses of the processed SYN-RECEIVED row** (see the module comment). -/
theorem synRecv_go_timer_clauses {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E} {clk clk' : U64}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    -- the old row's clauses
    (old_persist_floor : c.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c.timers.persist.val)
    (old_persist_wake : PersistWake clk c)
    (old_tw_only : c.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = false)
    (old_idle : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off →
        c.keep_alive_at = seq.FAR ∧ c.user_timeout_at = seq.FAR ∧
        c.keep_alive_owed = conn.KeepAlive.No))
    (old_wake : c.timers.wake.val =
      min c.timers.retransmit.val
        (min c.timers.ack.val (min c.timers.time_wait.val
          (min c.timers.persist.val c.timers.idle.val))))
    (old_kam : c.keep_alive_ms = seq.FAR ∨
      (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (old_utm : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (old_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (old_kaf : c.keep_alive_from.val ≤ c.now.val)
    (old_us : c.retrans.una_since.val ≤ c.now.val)
    (old_os : c.outstanding_since.val ≤ c.now.val)
    (old_lh : c.last_heard.val ≤ c.now.val)
    (old_ps : c.retrans.probe_since = seq.FAR ∨ c.retrans.probe_since.val ≤ c.now.val)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (ownFin : seg.header.flags.fin = true → c.send.fin = .None ∨ c.send.fin = .Queued)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the RTT configuration (`NotBeforeInv.rtt_min_floor`)
    (old_config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (hclk : clk.val ≤ clk'.val) :
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake clk' c' ∧
    (ClosingTimerInactive c' →
      c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
       (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧
        c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c') ∧
      KaOwedDue c') ∧
    c'.timers.wake.val =
      min c'.timers.retransmit.val
        (min c'.timers.ack.val
          (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨
      (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨
      (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔
      (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧
    c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧
    c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) := by
  · have hst : c.state = .SynReceived := state
    have connected : HasFourTuple c.state := by rw [hst]; trivial
    have wf0 := wf
    have recvRing := wf0.recv_ring
    have sendRing := wf0.send_ring
    have board := wf0.sack_board
    have hConnected := wf0.connected
    obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
      nxtEdge, _, _, edgeLimit, rttConfig, rtt, rtoLo, rtoHi, _, _, _, _, _, congestion, _⟩ :=
      hConnected connected
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    have recvLimit := nxtEdge.trans_lt edge
    have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
    have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    -- The ACK check: an advancing ACK, through `synAckedRow`.
    obtain ⟨ack, -, hout, hle, hadv⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
        (by rw [limit] at recvLimit; exact recvLimit) shift
    have ackInside : TcpEffect.AckInside c ack := by
      by_contra outside
      have := hout outside
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
    have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val :=
      ackInside.window_low
    have advancing : c.incarnation.send.una.val < ack.val := by
      by_contra h
      have := hle ackInside (by omega)
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
    rw [hacc] at hgo
    let opened := synAckedRow c w mw wl1 ack cm
    have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
    have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
      apply (span_of_room span).trans_lt
      simp only [UScalarTy.numBits]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
        ack.val ≤ opened.send.max.val :=
      ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
    have state6 : opened.state = .Established ∨ opened.state = .FinWait1 ∨ opened.state = .FinWait2 ∨
        opened.state = .CloseWait ∨ opened.state = .Closing ∨ opened.state = .LastAck := by
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    -- The frame of the ACK stage.
    obtain ⟨step', next', run', inRangeFacts, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
        mask sendRing
        (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
        (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
    obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
    subst sameNext
    have hiss2 := inRangeFacts.iss_kept
    have huna2 := inRangeFacts.una_after
    have hnxt2 := inRangeFacts.next_after
    have hrecv2 := inRangeFacts.recv_kept
    have hnow2 := inRangeFacts.clock_kept
    have hagr2 := inRangeFacts.agreed_kept
    have hidle2 := inRangeFacts.idle_kept
    have hkam2 := inRangeFacts.keep_alive_ms_kept
    have hutm2 := inRangeFacts.user_timeout_ms_kept
    have hlh2 := inRangeFacts.last_heard_kept
    have hkaf2 := inRangeFacts.keep_alive_from_kept
    -- The ACK stage's row `r`.
    obtain ⟨step3, c3', r, hrun3, r_st, r_now, -, -, -, -, r_kao, -, r_pers, r_tw, -, -, r_obs,
        r_held, r_adv, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_detail_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
        mask sendRing
        (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
        (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
    rw [hgo] at hrun3
    obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    subst hs3 hs4
    obtain ⟨⟨r_us, r_ps, r_os, r_rt, -, -⟩, r_off, r_ftw, -⟩ := r_adv advancing
    -- `c2` is `r`, or `r` in FIN-WAIT-2 (our FIN acknowledged in FIN-WAIT-1).
    let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 r)
    have hcase : c2 = r ∨ c2 = { armed with changed := true } ∨
        (r.idle = .On ∧ ∃ idl w : U64,
          c2 = { armed with
            changed := true,
            incarnation.timers := { armed.timers with idle := idl, wake := w },
            incarnation.keep_alive_at := keepAliveVal armed,
            incarnation.user_timeout_at := userTimeoutVal armed } ∧
          w.val = min armed.timers.retransmit.val
            (min armed.timers.ack.val (min armed.timers.time_wait.val
              (min armed.timers.persist.val idl.val)))) := by
      refine bool_cases (b := match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
      rcases openedState with e | f
      · -- an opened ESTABLISHED row has no FIN to acknowledge
        exfalso
        have nf := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_established_fin_none
          c w mw wl1 ack cm e
        change (match opened.send.fin with
          | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
          | _ => false) = true at h
        rw [nf] at h
        cases h
      · obtain ⟨-, hoff, hon⟩ := (r_after.2.1 h f)
        cases hid : r.idle with
        | Off => exact Or.inr (Or.inl (hoff hid))
        | On =>
          obtain ⟨idl, w', e, -, hw⟩ := hon hid
          exact Or.inr (Or.inr ⟨rfl, idl, w', e, hw⟩)
    have hcr : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
        c2.reopen = r.reopen ∧ c2.keep_alive_owed = r.keep_alive_owed ∧
        c2.timers.retransmit = r.timers.retransmit ∧ c2.timers.persist = r.timers.persist ∧
        c2.idle = r.idle := by
      rcases hcase with h | h | ⟨-, idl, w', h, -⟩ <;> rw [h] <;>
        first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | simp only [armed, TcpEffect.armedFinWait2]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have closingKept (inactive : c2.state ≠ .FinWait2 ∨ c2.orphaned = false) :
        c2.timers.time_wait = r.timers.time_wait ∧ c2.tw_at_far = r.tw_at_far := by
      rcases hcase with h | h | ⟨-, _, _, h, -⟩
      · rw [h]; exact ⟨rfl, rfl⟩
      · rw [h] at inactive ⊢
        cases owner : r.orphaned <;> simp [armed, TcpEffect.armedFinWait2, owner] at inactive ⊢
      · rw [h] at inactive ⊢
        cases owner : r.orphaned <;> simp [armed, TcpEffect.armedFinWait2, owner] at inactive ⊢
    -- The RTO after the ACK of our SYN (RFC 6298 sections 2.1 to 2.5 and 5.7).
    have synRange : 1000 ≤ c2.rtt.rto.val ∧ c2.rtt.rto.val ≤ 60000 := by
      by_cases hsa : opened.send.iss.val < opened.send.una.val
      · rw [hcr.1]
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg)
          (r_obs hsa advancing).2 old_config rtoLo rtoHi
      · have heq : opened.incarnation.send.una = opened.incarnation.send.iss :=
          UScalar.eq_of_val_eq (by
            change ¬ c.send.iss.val < c.send.una.val at hsa
            change c.send.una.val = c.send.iss.val
            have := issUna; omega)
        obtain ⟨step5, c5, hrun5, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.accept_ack_syn_observation_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
            mask sendRing
            (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
            (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
        rw [hgo] at hrun5
        obtain ⟨-, hc5⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun5)
        obtain ⟨x, valid, cfg, began, obs, -⟩ := syn heq advancing
        obtain ⟨lo, hi⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began rtoLo rtoHi
        rw [hc5]
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg) (row := c5) obs
          (cfg.trans old_config) lo hi
    have h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases hcase with h | h | ⟨-, idl, w', h, -⟩
      · rw [h, r_st]
        rcases openedState with e | f
        · exact Or.inl e
        · exact Or.inr (Or.inl f)
      · rw [h]; exact Or.inr (Or.inr (by simp only [armed, TcpEffect.armedFinWait2]; split <;> rfl))
      · rw [h]; exact Or.inr (Or.inr (by simp only [armed, TcpEffect.armedFinWait2]; split <;> rfl))
    -- The receive tail, with or without <FIN>.
    obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, -, -, -, -, keep, -, hst6, -, -, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot hseg
        hrst past hack ownFin hverd hrfin hnoKept hbytes (by rw [hacc]; exact hgo) hrun
    have hc' : c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes } :=
      TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
    obtain ⟨hc5s, -, -, h5rt, -, h5tw, h5per, h5wake, -, -, h5off, h5on⟩ :=
      TcpLayerOldSyn.entered_shape (c2 := c2)
        (by rw [hrecv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
    have frame6 := keep.frame
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame6
    have t_rt' : c6.timers.retransmit = c5.timers.retransmit := keep.retransmit
    have t_tw' : c6.timers.time_wait = c5.timers.time_wait := keep.time_wait
    have t_per' : c6.timers.persist = c5.timers.persist := keep.persist
    have k52 : c5.now = c2.now ∧ c5.rtt = c2.rtt ∧ c5.retrans = c2.retrans ∧
        c5.outstanding_since = c2.outstanding_since ∧ c5.reopen = c2.reopen ∧ c5.send = c2.send ∧
        c5.agreed = TcpLayerOldSyn.agreedAfter sg c2.agreed ∧ c5.idle = c2.idle ∧ c5.keep_alive_ms = c2.keep_alive_ms ∧
        c5.user_timeout_ms = c2.user_timeout_ms ∧
        c5.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧ c5.state = c2.state := by
      rw [hc5s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have kc : c'.now = c5.now ∧ c'.rtt = c5.rtt ∧ c'.retrans = c5.retrans ∧
        c'.outstanding_since = c5.outstanding_since ∧ c'.reopen = c5.reopen ∧ c'.send = c5.send ∧
        c'.agreed = c5.agreed ∧ c'.idle = c5.idle ∧ c'.keep_alive_ms = c5.keep_alive_ms ∧
        c'.user_timeout_ms = c5.user_timeout_ms ∧
        c'.incarnation.tw_at_far = c6.incarnation.tw_at_far ∧ c'.state = c6.state ∧
        c'.timers = c6.timers ∧ c'.keep_alive_at = c6.keep_alive_at ∧
        c'.user_timeout_at = c6.user_timeout_at ∧ c'.keep_alive_owed = c5.keep_alive_owed ∧
        c'.keep_alive_from = c5.keep_alive_from ∧ c'.last_heard = c5.last_heard ∧
        c'.probes_unanswered = c5.probes_unanswered ∧ c'.probe_answered = c5.probe_answered ∧
        c'.send_cold = c5.send_cold ∧ c'.last_keep_alive = c5.last_keep_alive := by
      rw [hc', frame6]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨kNow5, kRtt5, kRetrans5, kOs5, kReopen5, kSend5, kAgr5, kIdle5, kKam5, kUtm5, kTwf6, kSt6,
      kTm, kKa6, kUt6, kKao5, kKaf5, kLh5, kPr5, kPa5, kSc5, kLka5⟩ := kc
    have kTwf5 : c'.incarnation.tw_at_far = c5.incarnation.tw_at_far := kTwf6.trans keep.tw_at_far
    obtain ⟨n52, rtt52, retrans52, os52, reopen52, send52, agr52, idle52, kam52, utm52, twf52, -⟩ :=
      k52
    have kIdleC : c'.idle = c.idle := kIdle5.trans (idle52.trans hidle2)
    -- `heard` on an idle row clears the probe count, and the steps up to the text stage keep it.
    have hpr5 : c2.idle = .On → c5.probes_unanswered = 0#u8 := by
      intro hon2
      obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now
      rw [hc3] at hc3'
      obtain rfl := TcpLayerArrive.ok_inj hc3'
      have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
        by_cases hAS : rxInWin c seg = true ∧ c3.agreed.stamps = .On
        · obtain ⟨hA, hs⟩ := hAS
          obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c3 sg
            (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact recvLimit)
          rw [hc4a hA hs] at hc4'
          obtain rfl := TcpLayerArrive.ok_inj hc4'
          cases hst_sg : sg.stamps with
          | none => simp only [hst_sg] at hform; rw [hform]
          | some q =>
            simp only [hst_sg] at hform
            obtain ⟨_, _, hform'⟩ := hform
            split at hform' <;> rw [hform']
        · rw [hc4b (fun hA => by cases hs : c3.agreed.stamps; rfl; exact absurd ⟨hA, hs⟩ hAS)]
      have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
        rw [(TcpLayerOldSyn.settled_shape settled).1]
        show p.probes_unanswered = c4.probes_unanswered
        by_cases hce : rxInWin c seg = true ∧ ce = true ∧ c4.agreed.ecn = .On
        · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
          rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
          obtain rfl := TcpLayerArrive.ok_inj hm5
          rfl
        · have hoff : rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off := fun hA hc => by
            cases he : c4.agreed.ecn
            · rfl
            · exact absurd ⟨hA, hc, he⟩ hce
          rw [hc5b hoff]
      rw [h5pr, h4pr]
      exact (TcpLayerTopCloseArrivePeerFinResidual.alive_heard_probes_unanswered (mem := mem) hc3).1 hon2
    have c2Now : c2.now = c.now := hnow2
    have kNow : c'.now = c.now := kNow5.trans (n52.trans c2Now)
    have kRtt : c'.rtt = r.rtt := kRtt5.trans (rtt52.trans hcr.1)
    have kRetrans : c'.retrans = r.retrans := kRetrans5.trans (retrans52.trans hcr.2.1)
    have kOs : c'.outstanding_since = r.outstanding_since := kOs5.trans (os52.trans hcr.2.2.1)
    have kRt : c'.timers.retransmit = r.timers.retransmit := by
      rw [kTm, t_rt', h5rt]; exact hcr.2.2.2.2.2.1
    have kPer : c'.timers.persist = r.timers.persist := by
      rw [kTm, t_per', h5per]; exact hcr.2.2.2.2.2.2.1
    -- The idle clauses.
    have c2IdleOff : c.idle = .Off →
        c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR := by
      intro hoff0
      obtain ⟨d_min, -, d_off⟩ := old_idle
      obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
      obtain ⟨i1, i2, i3⟩ := r_off hoff0
      have cFar : c.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [d_min, f_ka, f_ut, Nat.min_self]
      have rIdle : r.idle = .Off := hcr.2.2.2.2.2.2.2.symm.trans (hidle2.trans hoff0)
      rcases hcase with h | h | ⟨hon, -⟩
      · rw [h]; exact ⟨i1.trans cFar, i2.trans f_ka, i3.trans f_ut⟩
      · rw [h]
        simp only [armed, TcpEffect.armedFinWait2]
        split <;> exact ⟨i1.trans cFar, i2.trans f_ka, i3.trans f_ut⟩
      · rw [rIdle] at hon; cases hon
    have hidle_cl : (c'.user_timeout_at ≠ seq.FAR →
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
            c'.user_timeout_at.val = userTimeoutDeadline c') ∧
          KaOwedDue c') ∧
        c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val := by
      cases hid0 : c.idle with
      | Off =>
        have hoff2 : c2.idle = .Off := hidle2.trans hid0
        obtain ⟨e_tm, e_ka, e_ut, e_kao, e_kaf, e_lh, -⟩ := h5off hoff2
        obtain ⟨w1, w2, w3⟩ := c2IdleOff hid0
        obtain ⟨-, -, d_off⟩ := old_idle
        obtain ⟨-, -, f_kao⟩ := d_off hid0
        obtain ⟨-, t_idle', kKa56, kUt56, -⟩ : (c6.state = c5.state ∨ c5.idle = .Off) ∧
            c6.timers.idle = c5.timers.idle ∧ c6.keep_alive_at = c5.keep_alive_at ∧
            c6.user_timeout_at = c5.user_timeout_at ∧
            ((c6.timers.wake.val = min c6.timers.retransmit.val
              (min c6.timers.ack.val (min c6.timers.time_wait.val
                (min c6.timers.persist.val c6.timers.idle.val)))) ∨ c6.timers = c5.timers) := by
          rcases keep.deadlines with h | ⟨hon5, -⟩
          · exact h
          · rw [idle52, hoff2] at hon5; cases hon5
        have ka' : c'.keep_alive_at = seq.FAR := (kKa6.trans kKa56).trans (e_ka.trans w2)
        have ut' : c'.user_timeout_at = seq.FAR := (kUt6.trans kUt56).trans (e_ut.trans w3)
        have kao' : c'.keep_alive_owed = conn.KeepAlive.No :=
          kKao5.trans ((e_kao.trans (hcr.2.2.2.2.1.trans r_kao)).trans f_kao)
        have hfar_idle : c'.timers.idle = seq.FAR := by rw [kTm, t_idle', e_tm]; exact w1
        refine ⟨fun hne => absurd ut' hne, fun hne => absurd hfar_idle hne,
          ⟨by rw [hfar_idle, ka', ut', Nat.min_self], fun _ => kao',
            fun _ => ⟨ka', ut', kao'⟩,
            (fun hon' => by rw [kIdleC, hid0] at hon'; cases hon'), KaOwedDue.of_no kao'⟩,
          by rw [kKaf5, e_kaf, hkaf2, kNow]; exact old_kaf,
          by rw [kLh5, e_lh, hlh2, kNow]; exact old_lh⟩
      | On =>
        have hon2 : c2.idle = .On := hidle2.trans hid0
        obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := h5on.1 hon2 (by rw [hkam2]; exact old_kam)
          (by rw [hutm2]; exact old_utm)
          (by rw [hkam2, hutm2]; intro hb; rw [old_iff.mpr hb] at hid0; cases hid0)
          (by
            rw [hiss2, huna2]
            simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
            exact issUna.trans (Nat.le_of_lt advancing))
          (by
            rw [hcr.2.2.1, c2Now]
            change r.incarnation.outstanding_since.val ≤ _
            rcases r_os with h | h <;> rw [h] <;> first | exact old_os | exact le_rfl)
        have hcl' : IdleClauses c' := by
          rcases keep.deadlines with ⟨hst | hoff5, t_idle6, kKa56, kUt56, -⟩ |
            ⟨-, hka6, hut6, hidl6, -⟩
          · -- the state kept: the row `c5` read through `IdleView`
            have v : IdleView c5 c' :=
              ⟨kSt6.trans hst, kIdle5, kKao5, kKam5, kUtm5, kSend5, kKaf5, kPr5, kRtt5, kPa5, kOs5,
                kLh5, kKa6.trans kKa56, kUt6.trans kUt56, kNow5, by rw [kTm]; exact t_idle6,
                by rw [kTm]; exact t_rt', kReopen5, kRetrans5, kSc5, kLka5⟩
            exact hcl.congr v (by rw [hc', frame6]) (Or.inl (by
              rw [h5st]; rcases h2st with h | h | h <;> rw [h] <;> nofun))
          · rw [idle52, hon2] at hoff5; cases hoff5
          · -- a peer FIN taken on an idle row: the deadlines re-armed for the new state
            have hft' : HasFourTuple c'.state := by
              rw [kSt6]
              rcases hst6 with ⟨e, -⟩ | ⟨-, h56, -⟩
              · rw [e, h5st]; rcases h2st with h | h | h <;> rw [h] <;> trivial
              · rcases h56 with ⟨_, e⟩ | ⟨_, e⟩
                · rw [e]; trivial
                · rw [e]; trivial
            exact TcpLayerTopCloseArrivePeerFinResidual.idleClauses_of_rearm c'
              (kIdleC.trans hid0) hft'
              (by rw [kKam5, kam52, hkam2]; exact old_kam) (by rw [kUtm5, utm52, hutm2]; exact old_utm)
              (kKao5.trans e_kao) (kPr5.trans (hpr5 hon2))
              (kKaf5.trans (e_kaf.trans (c2Now.trans kNow.symm)))
              (by
                rw [kOs, kNow]
                change r.incarnation.outstanding_since.val ≤ _
                rcases r_os with h | h <;> rw [h] <;> first | exact old_os | exact le_rfl)
              (by
                rw [kSend5, send52, hiss2, huna2]
                simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
                exact issUna.trans (Nat.le_of_lt advancing))
              (by rw [hc']; exact hka6) (by rw [hc']; exact hut6)
              (by rw [kTm, kKa6, kUt6]; exact hidl6)
        exact ⟨hcl'.ut_valid, hcl'.idle_pos,
          ⟨hcl'.idle_min, fun _ => kKao5.trans e_kao,
            (fun hoff' => by rw [kIdleC, hid0] at hoff'; cases hoff'),
            fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩, KaOwedDue.of_no (kKao5.trans e_kao)⟩,
          by rw [kKaf5, e_kaf, kNow, c2Now], by rw [kLh5, e_lh, kNow, c2Now]⟩
    refine ⟨?rto, ?persistFloor, ?persistWake, ?twOnly, hidle_cl.1, hidle_cl.2.1,
      hidle_cl.2.2.1, ?wake, by rw [kReopen5, reopen52, hcr.2.2.2.1]; exact r_ftw,
      by rw [kKam5, kam52, hkam2]; exact old_kam,
      by rw [kUtm5, utm52, hutm2]; exact old_utm,
      by rw [kIdle5, kKam5, kUtm5, idle52, kam52, utm52, hidle2, hkam2, hutm2]; exact old_iff,
      by rw [kRtt, ← hcr.1]; exact synRange.1, by rw [kRtt, ← hcr.1]; exact synRange.2,
      hidle_cl.2.2.2.1, ?us, ?os, hidle_cl.2.2.2.2, ?ps⟩
    case rto =>
      intro finite
      rw [kRt] at finite ⊢
      rw [kNow, kRtt]
      have lo : 1000 ≤ r.rtt.rto.val := by rw [← hcr.1]; exact synRange.1
      have deadline : (core.num.U64.saturating_add c.now
          (TcpEffect.rtoMs r)).val ≤ r.timers.retransmit.val := by
        rcases r_rt with far | running | ⟨full, noEcho, hold, _⟩
        · exact absurd far finite
        · exact running
        · have := r_held advancing full (Or.inl ⟨noEcho, hold⟩)
          rw [r_now] at this
          exact this
      exact ⟨c.now.val, le_rfl, floor_of_deadline r c.now _ lo deadline⟩
    case persistFloor =>
      intro finite
      rw [kPer, r_pers] at finite ⊢
      rw [kNow]
      exact old_persist_floor finite
    case persistWake =>
      intro finite
      have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kPer.trans (r_pers.trans far))
      rcases old_persist_wake oldFinite with eq | ⟨stamps, bound⟩
      · left
        rw [kSend5, send52, hnxt2, huna2]
        have hlt : opened.send.next < ack := by
          change c.send.next.val < ack.val
          rw [eq]; exact advancing
        simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte, hlt]
      · right
        refine ⟨by rw [kAgr5, agr52, hagr2, TcpLayerOldSyn.agreedAfter_ecn]; exact stamps, ?_⟩
        rw [kPer, r_pers]
        exact bound.trans (Nat.add_le_add_right hclk 1)
    case twOnly =>
      intro inactive
      have before : c2.state ≠ .FinWait2 ∨ c2.orphaned = false := by
        by_cases waiting : c2.state = .FinWait2
        · right
          have finalWaiting : c'.state = .FinWait2 := by
            rcases hst6 with ⟨same, _⟩ | ⟨_, ⟨hs, _⟩ | ⟨hs, _⟩, _⟩
            · exact kSt6.trans (same.trans (h5st.trans waiting))
            all_goals rw [h5st, waiting] at hs; cases hs
          have owner : c'.orphaned = c2.orphaned := by rw [hc', frame6, hc5s]
          exact owner ▸ inactive.2.resolve_left (fun other => other finalWaiting)
        · exact Or.inl waiting
      obtain ⟨keptTimer, keptMarker⟩ := closingKept before
      rw [kTm, t_tw', h5tw, keptTimer, r_tw.1,
        show c'.incarnation.tw_at_far = r.incarnation.tw_at_far from kTwf5.trans (twf52.trans keptMarker), r_tw.2.1]
      exact old_tw_only
    case wake =>
      rcases keep.deadlines with ⟨-, -, -, -, t_wake'⟩ | ⟨-, -, -, -, hw6⟩
      swap
      · rw [kTm]; exact hw6
      · rcases t_wake' with h | h
        · rw [kTm]; exact h
        · rw [kTm, h]
          rcases h5wake with h' | h'
          · exact h'
          · rw [h']
            rcases hcase with h2 | h2 | ⟨-, idl, w', h2, hw⟩
            · rw [h2]
              rcases r_tw.2.2 with h3 | h3
              · exact h3
              · rw [h3]; exact old_wake
            · rw [h2]
              cases owner : r.orphaned
              · simp only [armed, TcpEffect.armedFinWait2, owner, Bool.false_eq_true, ↓reduceIte]
                rcases r_tw.2.2 with h3 | h3
                · exact h3
                · rw [h3]; exact old_wake
              · simp only [armed, TcpEffect.armedFinWait2, owner, ↓reduceIte]
                exact TcpEffect.wakeOf_val _
            · rw [h2]
              exact hw
    case us =>
      rw [kRetrans, kNow]
      change r.incarnation.retrans.una_since.val ≤ _
      rcases r_us with h | h <;>
        rw [show r.retrans.una_since = _ from congrArg Prod.fst h] <;> first | exact old_us | exact le_rfl
    case os =>
      rw [kOs, kNow]
      change r.incarnation.outstanding_since.val ≤ _
      rcases r_os with h | h <;> rw [h] <;> first | exact old_os | exact le_rfl
    case ps =>
      rw [kRetrans, kNow]
      change r.incarnation.retrans.probe_since = _ ∨ r.incarnation.retrans.probe_since.val ≤ _
      rcases r_ps with h | h <;> rw [h]
      · exact old_ps
      · exact Or.inl rfl

#print axioms synRecv_go_timer_clauses

end TcpLayerTopHandshakeSynRecvGoTimers
