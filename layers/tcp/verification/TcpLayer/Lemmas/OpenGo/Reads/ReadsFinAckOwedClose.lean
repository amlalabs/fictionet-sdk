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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoLogFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies.CloseGoAliveSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGo (tailEcn ecnB IdleView)
open TcpLayerTopRowRecovery (RowRecovery TailKeep)
open TcpLayerTopRowReads (RowReads effProbeAny)
open TcpLayerTopCloseArriveTextSpec (TailFrame)
open TcpLayerTopHandshakeSynRecvGoTail (GoVerdict)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoReads

section Steps

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **What the receive tail of an ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2 row
keeps** (`OpenTailOut`): `heard` clears the keep-alive count or keeps the row
(`heard_probes`); the Timestamps and ECN steps keep the idle view
(`IdleView`); the text stage changes only `TailFrame`'s fields and the final
row only the ACK owed and `owes`. The ECN-Echo owed is the ECN steps'
(`pre_text_shape_any`). -/
theorem open_tail_keeps (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (out : TcpLayerTopOpenGoTail.OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    (c2.idle = .On → c'.probes_unanswered = 0#u8) ∧
    (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
    c'.challenge = c2.challenge ∧ c'.now = c2.now ∧ c'.probe_answered = c2.probe_answered ∧
    (c'.ecn.ece_owed = true → c2.ecn.ece_owed = true ∨ c2.agreed.ecn = .On) := by
  obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  obtain ⟨h5, -, -, -, -, -, -, -, -, -, -, -, ece5⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have f6 := step.frame
  unfold TailFrame at f6
  have k6 : c6.probes_unanswered = c5.probes_unanswered ∧ c6.challenge = c5.challenge ∧
      c6.now = c5.now ∧ c6.probe_answered = c5.probe_answered ∧ c6.ecn = c5.ecn := by
    rw [f6]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have k' : c'.probes_unanswered = c6.probes_unanswered ∧ c'.challenge = c6.challenge ∧
      c'.now = c6.now ∧ c'.probe_answered = c6.probe_answered ∧ c'.ecn = c6.ecn := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have k5 : c5.challenge = c2.challenge ∧ c5.now = c2.now ∧
      c5.probe_answered = c2.probe_answered := by
    rw [h5]; exact ⟨rfl, rfl, rfl⟩
  -- The Timestamps step (an acceptable segment only) and the ECN steps keep the idle view.
  have v34 : IdleView c3 c4 := by
    by_cases hA : rxInWin c s = true
    · cases hs : c3.agreed.stamps
      · rw [a3 (fun _ => hs)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hnext : c3.recv.next.val < seq.LIMIT.val := by
          obtain ⟨c3', hc3', hc3eq, -⟩ :=
            TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
          rw [a1] at hc3'
          obtain rfl := TcpLayerArrive.ok_inj hc3'
          rw [hc3eq]; show c2.recv.next.val < _; exact hlim2
        obtain ⟨c4', hc4', hform⟩ :=
          TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
            (eM := eM) c3 sg hnext
        rw [a2 hA hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none =>
          intro hform; rw [hform]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some q0 =>
          rcases q0 with ⟨_, _⟩
          rintro ⟨_, -, hform⟩
          rw [hform]
          split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [a3 (fun h => absurd h hA)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have v45 : IdleView c4 c5 := by
    by_cases hce : rxInWin c s = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hm5, _, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [a4 hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : rxInWin c s = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [a5 hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpu : c'.probes_unanswered = c3.probes_unanswered :=
    k'.1.trans (k6.1.trans (v34.trans v45).probes_unanswered)
  obtain ⟨h3on, h3off⟩ := heard_probes a1
  refine ⟨fun hon => hpu.trans (h3on hon), fun hoff => by rw [hpu, h3off hoff],
    k'.2.1.trans (k6.2.1.trans k5.1), k'.2.2.1.trans (k6.2.2.1.trans k5.2.1),
    k'.2.2.2.1.trans (k6.2.2.2.1.trans k5.2.2), fun h => ?_⟩
  have h5e : c'.ecn.ece_owed = c5.ecn.ece_owed := by rw [k'.2.2.2.2, k6.2.2.2.2]
  exact ece_of_tail (b := rxInWin c s && ce) (h5e.trans ece5) h

#print axioms open_tail_keeps

/-- **What the receive tail of a CLOSE-WAIT / CLOSING / LAST-ACK row keeps**
(`close_tail_any`: the final row is the ACK stage's but for the timers,
keep-alive, Timestamps, ECN-echo and ACK-owed fields; `close_tail_heard`: the
keep-alive count). -/
theorem close_tail_keeps (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    (c2.idle = .On → c'.probes_unanswered = 0#u8) ∧
    (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
    c'.challenge = c2.challenge ∧ c'.now = c2.now ∧ c'.probe_answered = c2.probe_answered ∧
    (c'.ecn.ece_owed = true → c2.ecn.ece_owed = true ∨ c2.agreed.ecn = .On) := by
  obtain ⟨-, -, -, hnow, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -, -, hece, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  obtain ⟨t_on, t_off⟩ := TcpLayerTopCloseArriveClosingGoReplies.close_tail_heard lwB lwE env
    hst hrfin hseg hrst hsyn hack hverd hgo hrun
  refine ⟨fun h => (t_on h).1, t_off, by rw [hshape], hnow, by rw [hshape], fun h => ?_⟩
  exact ece_of_tail (b := rxInWin c s && ce) hece h

#print axioms close_tail_keeps

/-- **`recv_fin_state` across the receive tail of a CLOSE-WAIT / CLOSING /
LAST-ACK row** (`close_tail_any`): the peer's FIN stays taken (the receive side
is the old row's) and the state stays out of FIN-WAIT-1. -/
theorem close_tail_recvFinState (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    TcpLayerTopRowReads.RecvFinState c' := by
  obtain ⟨-, h2st, hst', -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hrecv : c'.recv = c2.recv := by rw [hshape]
  have hfin : c'.recv.fin = true := by rw [hrecv, h2recv]; exact hrfin
  refine TcpLayerTopRowReads.recvFinState_of_fin hfin ?_
  rw [hst']
  rcases h2st with e | e | e | e <;> rw [e] <;> intro h <;> cases h

#print axioms close_tail_recvFinState

/-- **`FinAckOwed` after a CLOSE-WAIT, CLOSING or LAST-ACK row's step**: the
row took the peer's FIN before. The ACK stage keeps the ACK owed and, outside
TIME-WAIT, the delayed-ACK timer (`close_ack_stage_owed`); the tail keeps the
timer outside TIME-WAIT and never clears the ACK owed (`close_tail_any`). -/
theorem reads_finAckOwed_close (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
    (old : TcpLayerTopRowReads.FinAckOwed c) : TcpLayerTopRowReads.FinAckOwed c' := by
  intro _ ntw _ tack
  obtain ⟨-, -, hst', -, -, -, -, -, -, -, -, -, -, -, -, htm, -, -, -, -, -, -, -, howed, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  obtain ⟨owed, tmr⟩ :=
    TcpLayerTopCloseArriveClosingGoMatch.close_ack_stage_owed lwB lwE env hm hst hrfin hseg hrst
      hsyn hack hverd hgo hrun
  have hta : c'.timers.ack = c2.timers.ack := by
    rcases htm with ⟨-, h, -⟩ | ⟨htw2, -⟩
    · exact h
    · exact absurd (hst'.trans htw2) ntw
  have hc4 : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hcntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> nofun
  apply howed
  rw [owed]
  exact old hc4 hcntw hrfin (by rw [← tmr ntw, ← hta]; exact tack)

#print axioms reads_finAckOwed_close

/-- **`RtoArmed` after the ACK stage of an open row that stays out of TIME-WAIT**
(RFC 6298 section 5). An ACK of new data short of SND.MAX leaves the timer armed
(`AckRtoArmed`; its held case is outside a timer hold); a full ACK leaves nothing
outstanding. An ACK of nothing new keeps SND.UNA, SND.MAX, the clock and the RTT
state, never clears the timer hold (`same_ack_ecn_walk`, `same_ack_handle_ece`,
`duplicate_ecn`), and keeps the timer or arms it at now + RTO (`handle_ece`):
the old row's disjunct, or `rto_deadline_armed`. -/
theorem ack_rtoArmed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (h2tw : c2.state ≠ .TimeWait) (old : TcpLayerTopRowReads.RtoArmed c) :
    TcpLayerTopRowReads.RtoArmed c2 := by
  intro _ hold lt
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have h2nc : c2.state ≠ .Closed := by
    rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rcases env.state with h | h | h | h | h | h <;> rw [h] <;> nofun
    · nofun
    · nofun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have a_fa := inRangeFacts.fin_transition
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data: armed short of SND.MAX, nothing outstanding at it.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      rw [hu2, a_max] at lt
      exact lt
    rcases harmed hadv hackmax h2nc h2tw with h | h | ⟨hh, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [hh] at hold; cases hold
  · -- An ACK of nothing new.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    have hu2 : c2.send.una = c.send.una := by rw [a_una]; simp [hadv]
    have lt0 : c.send.una.val < c.send.max.val := by
      rw [hu2, a_max] at lt
      exact lt
    -- the timer hold is never cleared
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
        hecev, hcall, hskip, hframe, -, -, -, -, -, hdup0, hnodup0, hk30, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE env.sacked hlim env.cong env.state
        hgo hlift hle
    have hk3 : TcpLayerTopDataGeneralGoSameAckFields.EcnKeep s3 c2 ∨
        TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 :=
      (hk30.imp_left (Or.imp_left And.left)).resolve_right fun hcl => h2tw hcl.2
    have fmss := hframe.mss_kept
    obtain ⟨-, -, -, c24, -, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (iR := iR) (iM := iM)
        (eR := eR) (eM := eM) (sg := sg) e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss hecev
        hcall hskip
    have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
    have d2 : s3.ecn.timer_hold = s2.ecn.timer_hold := by
      by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
      · exact (TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2
          (hdup0 hB.1 hB.2)).2.1
      · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
        rw [this]
    have khold : c2.ecn.timer_hold = s3.ecn.timer_hold := by
      rcases hk3 with k | k
      · rw [k.1]
      · rw [k.1]
        unfold TcpLayerArrive.sackEntryEcn
        split <;> rfl
    have hold0 : c.ecn.timer_hold = false := by
      cases h : c.ecn.timer_hold
      · rfl
      · have := c24 h
        rw [← d2, ← khold, hold] at this
        cases this
    -- the RTT state kept, the timer kept or armed at now + RTO
    have fin : ∀ (rt : c2.rtt = c.rtt) (e : c2.timers.retransmit = c.timers.retransmit ∨
        c2.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)),
        c2.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ c2.now.val + max 1000 c2.rtt.rto.val := by
      intro rt e
      rcases e with e | e
      · exact TcpLayerTopRowReads.rtoDisj_of_same e (congrArg (·.rto) rt) (by rw [a_now])
          (old four hold0 lt0)
      · rw [e, a_now, rt]
        exact TcpLayerTopDataGeneralGo.rto_deadline_armed c
    obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, hfa⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
        sack_len ack hlift hrangeInside env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hrun3
    obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    subst c3
    obtain ⟨r_rtt, -, -, ⟨r_rt, -⟩, -⟩ := r_same hadv
    have viaR : c2.rtt = r.rtt → c2.timers.retransmit = r.timers.retransmit →
        c2.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ c2.now.val + max 1000 c2.rtt.rto.val :=
      fun e1 e2 => fin (e1.trans r_rtt) (by rw [e2]; exact r_rt)
    obtain ⟨hF, hW1, hC⟩ := hfa
    cases hf : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, e⟩ := hF hf
      rw [e] at viaR ⊢
      exact viaR rfl rfl
    · by_cases h1 : c.state = .FinWait1
      · obtain ⟨-, off, on⟩ := hW1 hf h1
        cases hid : r.idle <;>
          first | rw [off hid] at viaR ⊢ | (obtain ⟨_, _, e, -⟩ := on hid; rw [e] at viaR ⊢)
        all_goals
          unfold TcpEffect.armedFinWait2 at viaR ⊢
          by_cases armed : r.orphaned = true <;>
            simp only [armed, ↓reduceIte] at viaR ⊢ <;> exact viaR (by trivial) (by trivial)
      by_cases h2 : c.state = .Closing
      · obtain ⟨-, tm, e, -⟩ := hC hf h2
        exact absurd (show c2.state = .TimeWait by rw [e]) h2tw
      by_cases h3 : c.state = .LastAck
      · obtain ⟨hdrop, -⟩ := (a_fa.2 hf).2.2.1 h3
        cases hdrop
      obtain ⟨s_rtt, -, -, ⟨s_rt, -⟩, -⟩ := hsame h1 h2 h3 hrangeInside hadv
      exact fin s_rtt s_rt

#print axioms ack_rtoArmed

/-- **The receive tail of a CLOSE-WAIT, CLOSING or LAST-ACK row** keeps the send
buffer and the send sequence (`close_tail_any`), and a CLOSING row after the
step was CLOSING before it (`ack_go_facts`: the ACK stage moves CLOSING only to
TIME-WAIT). -/
theorem close_tail_buffer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    c'.send_buffer = c2.send_buffer ∧ c'.send = c2.send ∧
      (c'.state = .Closing → c.state = .FinWait1 ∨ c.state = .Closing) := by
  obtain ⟨-, -, hst', -, -, -, -, -, k_send, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env hgo
  refine ⟨by rw [hshape], k_send, fun hcl => ?_⟩
  rw [hst'] at hcl
  rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
  · rw [← e]; exact Or.inr hcl
  · rw [e] at hcl; cases hcl
  · rw [e] at hcl; cases hcl

#print axioms close_tail_buffer

end Steps
end TcpLayerTopOpenGoReads
