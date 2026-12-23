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
import TcpLayer.Lemmas.Frame.Outer.AckWithKeepsBinding
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Frame.ButKarn
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.OwedReplies
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Reply
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoMatch

section Keep

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The match of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoMatch`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Seventh check, CLOSING and LAST-ACK: "Ignore the segment text."

On a CLOSING or LAST-ACK row whose ACK check answered `Go` with the row `c2`,
the processed row `c'` is `c2` but for the fields the receive tail sets
(`TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`), and `c2` is the old
row `c` but for the ACK stage's writes
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`).
The record's new last log is `procInc inc (.received x m :: es)`, `es` the
reaction entries (`ReactEntry`).

* `CloseGoKeep`, `close_go_keep`: the parts of `c'` that are `c`'s (the
  sequence numbers but SND.UNA, the FIN, the receive side, the clock, the
  ends, the Agreed, the settings and the generation), and the ACK window the
  ACK stage records. `c'` is in CLOSING, LAST-ACK or TIME-WAIT.
* `phase_snoc_synchronized`: a synchronized log stays synchronized after a
  received segment without SYN.
* `close_go_log_fields` (`CloseGoLogFields`): the fields of `RowMatchesInc`
  that read the log through observers a received segment without SYN and
  the reaction entries keep, or that say nothing in CLOSING, LAST-ACK and
  TIME-WAIT, for `c'` against the new last log.
-/

/-- The parts of the processed CLOSING or LAST-ACK row that are the old row's,
and the ACK window the ACK stage records. -/
structure CloseGoKeep (c c' : conn.Conn B E) (sg : arrive.Seg) (s : Segment) : Prop where
  state : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait
  iss : c'.send.iss = c.send.iss
  max : c'.send.max = c.send.max
  una_ge : c.send.una.val ≤ c'.send.una.val
  una_le : c'.send.una.val ≤ c'.send.max.val
  fin : c'.send.fin = c.send.fin
  recv : c'.recv = c.recv
  now : c'.now = c.now
  ends : c'.ends = c.ends
  agreed : c'.agreed = c.agreed
  nagle : c'.nagle = c.nagle
  idle : c'.idle = c.idle
  opened : c'.opened = c.opened
  keep_alive_ms : c'.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : c'.user_timeout_ms = c.user_timeout_ms
  generation : c'.generation = c.generation
  tos : c'.tos = c.tos
  hop_limit : c'.hop_limit = c.hop_limit
  settings : c'.settings = c.settings
  has_rx_ack_window : c'.has_rx_ack_window = true
  last_rx_ack_window : c'.last_rx_ack_window = sg.window
  recv_buffer : c'.recv_buffer = c.recv_buffer
  early : c'.early = c.early
  /-- A reply outside the window moves the time of the last paced reply, unless it is withheld. -/
  recv_cold : c'.recv_cold = { c.recv_cold with
    ts_recent_at := c'.recv_cold.ts_recent_at
    invalid_ack_at := TcpLayerGoReply.goReplyStamp c s }
  /-- A withheld reply leaves the receive side as it was. -/
  withheld : TcpLayerGoReply.goReplyPaced c s = true → TcpLayerGoReply.BareKept c c'
  /-- The row stays in CLOSING or LAST-ACK unless the ACK covers our FIN in
  CLOSING (RFC 9293 section 3.10.7.4: "enter the TIME-WAIT state"). -/
  stays : c'.state ≠ .TimeWait → c'.state = c.state
  to_tw : c'.state = .TimeWait → c.state = .Closing
  /-- The ACK covers our FIN exactly when the row enters TIME-WAIT (a LAST-ACK row whose FIN
  is acknowledged closes, which `Go` excludes). -/
  fin_acked : ∀ at' : U64, c.send.fin = .Sent at' → (at'.val < c'.send.una.val ↔ c'.state = .TimeWait)
  tw_fin_sent : c'.state = .TimeWait → ∃ at' : U64, c.send.fin = .Sent at'
  /-- Entering TIME-WAIT stops the retransmission timer. -/
  tw_retransmit : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR
  repair : c'.congestion.repair = c.congestion.repair
  /-- The ACK keeps the SMSS. -/
  mss : c'.congestion.mss = c.congestion.mss
  orphaned : c'.orphaned = c.orphaned
  ended : c.incarnation.ended = none → c'.incarnation.ended = none

/-- **What the processed CLOSING or LAST-ACK row keeps** (see `CloseGoKeep`),
for any segment the ACK check takes: acceptable, or outside the window with
the zero-window allowance (RFC 9293 section 3.10.7.4, first check: "special
allowance should be made to accept valid ACKs"), and a FIN on a row the ACK
moved to TIME-WAIT too (eighth check, TIME-WAIT STATE: "Restart the 2 MSL
time-wait timeout"), from `TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any`. -/
theorem close_go_keep_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    CloseGoKeep c c' sg s := by
  obtain ⟨-, hst2, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, hrecv2, hshape, hrc, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨hsend, hstate, hgen, hiss, hmax, hge, hle⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', _, hout, hin2, _, _, _, _, _, _, _, _, _, ackRepair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  have ackMss := (TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
    lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
    (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded hflight hgo).2.2
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_now := inRangeFacts.clock_kept
  have a_ends := inRangeFacts.ends_kept
  have a_agreed := inRangeFacts.agreed_kept
  have a_nagle := inRangeFacts.nagle_kept
  have a_idle := inRangeFacts.idle_kept
  have a_opened := inRangeFacts.opened_kept
  have a_kam := inRangeFacts.keep_alive_ms_kept
  have a_utm := inRangeFacts.user_timeout_ms_kept
  have a_gen := inRangeFacts.generation_kept
  have a_tos := inRangeFacts.tos_kept
  have a_hop := inRangeFacts.hop_limit_kept
  have a_rc := inRangeFacts.recv_cold_kept
  have a_settings := inRangeFacts.settings_kept
  have a_has := inRangeFacts.has_rx_ack_window
  have a_last := inRangeFacts.last_rx_ack_window
  have a_fa := inRangeFacts.fin_transition
  have a_fin : c2.send.fin = c.send.fin ∧ (c2.state ≠ .TimeWait → c2.state = c.state) ∧
      (c2.state = .TimeWait → c.state = .Closing) ∧
      (∀ at' : U64, c.send.fin = .Sent at' →
        (at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val) ↔
          c2.state = .TimeWait)) ∧
      (c2.state = .TimeWait → ∃ at' : U64, c.send.fin = .Sent at') ∧
      (c2.state = .TimeWait → c2.timers.retransmit = seq.FAR) := by
    obtain ⟨hF, hT⟩ := a_fa
    have notTw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, hs, -, -, hf, -⟩ := hF hfa
      refine ⟨hf, fun _ => hs, fun htw => absurd (hs.symm.trans htw) notTw, fun at' hfs => ?_,
        fun htw => absurd (hs.symm.trans htw) notTw, fun htw => absurd (hs.symm.trans htw) notTw⟩
      rw [hfs] at hfa
      simp only [decide_eq_false_iff_not] at hfa
      exact ⟨fun h => absurd h hfa, fun htw => absurd (hs.symm.trans htw) notTw⟩
    · obtain ⟨-, hC, hL, -⟩ := hT hfa
      rcases hst with h | h | h
      · exfalso
        cases hcf : c.send.fin with
        | Sent at' => exact hcwfin h at' hcf
        | _ => rw [hcf] at hfa; cases hfa
      · obtain ⟨-, hs, -, -, -, hf, -, hrtf, -⟩ := hC h
        refine ⟨hf, fun hne => absurd hs hne, fun _ => h, fun at' hfs => ?_, fun _ => ?_,
          fun _ => hrtf⟩
        · rw [hfs] at hfa
          simp only [decide_eq_true_eq] at hfa
          exact ⟨fun _ => hs, fun _ => hfa⟩
        · cases hcf : c.send.fin with
          | Sent at' => exact ⟨at', rfl⟩
          | _ => rw [hcf] at hfa; cases hfa
      · obtain ⟨hdrop, -⟩ := hL h
        cases hdrop
  have hrecv : c'.recv = c2.recv := by rw [hshape]
  have hnow : c'.now = c2.now := by rw [hshape]
  have hends : c'.ends = c2.ends := by rw [hshape]
  have hagreed : c'.agreed = c2.agreed := by rw [hshape]
  have hnagle : c'.nagle = c2.nagle := by rw [hshape]
  have hidle : c'.idle = c2.idle := by rw [hshape]
  have hopened : c'.opened = c2.opened := by rw [hshape]
  have hkam : c'.keep_alive_ms = c2.keep_alive_ms := by rw [hshape]
  have hutm : c'.user_timeout_ms = c2.user_timeout_ms := by rw [hshape]
  have htos : c'.tos = c2.tos := by rw [hshape]
  have hhop : c'.hop_limit = c2.hop_limit := by rw [hshape]
  have hsettings : c'.settings = c2.settings := by rw [hshape]
  have hhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have hlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  have hrb : c'.recv_buffer = c2.recv_buffer := by rw [hshape]
  have hea : c'.early = c2.early := by rw [hshape]
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack
    sack_len hgo
  refine ⟨by rw [hstate]; exact hst2, hiss, hmax, hge, hle, by rw [hsend]; exact a_fin.1,
    hrecv.trans hrecv2, hnow.trans a_now, hends.trans a_ends, hagreed.trans a_agreed,
    hnagle.trans a_nagle, hidle.trans a_idle, hopened.trans a_opened, hkam.trans a_kam,
    hutm.trans a_utm, hgen, htos.trans a_tos, hhop.trans a_hop, hsettings.trans a_settings,
    hhas.trans a_has, hlast.trans a_last, hrb.trans storage.1, hea.trans storage.2,
    by rw [hrc, a_rc],
    (TcpLayerGoReplyOpen.go_reply_open lwB lwE env (ce' := false) hseg
      (hverd.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3⟩) hrst hsyn hack hgo hrun
      (by rw [hstate]; rcases hst2 with h | h | h | h <;> rw [h] <;> nofun)
      (by rw [hstate]; rcases hst2 with h | h | h | h <;> rw [h] <;> nofun)).2.2,
    fun hne => ?_, fun htw => ?_, fun at' hf => ?_, fun htw => ?_, fun htw => ?_,
    by rw [hshape]; exact ackRepair, by rw [hshape]; exact ackMss,
    by rw [hshape]; exact inRangeFacts.orphaned_kept,
    fun quiet => by
      rw [show c'.incarnation.ended = c2.incarnation.ended by rw [hshape]]
      exact TcpLayerOuter.ack_with_no_end quiet hgo⟩
  · rw [hstate] at hne ⊢; exact a_fin.2.1 hne
  · rw [hstate] at htw; exact a_fin.2.2.1 htw
  · have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
      rw [hsend, a_una]; split <;> rfl
    rw [hu, hstate]; exact a_fin.2.2.2.1 at' hf
  · rw [hstate] at htw; exact a_fin.2.2.2.2.1 htw
  · rcases htm with ⟨hrt', -⟩ | ⟨-, hrtF, -⟩
    · rw [hstate] at htw; rw [hrt']; exact a_fin.2.2.2.2.2 htw
    · exact hrtF

#print axioms close_go_keep_any

end Keep

section Phase

/-- The acknowledgment of our SYN stays recorded after a received segment. -/
theorem synAcked_snoc_rx (a : Agreed) (p : List Event) (x : Rx)
    (h : (sndState a p).synAcked = true) :
    (sndState a (p ++ [.received x])).synAcked = true := by
  have e := (TcpLayerTopDataGeneralGoAckObs.observers_after a p x [] (fun _ h => by cases h)).1
  rw [List.append_nil] at e
  rw [e]
  unfold sndStep
  dsimp only
  split
  · simp [h]
  · split <;> exact h

/-- A synchronized log stays synchronized after a received segment without
SYN: the peer's SYN, our FIN and the acknowledgment of our SYN stay as they
were. -/
theorem phase_snoc_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) (hph : phase a p = .synchronized) :
    phase a (p ++ [.received x]) = .synchronized := by
  obtain ⟨hps, -, -, -, hof, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn
  have hcase : established a p = true ∨ ((peerSyn p).isSome && (ourFinSeq p).isSome) = true := by
    unfold phase at hph
    by_cases h : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
    · exact Bool.or_eq_true_iff.mp h
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hph
      split at hph
      · cases hph
      · split at hph <;> cases hph
  unfold phase
  rcases hcase with h | h
  · have hest : established a (p ++ [.received x]) = true := by
      unfold established at h ⊢
      rw [hps]
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨h1, synAcked_snoc_rx a p x h2⟩
    simp [hest]
  · rw [hps, hof]; simp [h]

#print axioms phase_snoc_synchronized

end Phase

section Log

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The fields of `RowMatchesInc` of the processed CLOSING or LAST-ACK row that
`close_go_log_fields` proves. -/
structure CloseGoLogFields (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  in_names : Fld.in_names.holds deviceMtu lwB lwE l nm row inc
  pair_eq : Fld.pair_eq.holds deviceMtu lwB lwE l nm row inc
  receive_mss_ok : Fld.receive_mss_ok.holds deviceMtu lwB lwE l nm row inc
  device_mss_sync : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc
  v6_device : Fld.v6_device.holds deviceMtu lwB lwE l nm row inc
  sent_le_now : Fld.sent_le_now.holds deviceMtu lwB lwE l nm row inc
  fin_sent_iff : Fld.fin_sent_iff.holds deviceMtu lwB lwE l nm row inc
  no_abort_call : Fld.no_abort_call.holds deviceMtu lwB lwE l nm row inc
  fin_called_iff : Fld.fin_called_iff.holds deviceMtu lwB lwE l nm row inc
  settings_sync : Fld.settings_sync.holds deviceMtu lwB lwE l nm row inc
  path_room : Fld.path_room.holds deviceMtu lwB lwE l nm row inc
  our_syns_ws : Fld.our_syns_ws.holds deviceMtu lwB lwE l nm row inc
  syn_unacked_syn_acks : Fld.syn_unacked_syn_acks.holds deviceMtu lwB lwE l nm row inc
  not_ended : Fld.not_ended.holds deviceMtu lwB lwE l nm row inc
  not_awaiting_rst : Fld.not_awaiting_rst.holds deviceMtu lwB lwE l nm row inc
  not_pending_abort : Fld.not_pending_abort.holds deviceMtu lwB lwE l nm row inc
  no_owed_rst : Fld.no_owed_rst.holds deviceMtu lwB lwE l nm row inc
  listening_eq : Fld.listening_eq.holds deviceMtu lwB lwE l nm row inc
  phase_eq : Fld.phase_eq.holds deviceMtu lwB lwE l nm row inc
  live_sync : Fld.live_sync.holds deviceMtu lwB lwE l nm row inc
  agreed_scaling_sync : Fld.agreed_scaling_sync.holds deviceMtu lwB lwE l nm row inc
  agreed_sack_sync : Fld.agreed_sack_sync.holds deviceMtu lwB lwE l nm row inc
  repair_sack_sync : Fld.repair_sack_sync.holds deviceMtu lwB lwE l nm row inc
  agreed_sync : Fld.agreed_sync.holds deviceMtu lwB lwE l nm row inc
  rx_ack_window_sync : Fld.rx_ack_window_sync.holds deviceMtu lwB lwE l nm row inc
  fin_in_closing : Fld.fin_in_closing.holds deviceMtu lwB lwE l nm row inc
  unsent_syn_no_syns : Fld.unsent_syn_no_syns.holds deviceMtu lwB lwE l nm row inc
  ecn_setup_syn_ack : Fld.ecn_setup_syn_ack.holds deviceMtu lwB lwE l nm row inc
  listen_sync : Fld.listen_sync.holds deviceMtu lwB lwE l nm row inc
  syn_sent_syns : Fld.syn_sent_syns.holds deviceMtu lwB lwE l nm row inc
  syn_recv_passive : Fld.syn_recv_passive.holds deviceMtu lwB lwE l nm row inc
  syn_recv_reopened : Fld.syn_recv_reopened.holds deviceMtu lwB lwE l nm row inc
  syn_recv_not_resumed : Fld.syn_recv_not_resumed.holds deviceMtu lwB lwE l nm row inc
  syn_recv_listen_carried : Fld.syn_recv_listen_carried.holds deviceMtu lwB lwE l nm row inc
  syn_unacked_no_text : Fld.syn_unacked_no_text.holds deviceMtu lwB lwE l nm row inc
  early_fin_below_edge : Fld.early_fin_below_edge.holds deviceMtu lwB lwE l nm row inc
  syn_unacked_fin_sent : Fld.syn_unacked_fin_sent.holds deviceMtu lwB lwE l nm row inc
  syn_ack_ts_stamps : Fld.syn_ack_ts_stamps.holds deviceMtu lwB lwE l nm row inc
  syn_sent_edge : Fld.syn_sent_edge.holds deviceMtu lwB lwE l nm row inc
  syn_ack_ts_offer : Fld.syn_ack_ts_offer.holds deviceMtu lwB lwE l nm row inc
  syn_ack_peer_sync : Fld.syn_ack_peer_sync.holds deviceMtu lwB lwE l nm row inc
  rx_urgent_sync : Fld.rx_urgent_sync.holds deviceMtu lwB lwE l nm row inc
  rx_urgent_floor : Fld.rx_urgent_floor.holds deviceMtu lwB lwE l nm row inc

end Log

section Recv

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)

/-- **The receive-side fields of the processed CLOSING or LAST-ACK row**: the
peer's FIN was taken, so the arrival leaves the log's receive state, octets
and urgent pointer as they were (RFC 9293 section 3.10.7.4, seventh check:
"Ignore the segment text"; `TcpLayerTopDataProcRfc.receive_snoc_process_after_fin`),
and the row keeps its receiving side. `hq`: the arrival retains the queue
the receive state holds (none, `TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone`). -/
theorem close_go_recv_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hle : c.recv.next.val ≤ c.recv.edge.val) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rcv_sync.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.early_above_next.holds deviceMtu lwB lwE l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds deviceMtu lwB lwE l' nm' c' inc' := by
  intro inc'
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs0, hrs0, hrn, hrfd, -, hpf, -, hsa2, hqu⟩ := hm.rcv_sync hft hnss
  rw [env.rcv] at hrs0
  have hrseq := Option.some.inj hrs0
  subst hrseq
  have hfd : rs.finDone = true := hrfd.trans hrfin
  have hpfs : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  obtain ⟨-, hrs', hpf', hrcvd', hro', hab', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs env.rcv hfd
      hpfs hq
  have hsa' := TcpLayerTopDataGeneralGoTextSpec.sentAcks_advance inc.agreed inc.proto x
    c.recv.next.val c.recv.next.val c.recv.edge.val env.peer_syn hnxt (Nat.le_refl _) hle
    env.wnd_le hsa2
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => burstEntry_of_react (hes e he))
  have hpo' : peerOctets inc.agreed (inc.proto ++ [.received x]) = peerOctets inc.agreed inc.proto := by
    unfold peerOctets; rw [hro']
  have hrfin' : c'.recv.fin = true := by rw [k.recv]; exact hrfin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → RcvSyncAt lwE c' inc'.agreed inc'.proto
    intro _ _
    unfold RcvSyncAt
    rw [k.recv, k.early, hproto, hagreed, o_rs, o_pfin, o_sa, hrs', hpf']
    exact ⟨rs, rfl, hrn, hrfd, fun h => (by rw [hrfin] at h; cases h), hpf, hsa'.1, hsa'.2,
      fun y hy => hqu y hy⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvBufAt lwB c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length
    intro _ _
    obtain ⟨hb1, hb2, -, hb4⟩ := hm.recv_buf_bytes hft hnss
    unfold RecvBufAt
    rw [k.recv, k.recv_buffer, hproto, hagreed, hdelivered, o_rd, o_po, o_ab, hrcvd', hpo', hab']
    exact ⟨hb1, hb2, fun _ h => (by rw [hrfin] at h; cases h), hb4⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → RecvEarlyAt lwB lwE c' inc'.agreed inc'.proto
    intro _ _
    have h := hm.recv_early_bytes hft hnss
    unfold RecvEarlyAt at h ⊢
    rw [k.recv, k.recv_buffer, k.early, hproto, hagreed, o_ro, o_ab, hro', hab']
    exact h
  · intro _
    rw [k.recv, k.early]
    exact hm.early_above_next hft
  · intro _ h
    unfold keptPeerFin at h
    rw [hrfin'] at h
    simp at h

#print axioms close_go_recv_fields

end Recv

section State

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Serial order of two lifted sequence numbers less than 2^31 apart is their order. -/
theorem lt32_ofNat_iff {u v : Nat} (h : u ≤ v + 2147483647) (h' : v ≤ u + 2147483647) :
    lt32 (UInt32.ofNat u) (UInt32.ofNat v) = decide (u < v) := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat']
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  apply decide_eq_decide.mpr
  constructor <;> intro <;> omega

end State

section SynAck

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- The log's reading of the peer's window is the native one: the window of a segment with SYN is
not scaled (RFC 7323 section 2.2). -/
theorem peerWindow_offered {sg : arrive.Seg} {s : Segment} (rel : SegRel sg s) (shift : U8) :
    peerWindow s shift.val = TcpEffect.offeredWindow shift sg := by
  have field : s.header.window.toNat = sg.window.val := by
    have small : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
    rw [rel.window, UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt small
  rw [TcpLayerTopCloseArriveAckOfSynSpec.offeredWindow_flags, ← rel.flags, ← field]
  rfl

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` after the ACK that acknowledges our SYN** (SND.UNA = ISS <
SEG.ACK =< SND.NXT; RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE: "If SND.UNA
< SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing
with the variables below set to: SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ,
SND.WL2 <- SEG.ACK"). The sibling of
`TcpLayerTopDataGeneralGoAckSnd.snd_sync_go` for a row whose SYN is not yet
acknowledged: the log's send state sets the acknowledged-SYN latch and takes
the window from the segment, as the row does (`hwnd'`). -/
theorem snd_sync_syn_acked {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {aw window : Nat}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsyn : c.send.iss.val < c.send.max.val) (hui : c.send.una = c.send.iss)
    (hcyc : 4294967296 ≤ c.send.una.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hmw : c.send.max_window.val ≤ 1073725440)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat aw) (haw : aw < 4294967296)
    (hpw : peerWindow x.seg (sndShiftNow inc.agreed inc.proto) = window)
    (hlo : c.send.una.val - c.send.max_window.val ≤ lifted c.send.una.val aw)
    (hhi : lifted c.send.una.val aw ≤ c.send.max.val)
    (hadv : c.send.una.val < lifted c.send.una.val aw)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna' : c'.send.una.val = lifted c.send.una.val aw)
    (hmw' : c'.send.max_window.val = max c.send.max_window.val window)
    (hwnd' : c'.send.window.val = window ∧
      UInt32.ofNat c'.send.wl1.val = x.seg.header.seq ∧
      c'.send.wl2.val = lifted c.send.una.val aw) :
    Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)) := by
  intro _ _
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_sa, hs_mw, -⟩ := hm.snd_sync hft hsyn
  have huv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  obtain ⟨hofA, hlt, hle32, hnxt32, -⟩ :=
    TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp c.send.una.val c.send.max.val
      c.send.max_window.val aw hcyc hle (by omega) hmw haw hlo hhi
  have hst' : sndState (procInc inc (.received x m :: es)).agreed
      (procInc inc (.received x m :: es)).proto =
      sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .received x) := by
    rw [proto_procInc]
    exact (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x _
      (cwndOnly_proj hes)).1
  rw [hst']
  have hsa_false : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hs_sa, huv]; exact decide_eq_false (Nat.lt_irrefl _)
  have hisSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hs_iss]; rfl
  have hissEq : ((sndState inc.agreed inc.proto).iss == some (sndState inc.agreed inc.proto).una) =
      true := by
    rw [hs_iss, hs_una, huv]; simp
  unfold sndStep
  simp only [hact, hackf, hisSome, beq_self_eq_true, Bool.and_self, ↓reduceIte, hpw, hissEq]
  rw [hs_una, hs_nxt, hackw, hlt, hle32, hnxt32, hsa_false, decide_eq_true hadv,
    decide_eq_true (Nat.le_of_lt hadv)]
  simp only [Bool.and_true, Bool.not_false, Bool.true_or, Bool.or_true, ↓reduceIte]
  refine ⟨by rw [hs_iss, hiss'], ?_, by rw [hmax'], ?_, ?_, ?_, fun _ _ _ hw => absurd hw (by simp)⟩
  · rw [huna']; exact hofA.symm
  · rw [huna', hiss']
    have : c.send.iss.val < lifted c.send.una.val aw := by omega
    simp only [this, decide_true]
  · show max (sndState inc.agreed inc.proto).maxWnd (window) =
      c'.send.max_window.val
    rw [hs_mw, hmw']
  · intro _ wl1 wl2 wnd hwnd
    simp only [Option.some.injEq, Prod.mk.injEq] at hwnd
    obtain ⟨rfl, rfl, rfl⟩ := hwnd
    refine ⟨hwnd'.2.1.symm, ?_, hwnd'.1.symm⟩
    rw [hwnd'.2.2, hofA]

#print axioms snd_sync_syn_acked

end SynAck

section ClosingSyn

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` of the processed row whose ACK acknowledges our SYN** (SND.UNA =
ISS < SEG.ACK), for any row with a four-tuple whose receive keeps the ACK
check's send state (`hsend`): CLOSING and LAST-ACK (`close_go_snd_sync_syn`),
and the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left. The ACK stage takes the
window from the segment (`arrive_ack_with_sync_total_detail_spec`, the
SYN-acknowledging branch of `take_window`), and the log's send state does too
(`snd_sync_syn_acked`). -/
theorem go_snd_sync_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hui : c.send.una = c.send.iss) (hiss_max : c.send.iss.val < c.send.max.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hadv : c.send.una.val < c'.send.una.val) :
    Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [hlim] at this; omega
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have h2iss := inRangeFacts.iss_kept
  have h2una := inRangeFacts.una_after
  have h2max := inRangeFacts.max_kept
  have h2mw := inRangeFacts.max_window_after
  have offered : TcpEffect.offeredWindow c.agreed.send_shift sg =
      sg.window.val * 2 ^ c.agreed.send_shift.val := by
    rw [TcpLayerTopCloseArriveAckOfSynSpec.offeredWindow_flags, ← hseg.flags, hsyn]
    simp only [Bool.false_eq_true, ↓reduceIte]
  rw [offered] at h2mw
  have hadv' : c.send.una.val < ack.val := by
    have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack else c.send.una).val := by
      rw [hsend, h2una]
    by_contra hn
    rw [hu] at hadv
    simp only [hn, ↓reduceIte] at hadv
    exact Nat.lt_irrefl _ hadv
  obtain ⟨hupd0, -, -, -⟩ := hwinp hrangeInside
  have hR2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [hlim] at this; exact this
  obtain ⟨pos, hposr, hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hR2)
  have hseq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  obtain ⟨pos', hpos', hT, -⟩ := hupd0 (Nat.le_of_lt hadv')
  rw [hposr] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  obtain ⟨hw, hwl1, hwl2⟩ := hT (Or.inl ⟨hui, hadv'⟩)
  rw [offered] at hw
  have hpos32 : UInt32.ofNat pos.val = x.seg.header.seq := by
    rw [hxseg, hseg.seq, hposv]
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq _ _ env.next_lo hseq, Nat.mod_eq_of_lt hseq]
  rw [hackv] at hrange hadv'
  exact snd_sync_syn_acked (aw := sg.ack.val)
    (window := sg.window.val * 2 ^ c.agreed.send_shift.val) hm.butKarn hft hes hiss_max hui hU
    env.una_le_max env.flight_le env.max_window_le hact (by rw [hxseg]; exact hack)
    (by rw [hxseg]; exact hseg.ack) haw
    (by rw [hxseg, hshift, peerWindow_offered hseg, offered]) hrange.1 hrange.2 hadv'
    (by rw [hsend]; exact h2iss) (by rw [hsend]; exact h2max)
    (by rw [hsend, h2una]; simp only [Nat.lt_of_lt_of_eq hadv' hackv.symm, ↓reduceIte]; exact hackv)
    (by rw [hsend]; exact h2mw)
    ⟨by rw [hsend]; exact hw, by rw [hsend, hwl1]; exact hpos32, by rw [hsend, hwl2, hackv]⟩

#print axioms go_snd_sync_syn

end ClosingSyn

section Allowance

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ack_allowance_sync` of the processed CLOSING or LAST-ACK row**: the row
keeps its receiving side, so the octets not yet acknowledged stay as they
were (`TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react`). -/
theorem close_go_ack_allowance (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hxp : x.d.throttled = rxReplyPaced c x.seg .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  refine TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hm.butKarn hft hnss (cwndOnly_proj hes)
    (proto_procInc inc x m es) rfl hact (by rw [k.recv]; omega) (fun held => ?_)
  have seg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have passed : AcceptOrZeroWindow c x.seg false := by
    rw [seg]; exact hverd.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3⟩
  have paced := TcpLayerOwedReplies.replyWithheld_eq hact (by rw [seg]; exact hacc) hxp passed
  rw [held, seg] at paced
  have synced : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rcases hst with h | h | h <;> rw [h]
  refine ⟨k.withheld paced.symm, fun owed => ?_⟩
  rw [TcpLayerTopDataGeneralGoAdvRow.owedReplies_withheld (cwndOnly_proj hes) synced hm.not_ended
    held]
  exact owed

#print axioms close_go_ack_allowance

end Allowance

section AckDeadline

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `ProcRowOk.ack_deadline_armed`'s body for row `row`, log `p`, call log `l`,
record `nm` and host clock `clock`. -/
def AckArmed (row : conn.Conn B E) (a : Agreed) (p : List Event) (l : List (CallsEv Msg))
    (nm clock : Nat) : Prop :=
  ∀ idx rx, p[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck a (p.take idx) rx = true →
    (∀ k tx, idx < k → p[k]? = some (.sent tx) → TcpProtoSpec.acksRx a (p.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l nm rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clock)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))

/-- A segment taken after the peer's FIN owes no acknowledgment: RCV.NXT
stays (RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"). -/
theorem needsAck_after_fin (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs) (hfd : rs.finDone = true) :
    TcpProtoSpec.needsAck a p x = false := by
  unfold TcpProtoSpec.needsAck
  cases ht : x.taken
  · rfl
  · have harr : receiveArrival a p (receiveState a p) x = some rs := by
      unfold receiveArrival; rw [hrs]; simp [ht, hfd]
    rw [harr, hrs]
    simp only [Option.map_some, Option.getD_some, Bool.true_and]
    rw [TcpLayerArrive.lt32_nat]
    simp

end AckDeadline
end TcpLayerTopCloseArriveClosingGoMatch
