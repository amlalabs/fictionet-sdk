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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Data.General.Go.Reply

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGo (tailEcn ecnB tailOwes IdleClauses IdleView heard_on_clauses aogw_go_tail_shape)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoTailAny

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- **The receive tail of a CLOSING or LAST-ACK arrival past the ACK check, any segment the
ACK check takes** (RFC 9293 section 3.10.7.4). `TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`
for an acceptable segment or one with the zero-window allowance (first check: "special
allowance should be made to accept valid ACKs"), with or without a FIN. The final row `c'`
keeps `c2`'s state, clock, RTT estimator, retransmission state, outstanding time, reopen state,
send side, agreed options and idle settings, and `heard`'s keep-alive bookkeeping. Its timers
are `c2`'s (but for the delayed-ACK and idle timers and the wake time, which is exact or the
timers as they were), or, for a FIN on a row in TIME-WAIT (eighth check: "Restart the 2 MSL
time-wait timeout"), TIME-WAIT re-entered at the row's clock: every timer off but the 2 MSL
timer, at `min (now + 2 MSL) FAR`. Off that re-entry the delayed-ACK timer is `c2`'s. The cold
mask stays sound with `c2`'s deferred bit, an ACK owed stays owed, our FIN queued or sent
raises `owes`, and a segment outside the window leaves an ACK owed and raises `owes` unless the
pacing withholds its reply (`goReplyPaced`); the time of the last paced reply is `goReplyStamp`. -/
theorem close_tail_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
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
    reply = .None ∧
    (c2.state = .CloseWait ∨ c2.state = .Closing ∨ c2.state = .LastAck ∨ c2.state = .TimeWait) ∧
    c'.state = c2.state ∧ c'.now = c2.now ∧ c'.rtt = c2.rtt ∧ c'.retrans = c2.retrans ∧
    c'.retrans.retry_since = c2.retrans.retry_since ∧ c'.reopen = c2.reopen ∧ c'.send = c2.send ∧
    c'.agreed = c2.agreed ∧ c'.idle = c2.idle ∧ c'.keep_alive_ms = c2.keep_alive_ms ∧
    c'.user_timeout_ms = c2.user_timeout_ms ∧
    (c2.idle = .Off → c'.keep_alive_owed = c2.keep_alive_owed ∧
      c'.keep_alive_from = c2.keep_alive_from ∧ c'.last_heard = c2.last_heard) ∧
    (c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.retrans.retry_since.val ≤ c2.now.val →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c2.now ∧ c'.last_heard = c2.now) ∧
    ((c'.timers.retransmit = c2.timers.retransmit ∧ c'.timers.ack = c2.timers.ack ∧
      c'.timers.time_wait = c2.timers.time_wait ∧ c'.timers.persist = c2.timers.persist ∧
      (c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c2.timers) ∧
      c'.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧
      (c2.idle = .Off → c'.timers = c2.timers ∧ c'.keep_alive_at = c2.keep_alive_at ∧
        c'.user_timeout_at = c2.user_timeout_at) ∧
      (c2.idle = .On →
        (c2.keep_alive_ms = seq.FAR ∨
          (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
        (c2.user_timeout_ms = seq.FAR ∨
          (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
        ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
        c2.send.iss.val ≤ c2.send.una.val → c2.retrans.retry_since.val ≤ c2.now.val →
        IdleClauses c')) ∨
     (c2.state = .TimeWait ∧
      c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧ c'.timers.persist = seq.FAR ∧
      c'.timers.idle = seq.FAR ∧
      c'.timers.time_wait.val = min (c2.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.timers.wake = c'.timers.time_wait ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.incarnation.tw_at_far = decide (c2.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))) ∧
    (c2.recv = c.recv ∧
     c' = { c2 with
      incarnation := { c2.incarnation with
        keep_alive_owed := c'.incarnation.keep_alive_owed
        probes_unanswered := c'.incarnation.probes_unanswered
        last_heard := c'.incarnation.last_heard
        idle_timeout_from := c'.incarnation.idle_timeout_from
        keep_alive_from := c'.incarnation.keep_alive_from
        last_keep_alive := c'.incarnation.last_keep_alive
        timers := c'.incarnation.timers
        keep_alive_at := c'.incarnation.keep_alive_at
        user_timeout_at := c'.incarnation.user_timeout_at
        ts_recent := c'.incarnation.ts_recent
        recv_cold := c'.incarnation.recv_cold
        ecn := c'.incarnation.ecn
        cold_mask := c'.incarnation.cold_mask
        ack_owed := c'.incarnation.ack_owed
        state := c'.incarnation.state
        tw_at_far := c'.incarnation.tw_at_far }
      owes := c'.owes
      changed := c'.changed } ∧
     c'.recv_cold = { c2.recv_cold with
       ts_recent_at := c'.recv_cold.ts_recent_at
       invalid_ack_at := TcpLayerGoReply.goReplyStamp c s } ∧
     c'.ecn = { c2.ecn with ece_owed := c'.ecn.ece_owed } ∧
     c'.ecn.ece_owed =
      (if (rxInWin c s && ce && ecnB c2.agreed.ecn) = true then true
       else (tailEcn c2 sg).ece_owed) ∧
     ColdMaskSound c' ∧
     (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
     (c2.ack_owed = true → c'.ack_owed = true) ∧
     (c2.send.fin ≠ .None → c'.owes = true) ∧
     (rxInWin c s = false → TcpLayerGoReply.goReplyPaced c s = false → c'.ack_owed = true) ∧
     (c2.ack_owed = true → c'.owes = true) ∧ (c2.owes = true → c'.owes = true) ∧
     (c2.send.next.val - c2.send.una.val < c2.send_buffer.len.val → c'.owes = true) ∧
     (rxInWin c s = false → TcpLayerGoReply.goReplyPaced c s = false → c'.owes = true)) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨-, hpass⟩ := close_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  -- The ACK check: CLOSE-WAIT, CLOSING or LAST-ACK kept, or CLOSING to TIME-WAIT; the receive
  -- side kept.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len hstate6 env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have h2mask : ColdMaskSound c2 := (hin2 hrangeInside).cold_mask_sound
  have inRangeFacts := hin2 hrangeInside
  have hrecv2 := inRangeFacts.recv_kept
  have hfa := inRangeFacts.fin_transition
  have hst2 : c2.state = .CloseWait ∨ c2.state = .Closing ∨ c2.state = .LastAck ∨
      c2.state = .TimeWait := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -⟩ := hfa.1 h
      rw [hs]
      rcases hst with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases hst with h' | h' | h'
      · obtain ⟨-, hs, -⟩ := (hfa.2 h).2.2.2 (by rw [h']; intro h0; cases h0)
          (by rw [h']; intro h0; cases h0) (by rw [h']; intro h0; cases h0)
        exact Or.inl (hs.trans h')
      · obtain ⟨-, hs, -⟩ := (hfa.2 h).2.1 h'
        exact Or.inr (Or.inr (Or.inr hs))
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  -- `heard`, the Timestamps step and the ECN steps.
  obtain ⟨hc5s, hcold5, hecn5, h5rt, h5ack, h5tw, h5per, h5wake, h5sound, h5def, h5off, h5on,
    h5ece⟩ :=
    pre_text_shape_any (iR := iR) (iM := iM) (eR := eR) (eM := eM) (c2 := c2)
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have heardKept : ClosingReceiveFields c2 c5 ∧
      c5.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧
      c5.recv = c2.recv := by
    rw [hc5s]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨k52, keep52TwAtFar, keep52Recv⟩ := heardKept
  -- The text stage takes no text.
  obtain ⟨final, hrun6, h6⟩ := arrive_text_closing_any (iR := iR) (iM := iM) (eR := eR) (eM := eM)
    c5 sg bytes (by rw [k52.state]; exact hst2) (by rw [keep52Recv, hrecv2]; exact hrfin)
    (by rw [keep52Recv, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have textKept : ClosingReceiveFields c5 c6 ∧
      c6.keep_alive_owed = c5.keep_alive_owed ∧
      c6.keep_alive_from = c5.keep_alive_from ∧
      c6.last_heard = c5.last_heard ∧
      c6.probes_unanswered = c5.probes_unanswered := by
    rcases h6 with h | h | ⟨htw, tm, h, -⟩ <;> rw [h]
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨htw.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k65, keep65AliveOwed, keep65AliveFrom, keep65LastHeard, _⟩ := textKept
  have hnc6 : c6.state ≠ .Closed := by
    rw [k65.state, k52.state]; rcases hst2 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hreply, hc', hao6, hfin6, hout6, howes6⟩ := htail hnc6
  have tailKept : ClosingReceiveFields c6 c' ∧
      c'.keep_alive_owed = c6.keep_alive_owed ∧
      c'.keep_alive_from = c6.keep_alive_from ∧
      c'.last_heard = c6.last_heard ∧
      c'.timers = c6.timers ∧
      c'.keep_alive_at = c6.keep_alive_at ∧
      c'.user_timeout_at = c6.user_timeout_at ∧
      c'.incarnation.tw_at_far = c6.incarnation.tw_at_far := by
    rw [hc']
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hopen' : c'.state ≠ .Closed ∧ c'.state ≠ .Listen := by
    rw [show c'.state = c2.state by rw [hc']; exact k65.state.trans k52.state]
    rcases hst2 with h | h | h | h <;> rw [h] <;>
      exact ⟨nofun, nofun⟩
  obtain ⟨hstamp, hraised, -⟩ := TcpLayerGoReplyOpen.go_reply_open lwB lwE env (ce' := false) hseg
    (hverd.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3⟩) hrst hsyn hack hgo hrun
    hopen'.1 hopen'.2
  obtain ⟨kc, keepTailAliveOwed, keepTailAliveFrom, keepTailLastHeard, keepTailTimers,
    keepTailAliveAt, keepTailTimeoutAt, keepTailTwAtFar⟩ := tailKept
  have kept := kc.trans (k65.trans k52)
  refine ⟨hreply, hst2, kept.state, kept.now, kept.rtt, kept.retrans, kept.retry_since,
    kept.reopen, kept.send, kept.agreed, kept.idle, kept.keep_alive_ms, kept.user_timeout_ms,
    fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_, ?_, hrecv2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, t4, t5, t6, -⟩ := h5off hoff
    exact ⟨keepTailAliveOwed.trans (keep65AliveOwed.trans t4),
      keepTailAliveFrom.trans (keep65AliveFrom.trans t5),
      keepTailLastHeard.trans (keep65LastHeard.trans t6)⟩
  · obtain ⟨k1, k2, k3, -⟩ := h5on hon hka hut hnb hiss hos
    exact ⟨keepTailAliveOwed.trans (keep65AliveOwed.trans k1),
      keepTailAliveFrom.trans (keep65AliveFrom.trans k2),
      keepTailLastHeard.trans (keep65LastHeard.trans k3)⟩
  · have ktm := keepTailTimers
    have kka := keepTailAliveAt
    have kut := keepTailTimeoutAt
    have ktwf := keepTailTwAtFar
    rcases h6 with h | h | ⟨htw, tm, h, hrtF, hackF, hpF, hiF, htwv, hwk⟩
    · have e : c'.timers = c5.timers := ktm.trans (by rw [h])
      have v : IdleView c5 c' := by
        rw [hc', h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩
      refine Or.inl ⟨by rw [e]; exact h5rt, by rw [e]; exact h5ack, by rw [e]; exact h5tw,
        by rw [e]; exact h5per,
        by rw [e]; exact h5wake, by rw [ktwf, h]; exact keep52TwAtFar,
        fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_⟩
      · obtain ⟨t1, t2, t3, -⟩ := h5off hoff
        exact ⟨e.trans t1, v.keep_alive_at.trans t2, v.user_timeout_at.trans t3⟩
      · exact (h5on hon hka hut hnb hiss hos).2.2.2.congr v (by rw [hc', h]) (Or.inr (by rw [hc', h]; exact ⟨rfl, rfl⟩))
          (by rw [hc', h])
    · have e : c'.timers = c5.timers := ktm.trans (by rw [h])
      have v : IdleView c5 c' := by
        rw [hc', h]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩
      refine Or.inl ⟨by rw [e]; exact h5rt, by rw [e]; exact h5ack, by rw [e]; exact h5tw,
        by rw [e]; exact h5per,
        by rw [e]; exact h5wake, by rw [ktwf, h]; exact keep52TwAtFar,
        fun hoff => ?_, fun hon hka hut hnb hiss hos => ?_⟩
      · obtain ⟨t1, t2, t3, -⟩ := h5off hoff
        exact ⟨e.trans t1, v.keep_alive_at.trans t2, v.user_timeout_at.trans t3⟩
      · exact (h5on hon hka hut hnb hiss hos).2.2.2.congr v (by rw [hc', h]) (Or.inr (by rw [hc', h]; exact ⟨rfl, rfl⟩))
          (by rw [hc', h])
    · have e : c'.timers = tm := ktm.trans (by rw [h])
      have n5 : c5.now = c2.now := k52.now
      refine Or.inr ⟨k52.state.symm.trans htw, by rw [e]; exact hrtF, by rw [e]; exact hackF,
        by rw [e]; exact hpF, by rw [e]; exact hiF, by rw [e, ← n5]; exact htwv, by rw [e]; exact hwk,
        by rw [kka, h], by rw [kut, h], by rw [ktwf, h, n5]⟩
  · rw [hc']
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
  · have e : c'.recv_cold = { c5.recv_cold with
        invalid_ack_at := c'.recv_cold.invalid_ack_at } := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e, show c'.recv_cold.invalid_ack_at = _ from hstamp, hcold5]
  · have e : c'.ecn = c5.ecn := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e]
    exact hecn5
  · -- the ECN-Echo debt: an IP CE mark counts only on a segment the receive test accepts
    have hAcc : isAcc = rxInWin c s := by
      obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW] at hW'
      obtain rfl := TcpLayerArrive.ok_inj hW'
      exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
    have e : c'.ecn = c5.ecn := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e, h5ece, hAcc]
  · -- the cold mask: sound, with `c2`'s deferred bit (the TIME-WAIT re-entry keeps the state)
    have hsound5 := h5sound h2mask
    have hsound6 : ColdMaskSound c6 := by
      rcases h6 with h | h | ⟨htw, tm, h, -⟩
      · rw [h]; exact hsound5
      · rw [h]; exact ⟨fun hc => hsound5.1 hc, hsound5.2⟩
      · rw [h, show (conn.State.TimeWait) = c5.incarnation.state from htw.symm]
        exact ⟨fun hc => hsound5.1 hc, hsound5.2⟩
    rw [hc']
    exact ⟨fun hc => hsound6.1 hc, hsound6.2⟩
  · have e : c'.cold_mask = c5.cold_mask := by
      rw [hc']
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [e]
    exact h5def
  · -- an ACK owed stays owed
    intro hak
    refine (hao6 ?_).1
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [hc5s]
    exact hak
  · -- our FIN queued or sent raises `owes`
    intro hf
    refine hfin6 ?_
    have e : c6.send = c2.send := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    rw [e]
    exact hf
  · -- a segment outside the window owes an ACK (RFC 9293 section 3.10.7.4, first check:
    -- "send an acknowledgment in reply")
    exact fun hout unpaced => (hraised hout unpaced).1
  · -- an ACK owed raises `owes`
    intro hak
    refine (hao6 ?_).2
    rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h]
    rw [hc5s]
    exact hak
  · -- `owes` raised stays raised
    intro ho
    refine howes6 (Or.inl ?_)
    have e : c6.owes = c2.owes := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    rw [e]
    exact ho
  · -- text not yet sent raises `owes`
    intro hu
    refine howes6 (Or.inr ?_)
    have e1 : c6.send = c2.send := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    have e2 : c6.send_buffer = c2.send_buffer := by
      rcases h6 with h | h | ⟨-, tm, h, -⟩ <;> rw [h] <;> rw [hc5s]
    rw [e1, e2]
    exact hu
  · -- a segment outside the window raises `owes` with its ACK
    exact fun hout unpaced => (hraised hout unpaced).2

#print axioms close_tail_any

end Tail
end TcpLayerTopCloseArriveClosingGoTailAny
