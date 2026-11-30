import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopHandshakeSynRecvGoRtt
import TcpLayerTopDataArriveQuietResidual

/-! # The RTT and retransmission fields of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoTiming`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." RFC 6298 sections 2, 3 and 5: the RTT sample of an ACK of new data,
Karn's rule, and the restart of the retransmission timer.

On a CLOSING or LAST-ACK row whose ACK check answered `Go` with the row `c2`,
the processed row `c'` keeps the RTT estimator, the retransmission state, the
Karn marker and the send side of the ACK stage's row `r`
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec`), and
its retransmission timer is `r`'s or, on entering TIME-WAIT, off
(`close_go_stage`). The record's new last log is
`procInc inc (.received x m :: (optEntry optRtt (.rtt t) ++ es2))`: the
arrival, the run's own RTT sample (`optRtt`, none when the run takes none),
then reaction entries without a sample.

The fields of `RowMatchesInc` for `c'` once our SYN is acknowledged (ISS <
SND.UNA, so the old log is established):

* `close_go_rto_sync`: `rto_sync` and the estimator containment
  (`RowRecovery.rto_est_sync` of the new row) from the old row's containment.
* `close_go_last_send_rto`: `last_send_rto`; positions outstanding after the
  ACK were outstanding before.
* `close_go_retrans_timer`: `retrans_timer_ge_lastSend`; the timer is off,
  kept, or restarted at now plus the RTO (RFC 6298 section 5.3).
* `close_go_retrans_sync_adv`: `retrans_sync` after an ACK of new data.
* `close_go_retrans_sync_stay`: `retrans_sync` after an ACK of nothing new, our SYN
  acknowledged, over the shared same-ACK walk.
* `close_go_karn_sync_adv`: `karn_sync` after an ACK of new data.
* `close_go_karn_sync_stay`: `karn_sync` after an ACK of nothing new that starts no fast
  retransmit.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoTiming

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

section Stage

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The ACK stage's row behind the processed CLOSING or LAST-ACK row.** The
ACK `ack` the ACK check lifts is in range; `c'` has the RTT estimator, the
retransmission state, the outstanding time, the Karn marker and the send side
of the ACK stage's row `r`, the old row's Agreed, clock and idle state, and
`r`'s retransmission timer or, entering TIME-WAIT, none. On an ACK of nothing
new `r` keeps the estimator and keeps or arms the timer at now plus the RTO;
on an ACK of new data `r` is `AckAdvancingTimers`, and once our SYN is
acknowledged `AckAdvancingKarn` and the run's `AckRttObservation`; on an ACK
of nothing new `r` is the duplicate outcome (`AckDuplicateOutcome`) of the
row `before` the SACK and ECE steps leave, which passes `DuplicateFirstGuard`
exactly when the old row does, keeps the algorithm and the cold send state but
the episode's send count, and only lowers the congestion state (`EceAckFrame`). -/
theorem close_go_stage (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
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
    ∃ (ack : U64) (r : conn.Conn B E),
      seq.lift_seq c.send.una sg.ack = ok ack ∧
      ack.val ≤ c.send.max.val ∧
      c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c'.rtt = r.rtt ∧ c'.retrans = r.retrans ∧ c'.outstanding_since = r.outstanding_since ∧
      c'.karn = r.karn ∧ c'.send = r.send ∧ c'.agreed = c.agreed ∧ c'.now = c.now ∧
      c'.idle = c.idle ∧
      (c'.timers.retransmit = r.timers.retransmit ∨
        (c2.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR)) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit =
             core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c r ack ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM c sg.stamps ack r.rtt
          env.rtt_valid) ∧
      (c.send.una.val < ack.val →
        TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingTimers c r ack
          ((match c.agreed.ecn with | .Off => false | .On => true) &&
            ((sg.flags &&& arrive.ECE) != 0#u8))) ∧
      (¬ c.send.una.val < ack.val →
        ∃ before : conn.Conn B E,
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧ before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧
          (TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard before sg.window ↔
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∧
          TcpLayerTopCloseArriveAckSyncSpec.AckDuplicateOutcome before r sg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((sg.flags &&& arrive.ECE) != 0#u8)) ∧
          c2.congestion = r.congestion ∧ c2.send_cold = r.send_cold ∧
          before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion before.congestion) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, -, -, -, -, a_now, -, a_agreed, -, -, -,
    a_idle, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_fa⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, r_dup, r_obs, -, r_adv,
      r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  -- `c2` is `r`, or `r` moved to TIME-WAIT (CLOSING, our FIN acknowledged).
  have hcase : c2 = r ∨
      (∃ tm : conn.Timers,
        c2 = { r with
          incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases hst with h' | h' | h'
    · exfalso
      revert h
      cases hf : c.send.fin with
      | None => intro h; simp at h
      | Queued => intro h; simp at h
      | Sent at' => exact absurd hf (hcwfin h' at')
    · obtain ⟨-, tm, htm, hrtF, -⟩ := r_after.2.2 h h'
      exact Or.inr ⟨tm, htm, hrtF⟩
    · obtain ⟨-, hT⟩ := a_fa
      obtain ⟨hdrop, -⟩ := (hT h).2.2.1 h'
      cases hdrop
  have hc2 : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
      c2.karn = r.karn ∧ c2.send = r.send ∧
      (c2.timers.retransmit = r.timers.retransmit ∨
        (c2.state = .TimeWait ∧ c2.timers.retransmit = seq.FAR)) ∧
      c2.congestion = r.congestion ∧ c2.send_cold = r.send_cold := by
    rcases hcase with h | ⟨tm, h, hrtF⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hrtF⟩, rfl, rfl⟩
  have e_rtt : c'.rtt = c2.rtt := by rw [hshape]
  have e_retrans : c'.retrans = c2.retrans := by rw [hshape]
  have e_os : c'.outstanding_since = c2.outstanding_since := by rw [hshape]
  have e_karn : c'.karn = c2.karn := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  have e_agreed : c'.agreed = c2.agreed := by rw [hshape]
  have e_now : c'.now = c2.now := by rw [hshape]
  have e_idle : c'.idle = c2.idle := by rw [hshape]
  refine ⟨ack, r, hlift, hrange.2, by rw [e_send]; exact a_una, e_rtt.trans hc2.1,
    e_retrans.trans hc2.2.1, e_os.trans hc2.2.2.1, e_karn.trans hc2.2.2.2.1,
    e_send.trans hc2.2.2.2.2.1, e_agreed.trans a_agreed, e_now.trans a_now,
    e_idle.trans a_idle, ?_, fun hadv => ?_, fun hsa hadv => r_obs hsa hadv,
    fun hadv => r_adv hadv, fun hadv => ?_⟩
  · rcases htm with ⟨hrt', -⟩ | ⟨htw, hrtF, -⟩
    · rw [hrt']; exact hc2.2.2.2.2.2.1
    · exact Or.inr ⟨htw, hrtF⟩
  · obtain ⟨hrtt, -, -, hrt, -⟩ := r_same hadv
    exact ⟨hrtt, hrt⟩
  · obtain ⟨mw, before, -, hprep, hbu, hbm, hbi, hbk, hba, hbs, hframe, hout⟩ := r_dup hadv
    exact ⟨before, hbu, hbm, hbi, hbk,
      TcpLayerTopDataGeneralGoReact.dupGuard_prepared_iff lwE env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong.1 hprep hbu hframe, hout,
      hc2.2.2.2.2.2.2.1, hc2.2.2.2.2.2.2.2, hba, hbs, hframe⟩

#print axioms close_go_stage

/-- **The ECN state and retransmission timer of the processed CLOSING or
LAST-ACK row after an ACK of nothing new** (`ack`, SEG.ACK ≤ SND.UNA), for an
acceptable segment or one with the zero-window allowance, with or without a
FIN. The row keeps its state, SND.UNA, SND.MAX and the agreement; the
ECN-Echo debt takes the tail's CE step (a segment in the window only) and
`<CWR>`'s step (RFC 3168 section 6.1.3); `cwr_owed` and `reduced_until =
SND.MAX` are set by a `handle_ece` cut (section 6.1.2) or by the fast
retransmit `duplicate` starts with ECN on (at SEG.ACK = SND.UNA, no text, no
FIN), and kept otherwise; the timer hold is never cleared and is set only by
a cut at one segment, which also arms the retransmission timer at now + RTO
unless it runs later. The ACK check is the shared same-ACK walk
(`same_ack_ecn_walk`, `same_ack_handle_ece`, `duplicate_ecn`), the timer the
ACK stage's (`close_go_stage`), the tail `close_tail_any`; SND.UNA stays below
our FIN (`hfin_flight`), so the row does not enter TIME-WAIT. -/
theorem close_go_same_ack_ecn_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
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
      ok (reply, c'))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val) :
    c'.state = c.state ∧ c'.agreed = c.agreed ∧ c'.send.una = c.send.una ∧
    c'.send.max = c.send.max ∧
    c'.ecn.ece_owed =
      (if (rxInWin c s && ce && TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn) = true then true
       else if (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn &&
           (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c'.ecn.cwr_owed = true ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val ∧
      c'.ecn.reduced_until.val ≤ c.send.max.val) ∧
    (¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) →
      c2.congestion.recovery = c.congestion.recovery →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .On →
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
    ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg ∧
        c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val ≤
        c'.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c))) ∧
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
    (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c'.timers.retransmit = c.timers.retransmit) ∧
    (c2.congestion.recovery ≠ c.congestion.recovery →
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) →
      (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      (c.agreed.ecn = .Off →
        c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  -- the receive tail
  obtain ⟨-, -, k_st, -, -, -, -, -, k_send, k_agr, -, -, -, -, -, htm, -, -, -, k_ecn, k_ece, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin hcwfin hseg
    hrst hsyn hack hverd hgo hrun
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, -, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, ece2, -, -, -⟩ := inside range
  have hu2 : c2.send.una = c.send.una := by
    rw [una2]
    split
    · rename_i h
      exact absurd (show c.send.una.val < ack.val from h) (Nat.not_lt.mpr hle)
    · rfl
  -- SND.UNA stays below our FIN: the row does not enter TIME-WAIT
  have hntw2 : c2.state ≠ .TimeWait := by
    intro htw2
    have htw' : c'.state = .TimeWait := k_st.trans htw2
    obtain ⟨at', hfs⟩ := k.tw_fin_sent htw'
    have h1 := (k.fin_acked at' hfs).mpr htw'
    have hu' : c'.send.una = c.send.una := by rw [k_send, hu2]
    have h2 := (hfin_flight at' hfs).1
    rw [hu'] at h1
    omega
  -- the walk
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, -,
      hecev, hcall, hskip, hframe, s2una, s2max, s2has, s2last, s2agr, hdup0, hnodup0, hk30,
      heldMono, hentryE⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE env.sacked hlim env.cong hopen hgo
      hlift hle
  have hk3 : TcpLayerTopDataGeneralGoSameAckFields.EcnKeep s3 c2 ∨
      TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 :=
    (hk30.imp_left (Or.imp_left And.left)).resolve_right fun hcl => hntw2 hcl.2
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe
  obtain ⟨c21, c22, -, c24, c25, c26⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (sg := sg) e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt hecev hcall hskip
  -- `duplicate` on `s2`
  have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
  have hguard2 : (s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una) ↔
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window := by
    unfold TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard
    rw [s2has, s2last, frecov, fdup, frec, s2una]
  have h3 : s3.timers.retransmit = s2.timers.retransmit ∧ s3.ecn.timer_hold = s2.ecn.timer_hold ∧
      (¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → s3.ecn = s2.ecn) ∧
      ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .On →
        s3.ecn.cwr_owed = true ∧ s3.ecn.reduced_until = c.send.max) ∧
      ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .Off →
        s3.ecn = s2.ecn) := by
    by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨d1, d2, -, -, -, d6, d7⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 (hdup0 hB.1 hB.2)
      refine ⟨d1, d2, fun hnf => d6 (fun hh hl hg => hnf ⟨hB.1, hB.2.2.1, hB.2.1, hB.2.2.2.1,
          hguard2.mp ⟨hh, hl, hg⟩, hB.2.2.2.2⟩), fun hf hon => ?_, fun hf hoff => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.2.1
        obtain ⟨d71, -⟩ := d7 g1 g2 g3
        rw [s2max] at d71
        exact d71 (by rw [s2agr]; exact hon)
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.2.1
        exact (d7 g1 g2 g3).2 (by rw [s2agr]; exact hoff)
    · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
      subst this
      refine ⟨rfl, rfl, fun _ => rfl, fun hf => absurd ⟨hf.1, hf.2.2.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2⟩ hB,
        fun hf => absurd ⟨hf.1, hf.2.2.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2⟩ hB⟩
  obtain ⟨d31, d32, d33, d34, d35⟩ := h3
  -- a SACK entry (RFC 6675 section 5) after the duplicate stage: not on the third
  -- duplicate ACK, whose row is already in fast recovery
  have hentry : TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 →
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) ∧
      s3.send.max = c.send.max ∧ s3.agreed.ecn = c.agreed.ecn ∧ s3.ecn = s2.ecn ∧
      s3.congestion.recovery = c.congestion.recovery := by
    intro ent
    by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · have run := hdup0 hB.1 hB.2
      obtain ⟨-, -, -, -, d5, d6, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 run
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · have fast := (TcpLayerTopDataGeneralGoSameAckCong.duplicate_first_cold hmss2 g.1 g.2.1 g.2.2
          run).2.2.2.2.2.1
        rw [ent.2.2.2.1] at fast
        cases fast
      · have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        have hframe3 : s3.congestion.recovery = s2.congestion.recovery ∧ s3.send = s2.send := by
          by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
          · obtain ⟨-, e, -, -, fr⟩ := rf.1 moved
            exact ⟨congrArg (·.recovery) e, fr.1⟩
          · have heard : s2.has_rx_ack_window = true := by
              cases hh : s2.has_rx_ack_window
              · exact absurd (Or.inl hh) moved
              · rfl
            have lastW : s2.last_rx_ack_window = sg.window := by
              by_contra hne
              exact moved (Or.inr hne)
            obtain ⟨dq, -, fr⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
            exact ⟨congrArg (·.recovery) dq.1, fr.1⟩
        exact ⟨fun hf => g (hguard2.mpr hf.2.2.2.2.1), (congrArg (·.max) hframe3.2).trans s2max,
          (congrArg (·.ecn) d5).trans s2agr, d6 (fun hh hl hg => g ⟨hh, hl, hg⟩),
          hframe3.1.trans frecov⟩
    · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
      subst this
      exact ⟨fun hf => hB ⟨hf.1, hf.2.2.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2⟩, s2max, s2agr, rfl,
        frecov⟩
  -- outside the third duplicate ACK the duplicate stage keeps the recovery state
  have hs3rec : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) →
      s3.congestion.recovery = c.congestion.recovery := by
    intro hnf
    by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · have run := hdup0 hB.1 hB.2
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · exact absurd ⟨hB.1, hB.2.2.1, hB.2.1, hB.2.2.2.1, hguard2.mp g, hB.2.2.2.2⟩ hnf
      · have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
        · obtain ⟨-, e, -, -, -⟩ := rf.1 moved
          exact (congrArg (·.recovery) e).trans frecov
        · have heard : s2.has_rx_ack_window = true := by
            cases hh : s2.has_rx_ack_window
            · exact absurd (Or.inl hh) moved
            · rfl
          have lastW : s2.last_rx_ack_window = sg.window := by
            by_contra hne
            exact moved (Or.inr hne)
          obtain ⟨dq, -, -⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
          exact (congrArg (·.recovery) dq.1).trans frecov
    · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
      subst this
      exact frecov
  have k32 : c2.timers.retransmit = s3.timers.retransmit := by
    rcases hk3 with k | k
    · exact k.2.1
    · exact k.2.1
  have khold : c2.ecn.timer_hold = s3.ecn.timer_hold := by
    rcases hk3 with k | k
    · rw [k.1]
    · rw [k.1]
      unfold TcpLayerArrive.sackEntryEcn
      split <;> rfl
  have hc2 : c2.ecn = s3.ecn ∨ (c2.congestion.recovery ≠ c.congestion.recovery ∧
      c.agreed.ecn = .On ∧
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) ∧
      c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max) := by
    rcases hk3 with k | k
    · exact Or.inl k.1
    · obtain ⟨nf, smax, sagr, -, srec⟩ := hentry k
      obtain ⟨ke, -, -, knone, kfast⟩ := k
      cases hon : c.agreed.ecn with
      | Off =>
        left
        rw [ke, sagr, hon]
        try rfl
      | On =>
        right
        refine ⟨?_, rfl, nf, ?_, ?_⟩
        · rw [kfast, ← srec, knone]
          intro h
          cases h
        · rw [ke, sagr, hon]
          try rfl
        · rw [ke, sagr, hon, smax]
          try rfl
  -- the processed row: the tail keeps the ACK stage's ECN state but the debt, and its timer
  have hret2 : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · exact absurd htw hntw2
  have hret : c'.timers.retransmit = s2.timers.retransmit := by rw [hret2, k32, d31]
  have hcw : c'.ecn.cwr_owed = c2.ecn.cwr_owed := by rw [k_ecn]
  have hru : c'.ecn.reduced_until = c2.ecn.reduced_until := by rw [k_ecn]
  have hhold : c'.ecn.timer_hold = s2.ecn.timer_hold := by
    have e : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
    rw [e, khold, d32]
  -- the ACK stage's timer: kept, or armed at now + RTO
  obtain ⟨ack2, r, hlift2, -, -, -, -, -, -, -, -, -, -, s_rt, s_same, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift2
  obtain rfl := TcpLayerArrive.ok_inj hlift2
  obtain ⟨-, rt1, rt2⟩ := s_same (Nat.not_lt.mpr hle)
  have hrr : c'.timers.retransmit = r.timers.retransmit := by
    rcases s_rt with h | ⟨htw, -⟩
    · exact h
    · exact absurd htw hntw2
  refine ⟨k.stays (by rw [k_st]; exact hntw2), k_agr.trans agr2, by rw [k_send, hu2],
    by rw [k_send, max2], ?_, fun hc => ?_, fun hnc hnf hrec => ?_, fun hf hon => ?_,
    fun hf hoff => ?_, fun h => ?_, fun h => ?_, fun hc hcw' => ?_, by rw [hrr]; exact rt1,
    by rw [hrr]; exact rt2, fun hh => by rw [hret]; exact heldMono hh,
    fun hnc => by rw [hret]; exact (c22 hnc).2, fun hrc hnf => ⟨fun hon => ?_, fun hoff => ?_⟩⟩
  · -- the ECN-Echo debt
    rw [k_ece]
    unfold TcpLayerTopDataGeneralGo.tailEcn
    rw [agr2]
    by_cases hA : (rxInWin c s && ce && TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn) = true <;>
      by_cases hB : (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn &&
        (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true <;>
      simp [hA, hB, ece2]
  · rcases hc2 with k31 | ⟨-, -, -, ho, hr⟩
    · by_cases hF : (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg)
      · by_cases hon : c.agreed.ecn = .On
        · obtain ⟨a1, a2⟩ := d34 hF hon
          rw [hcw, hru, k31, a2]
          exact ⟨a1, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
        · have hoff : c.agreed.ecn = .Off := by
            cases h : c.agreed.ecn with
            | On => exact absurd h hon
            | Off => rfl
          have := hc.1
          unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock
            TcpLayerTopDataGeneralGoTextRecv.ecnOn at this
          rw [hoff] at this; simp at this
      · obtain ⟨owed, marker⟩ := c21 hc
        rw [hcw, hru, k31, d33 hF, marker]
        exact ⟨owed, Nat.le_refl _, TcpLayerTier1.eceDataEnd_le_max c.send⟩
    · rw [hcw, hru, hr]
      exact ⟨ho, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
  · rcases hc2 with k31 | ⟨hrc, -⟩
    · rw [hcw, hru, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hrec hrc
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · obtain ⟨a1, a2⟩ := d34 hf hon
      rw [hcw, hru, k31]; exact ⟨a1, a2⟩
    · exact absurd hf nf
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
        intro hc
        have := hc.1
        unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock
          TcpLayerTopDataGeneralGoTextRecv.ecnOn at this
        rw [hoff] at this; simp at this
      rw [hcw, hru, k31, d35 hf hoff, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hf nf
  · rw [hhold]; exact c24 h
  · rw [hhold] at h; exact c25 h
  · obtain ⟨a1, a2, a3⟩ := c26 hc hcw'
    exact ⟨by rw [hhold]; exact a1, by rw [hret]; exact a2, fun hfar => by rw [hret]; exact a3 hfar⟩
  · -- the SACK entry with ECN on: its marker (CWR owed, `reduced_until` at SND.MAX)
    have hent : TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 :=
      hentryE hntw2 (fun h => hrc (h.trans (hs3rec hnf)))
    obtain ⟨-, smax, sagr, -, -⟩ := hentry hent
    obtain ⟨ke, -, -, -, -⟩ := hent
    rw [hcw, hru, ke, sagr, hon, smax]
    exact ⟨rfl, rfl⟩
  · -- the SACK entry with ECN off: the ECN state kept
    have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
      intro hc
      have := hc.1
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock
        TcpLayerTopDataGeneralGoTextRecv.ecnOn at this
      rw [hoff] at this; simp at this
    rcases hc2 with k31 | ⟨-, hon, -⟩
    · rw [hcw, hru, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · rw [hoff] at hon; cases hon

#print axioms close_go_same_ack_ecn_row

/-- **The retransmission timer of the processed CLOSE-WAIT row with data
outstanding** (the second half of `unacked_rto_armed` and the retransmission
half of `zwp_armed`, where CLOSE-WAIT does not raise `owes`). On an ACK of new
data short of SND.MAX the ACK check leaves the timer armed (`AckRtoArmed`,
RFC 6298 section 5.3: "restart it so that it will expire after RTO seconds"),
which the host clock reads through the old row's `EcnHoldClock`
(`ack_rto_armed_at_host`). On an ACK of nothing new the data outstanding was
outstanding on the old row, whose `hold` gives it ready, a running timer or the
clock past the RTO; the ACK check keeps the timer or arms it at now plus the
RTO (`handle_ece`, RFC 3168 section 6.1.2), keeps the estimator and never clears
the timer hold (`close_go_same_ack_ecn_row`). The tail keeps the timer, the
estimator and the hold (`close_tail_any`), and `owes` once raised
(`closeWait_go_ready`). -/
theorem closeWait_go_rto_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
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
      ok (reply, c'))
    {clk clk' : U64}
    (hold : c.send.una.val < c.send.max.val →
      RowReadyOrDeferred c ∨ c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c clk)
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val)
    (hlt : c'.send.una.val < c'.send.max.val) :
    RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clk' := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hcw
  have hcwfin := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin
  obtain ⟨-, -, -, -, k_rtt, -, -, -, k_send, -, -, -, -, -, -, htm, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  obtain ⟨-, h2st, hready, -, -⟩ :=
    TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready lwB lwE env hcw hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · rw [h2st] at htw; cases htw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, a_max, -, -, -, a_now, -⟩ := hin2 hrange
  have hfw1 : c.state ≠ .FinWait1 := by rw [hcw]; intro h; cases h
  have hcl : c.state ≠ .Closing := by rw [hcw]; intro h; cases h
  have hla : c.state ≠ .LastAck := by rw [hcw]; intro h; cases h
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    have h2nc : c2.state ≠ .Closed := by rw [h2st]; intro h; cases h
    have h2ntw : c2.state ≠ .TimeWait := by rw [h2st]; intro h; cases h
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax h2nc h2ntw) hprior
        (by rw [hcw]; trivial) (by rw [hcw]; intro h; cases h) hrto hclk hnow
        (by rw [a_now]; exact hnow) with fin | prog
    · exact Or.inr (Or.inl (by rw [k_rt]; exact fin))
    · exact Or.inr (Or.inr (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    obtain ⟨-, -, e_una, e_max, -, -, -, -, -, e_hold, -, -, e_rt, -, -, -⟩ :=
      close_go_same_ack_ecn_row lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
        hlift hle (fun at' h => absurd h (hcwfin hcw at'))
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans (hsame hfw1 hcl hla hrange hadv).1
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    rcases e_rt with hk | hk
    · rcases hold hlt0 with h | h | h
      · exact Or.inl (hready h)
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (h.of_frame (by rw [e_rtt]) e_hold hclk))
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (Or.inl (by rw [e_rtt]; omega)))

#print axioms closeWait_go_rto_armed

/-- **The retransmission timer of the processed CLOSE-WAIT row with data outstanding**
(`unacked_retransmit_armed`, RFC 6298 section 5.1: while data is outstanding the timer
runs), as `closeWait_go_rto_armed` with the old row's clause of the same form for
`hold`. On an ACK of new data short of SND.MAX the ACK check leaves the timer armed
(`AckRtoArmed`); on an ACK of nothing new SND.UNA and SND.MAX are the old row's, whose
`hold` gives a running timer, the clock past the RTO or a queued FIN on a ready or
deferred row, and the ACK check keeps the timer or arms it at now plus the RTO, keeps
the estimator, the hold and the FIN, and `owes` once raised (`close_go_same_ack_ecn_row`,
`close_go_keep_any`). -/
theorem closeWait_go_retransmit_armed (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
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
      ok (reply, c'))
    {clk clk' : U64}
    (hold : c.send.una.val < c.send.max.val →
      c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c clk ∨
        (c.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c) ∨ c.state = .Listen)
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val)
    (hlt : c'.send.una.val < c'.send.max.val) :
    c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clk' ∨
      (c'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c') ∨ c'.state = .Listen := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hcw
  have hcwfin := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin hcwfin
    hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, -, -, -, k_rtt, -, -, -, k_send, -, -, -, -, -, -, htm, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  obtain ⟨-, h2st, hready, -, -⟩ :=
    TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready lwB lwE env hcw hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · rw [h2st] at htw; cases htw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, a_max, -, -, -, a_now, -⟩ := hin2 hrange
  have hfw1 : c.state ≠ .FinWait1 := by rw [hcw]; intro h; cases h
  have hcl : c.state ≠ .Closing := by rw [hcw]; intro h; cases h
  have hla : c.state ≠ .LastAck := by rw [hcw]; intro h; cases h
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    have h2nc : c2.state ≠ .Closed := by rw [h2st]; intro h; cases h
    have h2ntw : c2.state ≠ .TimeWait := by rw [h2st]; intro h; cases h
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax h2nc h2ntw) hprior
        (by rw [hcw]; trivial) (by rw [hcw]; intro h; cases h) hrto hclk hnow
        (by rw [a_now]; exact hnow) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (Or.inl (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    obtain ⟨-, -, e_una, e_max, -, -, -, -, -, e_hold, -, -, e_rt, -, -⟩ :=
      close_go_same_ack_ecn_row lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
        hlift hle (fun at' h => absurd h (hcwfin hcw at'))
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans (hsame hfw1 hcl hla hrange hadv).1
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    rcases e_rt with hk | hk
    · rcases hold hlt0 with h | h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [e_rtt]) e_hold hclk))
      · rcases h with ⟨hf, hr⟩ | hl
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [k.fin]; exact hf, hready hr⟩))
        · rw [hcw] at hl; cases hl
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [e_rtt]; omega)))

#print axioms closeWait_go_retransmit_armed

/-- **The retransmission timer of the processed CLOSING or LAST-ACK row with data
outstanding** (`unacked_retransmit_armed`, RFC 6298 section 5.1), as
`closeWait_go_retransmit_armed`. With SND.UNA below SND.MAX after the arrival our FIN
(sent at `at'`, `at' + 1 = SND.MAX`, `hfin_flight`) is not acknowledged, so the ACK check
keeps the state, `owes` and the FIN (`arrive_ack_with_sync_total_detail_spec`): the row does
not enter TIME-WAIT. On an ACK of new data short of SND.MAX the ACK check leaves the timer
armed (`AckRtoArmed`); on an ACK of nothing new SND.UNA and SND.MAX are the old row's, whose
`hold` gives a running timer, the clock past the RTO or a queued FIN, and the ACK stage keeps
the estimator (`close_go_stage`) and keeps the timer or arms it at now plus the RTO
(`close_go_same_ack_ecn_row`); a FIN that is not none makes the tail owe a segment
(`close_tail_any`). -/
theorem closing_go_retransmit_armed (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hcl : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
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
      ok (reply, c'))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    {clk clk' : U64}
    (hold : c.send.una.val < c.send.max.val →
      c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c clk ∨
        (c.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c) ∨ c.state = .Listen)
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val)
    (hlt : c'.send.una.val < c'.send.max.val) :
    c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clk' ∨
      (c'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c') ∨ c'.state = .Listen := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inr hcl
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    intro hcw; rcases hcl with h | h <;> rw [h] at hcw <;> cases hcw
  have hft : HasFourTuple c.state := by rcases hcl with h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by rcases hcl with h | h <;> rw [h] <;> intro h0 <;> cases h0
  obtain ⟨-, -, -, -, k_rtt, -, -, -, k_send, -, -, -, -, -, -, htm, -, -, -, k_ecn, -, -, -, -,
    howes_fin, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, a_max, -, -, -, a_now, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hfa⟩ := hin2 hrange
  have hu2max : c2.send.una.val < c.send.max.val := by
    have e1 : c'.send.una = c2.send.una := by rw [k_send]
    have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
    rw [e1, e2] at hlt
    exact hlt
  -- Our FIN is not acknowledged: the ACK check keeps the state, `owes` and the FIN.
  have hkeep : c2.state = c.state ∧ c2.send.fin = c.send.fin := by
    cases hf : c.send.fin with
    | Sent at' =>
      have hnot : ¬ ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) := by
        have h1 := (hfin_flight at' hf).2
        rw [a_una] at hu2max
        by_cases h : c.send.una.val < ack.val <;> simp only [h, ↓reduceIte] at hu2max ⊢ <;> omega
      obtain ⟨-, hs, -, -, -, hfn, -⟩ := hfa.1 (by simp only [hf]; exact decide_eq_false hnot)
      exact ⟨hs, by rw [hfn, hf]⟩
    | None =>
      obtain ⟨-, hs, -, -, -, hfn, -⟩ := hfa.1 (by simp only [hf])
      exact ⟨hs, by rw [hfn, hf]⟩
    | Queued =>
      obtain ⟨-, hs, -, -, -, hfn, -⟩ := hfa.1 (by simp only [hf])
      exact ⟨hs, by rw [hfn, hf]⟩
  have h2nc : c2.state ≠ .Closed := by rw [hkeep.1]; rcases hcl with h | h <;> rw [h] <;> nofun
  have h2ntw : c2.state ≠ .TimeWait := by rw [hkeep.1]; exact hntw
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · exact absurd htw h2ntw
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hackmax : ack.val < c.send.max.val := by
      rw [a_una] at hu2max; simp only [hadv, ↓reduceIte] at hu2max; exact hu2max
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax h2nc h2ntw) hprior
        hft hntw hrto hclk hnow (by rw [a_now]; exact hnow) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (Or.inl (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    obtain ⟨-, -, e_una, e_max, -, -, -, -, -, e_hold, -, -, e_rt, -, -, -⟩ :=
      close_go_same_ack_ecn_row lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
        hlift hle hfin_flight
    obtain ⟨ack1, r, hl1, -, -, r_rtt, -, -, -, -, -, -, -, -, r_same, -⟩ :=
      close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
    rw [hlift] at hl1
    obtain rfl := TcpLayerArrive.ok_inj hl1
    have e_rtt : c'.rtt = c.rtt := r_rtt.trans (r_same hadv).1
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    rcases e_rt with hk | hk
    · rcases hold hlt0 with h | h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [e_rtt]) e_hold hclk))
      · rcases h with ⟨hf, -⟩ | hl
        · refine Or.inr (Or.inr (Or.inl ⟨by rw [k_send, hkeep.2]; exact hf, Or.inl ?_⟩))
          exact howes_fin (by rw [hkeep.2, hf]; nofun)
        · rcases hcl with h0 | h0 <;> rw [h0] at hl <;> cases hl
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [e_rtt]; omega)))

#print axioms closing_go_retransmit_armed

/-- **`EcnHoldClock` of the processed CLOSE-WAIT, CLOSING or LAST-ACK row**
(the `ecn_hold_clock` clause of `ProcRowOk`). Entering TIME-WAIT stops the
timer. Otherwise the ACK stage's row `c2` is live, so a held, saturated
retransmission deadline of `c2` was held and saturated on the old row or
allocated saturated (`AckHoldSource`,
`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source`); the
receive tail keeps the clock, the RTT state, the hold and the retransmission
timer (`close_tail_any`), and `TcpLayerTopDataGeneralGo.ack_hold_source_at_host`
puts the host clock in the upper half of its range. `hprior` is the old row's
clause at the old clock `clk`, `hrto` and `hrto'` the old and the processed
row's RTO bounds. -/
theorem close_go_ecn_hold_clock (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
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
      ok (reply, c'))
    {clk clk' : U64}
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000) (hrto' : c'.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val) :
    EcnHoldClock c' clk' := by
  obtain ⟨-, h2st, k_st, k_now, k_rtt, -, -, -, -, -, -, -, -, -, -, htm, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  by_cases htw : c2.state = .TimeWait
  · exact EcnHoldClock.of_time_wait (k_st.trans htw)
  have h2nc : c2.state ≠ .Closed := by
    rcases h2st with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h htw
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨step2, c2'', hstep2, hold2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source _ _ _ _
      lwB lwE c sg sack sack_len ack hlift hrange env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep2
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep2)
  subst hs3 hs4
  have hsource : TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
    have actual := hold2 h2nc htw
    have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
    unfold TcpLayerTopCloseArriveAckSpec.AckHoldSource at actual ⊢
    rw [k_rtt, k_now, k_rt, k_hold]
    exact actual
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnow2 : c2.now = c.now := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_now, -⟩ := hin2 hrange
    exact a_now
  exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host hsource hprior hft hntw hrto hrto' hclk
    hnow (by rw [k_now, hnow2]; exact hnow)

#print axioms close_go_ecn_hold_clock

end Stage


/-! ## The fields once our SYN is acknowledged -/

section Fields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An established log stays established after a received segment without
SYN (the event is latched). -/
theorem established_snoc_rx (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) (h : established a p = true) :
    established a (p ++ [.received x]) = true := by
  have hps := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn).1
  unfold established at h ⊢
  rw [hps]
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ h.2⟩

/-- The log of a CLOSING or LAST-ACK row whose SYN is acknowledged is
established. -/
theorem established_of_synAcked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hsa : c.send.iss.val < c.send.una.val) :
    established inc.agreed inc.proto = true := by
  have hs := (hm.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
  unfold established
  rw [env.peer_syn, hs, decide_eq_true hsa]
  rfl

/-- The entries of the run's own sample are reaction entries. -/
theorem optRtt_react (optRtt : Option Nat) (t : Nat) :
    ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t), ReactEntry e := by
  intro e he
  cases optRtt with
  | none => cases he
  | some r =>
    rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl,
      List.mem_singleton] at he
    exact Or.inl ⟨t, r, he⟩

theorem split_react {optRtt : Option Nat} {t : Nat} {es2 : List (Entry Msg)}
    (hes2 : ∀ e ∈ es2, ReactEntry e) :
    ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t) ++ es2, ReactEntry e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact optRtt_react optRtt t e h
  · exact hes2 e h

#print axioms established_snoc_rx
#print axioms established_of_synAcked
#print axioms optRtt_react
#print axioms split_react

/-- **`rto_sync` of the processed CLOSING or LAST-ACK row and the estimator
containment** against the record's new last log, once our SYN is acknowledged.
On an ACK of new data the run observes its own sample (`optRtt`, through
`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync`); on an ACK of nothing
new the estimator is the old row's and the run takes no sample
(`w_rtt_stay`), so the RTO state of the established log stays
(`TcpLayerTopDataGeneralGoAckObs.rto_sync_receive_react_no_sample`).
`contained` is the old row's `RowRecovery.rto_est_sync`. -/
theorem close_go_rto_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsa : c.send.iss.val < c.send.una.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  obtain ⟨ack, r, hlift, -, -, s_rtt, -, -, -, -, -, -, -, -, s_same, s_obs, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  by_cases hadv : c.send.una.val < ack.val
  · have obs := (s_obs hsa hadv).2
    rw [← s_rtt] at obs
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync hm hft hest_old hest_after hes2
      hes2_rtt obs htv (w_rtt_native ack hlift hadv tv htv) config contained
  · have hnone := w_rtt_stay ack hlift hadv
    subst hnone
    have hsame : c'.rtt = c.rtt := s_rtt.trans (s_same hadv).1
    rw [show optEntry (none : Option Nat) (Entry.rtt (Message := Msg) t) ++ es2 = es2 from rfl]
    exact TcpLayerTopDataGeneralGoAckObs.rto_sync_receive_react_no_sample hm hft hest_old
      hest_after hes2 hes2_rtt hsame contained

#print axioms close_go_rto_sync

/-- **`last_send_rto` of the processed CLOSING or LAST-ACK row**, our SYN acknowledged
before the ACK, by it, or not yet: every last send's RTO is at most the RTO now on the
record's new last log (`lastSend_rto_le`), which the receive, the run's sample and the
reaction keep entered with its values (`shapeOk_receive_react`). -/
theorem close_go_last_send_rto (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c' : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat} {es2 : List (Entry Msg)}
    (hshape : ShapeOk (entries inc.log)) (hes2 : ∀ e ∈ es2, ReactEntry e) :
    Fld.last_send_rto.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hlog : entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log =
      entries inc.log ++ Entry.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2) := by
    rw [procInc_entries]
  dsimp only [Fld.holds]
  intro _ _ y t0 r0 _ hls
  rw [hlog] at hls ⊢
  exact lastSend_rto_le _ _ (shapeOk_receive_react _ x m t optRtt es2 hshape hes2) y t0 r0 hls

#print axioms close_go_last_send_rto

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING or LAST-ACK row** once
our SYN is acknowledged. On an ACK of new data the timer is off, restarted at
now plus the RTO (RFC 6298 section 5.3), or the data is all acknowledged
(`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer`; on entering
TIME-WAIT it is off). On an ACK of nothing new SND.UNA, its last send and the
RTO stay; the timer is the old one (the old row's field), or armed at now
plus the old RTO (`handle_ece`), past the last send (`htime`) plus its RTO
(`last_send_rto` and `rto_sync` of the old row), or saturated at FAR. `hrto` is
the processed row's `rto_sync` (`close_go_rto_sync`). -/
theorem close_go_retrans_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsa : c.send.iss.val < c.send.una.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (hrto : Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, r, hlift, -, s_una, s_rtt, -, -, -, -, -, -, -, s_rt, s_same, -, s_adv, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hsa env.una_le_max
  have hss_old := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hm hft hiss_max
  have hrto_c : TcpLayerTopCloseSpec.connRtoU64 c' = TcpLayerTopCloseSpec.connRtoU64 r := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [s_rtt]
  have hrto1 : (rtoAfter tcpEndpointConfig.rto
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
      (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
    have h := hrto
    dsimp only [Fld.holds] at h
    exact (h hft').1
  by_cases hadv : c.send.una.val < ack.val
  · obtain ⟨⟨-, -, -, a_rt, -, -⟩, -, -, -⟩ := s_adv hadv
    have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
    refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer (now := c.now)
      hest_old hest_after hes2 hes2_rtt htime hrto1 ?_ ?_
    · intro _ hlt t0 r0 hls
      rw [k_una] at hls
      rw [k_una, k.max] at hlt
      exact hm.last_send_rto hft hest_old _ t0 r0
        (TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          ack.val (by rw [hss_old.1]; rfl) hss_old.2.1 hss_old.2.2 (Nat.le_of_lt hadv) hlt
          (Nat.lt_of_le_of_lt env.flight_le (by norm_num))) hls
    · rcases s_rt with same | ⟨-, far⟩
      · rcases a_rt with afar | deadline | ⟨full, -, -, -⟩
        · left; rw [same]; exact afar
        · right; left
          rw [same, hrto_c]
          exact deadline
        · right; right; rw [k_una, k.max, full]
      · left; exact far
  · -- nothing new: SND.UNA, its last send and the RTO are the old row's
    have hnone := w_rtt_stay ack hlift hadv
    subst hnone
    obtain ⟨hrtt, hrt, hge⟩ := s_same hadv
    have k_una : c'.send.una = c.send.una := by rw [s_una]; simp [hadv]
    dsimp only [Fld.holds]
    intro _ running houts t0 r0 last
    have hlog : entries (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).log =
        (entries inc.log ++ [Entry.received x m]) ++ es2 := by
      rw [procInc_entries]; simp [optEntry]
    have hag : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).agreed =
        inc.agreed := rfl
    rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes2 hes2_rtt,
      TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (Entry.received x m) _ trivial
        (synRtoReinit_false_of_established _ hest_old), k_una] at last
    rw [k_una] at houts
    have hk_max := congrArg UScalar.val k.max
    have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
        true :=
      TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
        c.send.una.val (by rw [hss_old.1]; rfl) hss_old.2.1 hss_old.2.2 (Nat.le_refl _)
        (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
    have hr0 : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
      hm.last_send_rto hft hest_old _ t0 r0 hout_old last
    have hrto_old := ((hm.rto_sync hft).1)
    have hrt' : c'.timers.retransmit = r.timers.retransmit := by
      rcases s_rt with h | ⟨-, h⟩
      · exact h
      · exact absurd h running
    rcases hrt with kept | armed
    · -- the old timer
      have hold : c.timers.retransmit ≠ seq.FAR := by
        rw [← kept, ← hrt']; exact running
      have h0 := hm.retrans_timer_ge_lastSend hft hold
        (by omega) t0 r0 last
      rw [hrt', kept]
      exact h0
    · -- armed at now plus the old RTO, or saturated at FAR
      obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0, hrto_old]

#print axioms close_go_retrans_timer

/-- **`retrans_sync` of the processed CLOSING or LAST-ACK row after an ACK of new
data** (`ack`, SND.UNA < SEG.ACK), the ACK of our SYN included. On a partial
ACK the run restarts SND.UNA's stall clock at now, clears the R1 advice, with
idle on sets the outstanding time, and with the send window zero clears the
probe time (`AckAdvancingTimers`); the row stays out of TIME-WAIT, as the ACK
stops short of SND.MAX and our FIN is just below it (`hfin_flight`,
`TcpLayerTopDataGeneralGoTakesText.close_fin_flight`). A full ACK leaves
nothing outstanding. -/
theorem close_go_retrans_sync_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', r, hlift', hle, s_una, -, s_retrans, s_os, -, s_send, -, -, s_idle, -, -, -,
    s_adv, -⟩ := close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨⟨-, -, -, -, a_part, -⟩, -, -, w_probe⟩ := s_adv hadv
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  have hiss_max : c.send.iss.val < c.send.max.val :=
    Nat.lt_of_le_of_lt env.iss_le_una (Nat.lt_of_lt_of_le hadv hle)
  by_cases hpart : ack.val < c.send.max.val
  · obtain ⟨p_us, p_r1, p_os⟩ := a_part hpart
    have hold := (hm.snd_sync hft hiss_max).2.1
    have hnew := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.1
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m _ (split_react hes2), k_una,
      show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
        rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
    have hnew' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := hnew
    have hmoved : ((sndState inc.agreed inc.proto).una !=
        (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
      rw [hold, hnew']
      exact TcpLayerTopDataGeneralGoAdvRow.ofNat32_bne hadv
        (TcpLayerTopDataGeneralGoAdvRow.ack_sub_lt hle env.flight_le)
    have r_iss : c'.send.iss.val < c'.send.una.val := by
      rw [k.iss, k_una]; exact Nat.lt_of_le_of_lt env.iss_le_una hadv
    have r_flight : c'.send.max.val - c'.send.una.val ≤ 1073741826 := by
      rw [k_una, k.max]; exact TcpLayerTopDataGeneralGoAdvRow.flight_after hadv env.flight_le
    have r_tw : c'.state ≠ .TimeWait := by
      intro htw
      obtain ⟨at', hfs⟩ := k.tw_fin_sent htw
      have h1 := (k.fin_acked at' hfs).mpr htw
      have h2 := (hfin_flight at' hfs).2
      rw [k_una] at h1
      omega
    have r_ack : x.seg.header.flags.ack = true := by
      show x.arrival.segment.header.flags.ack = true
      rw [hxa]; exact hack
    have r_since : c'.retrans.una_since.val = x.t := by rw [s_retrans, p_us, hxt]
    have r_r1 : c'.retrans.r1_advised = false := by rw [s_retrans]; exact p_r1
    have r_os : c'.idle = .On → c'.outstanding_since = c'.retrans.una_since := by
      intro hon
      rw [s_os, s_retrans, p_us]
      exact p_os (s_idle.symm.trans hon)
    have r_probe : c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR := by
      intro hw
      rw [s_retrans]
      exact w_probe (by rw [← s_send]; exact hw)
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync (split_react hes2) hsnd hmoved
      r_iss r_flight r_tw r_ack hact r_since r_r1 r_os r_probe
  · intro _ hlt
    rw [k_una, k.max] at hlt
    exact absurd hlt hpart

#print axioms close_go_retrans_sync_adv

/-- A CLOSING or LAST-ACK row preserves its retransmission stall after an ACK
that leaves SND.UNA at ISS. Once the SYN is acknowledged, a zero window
before or after the ACK restarts the stall (RFC 9293 section 3.8.6.1).
The receive tail keeps the ACK stage's timers and send record. SND.UNA
does not pass the local FIN, so the row stays out of TIME-WAIT. -/
theorem close_go_retrans_sync_stay (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv)
    (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : ¬ c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  dsimp only [Fld.holds]
  intro _ flight
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', _r, hlift', -, s_una, -, -, -, -, -, -, -, s_idle, -, -, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = c.send.una := by rw [s_una]; simp [hadv]
  -- the receive tail keeps the ACK stage's retransmission state and send record
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have e_retrans : c'.retrans = c2.retrans := by rw [hshape]
  have e_os : c'.outstanding_since = c2.outstanding_since := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  -- the shared same-ACK walk
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨w_zero, w_nz, w_preSyn⟩ :=
    TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk lwE env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) hopen hgo hlift (Nat.le_of_not_lt hadv)
  -- SND.UNA stays below our FIN, so the row stays out of TIME-WAIT
  have r_tw : c'.state ≠ .TimeWait := by
    intro htw
    obtain ⟨at', hfs⟩ := k.tw_fin_sent htw
    have h1 := (k.fin_acked at' hfs).mpr htw
    have h2 := (hfin_flight at' hfs).1
    rw [k_una] at h1
    omega
  -- the log after the receive, from the processed row's `snd_sync`
  have hsnd1 : Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc [Entry.received x m]) := by
    dsimp only [Fld.holds] at hsnd ⊢
    intro h1 h2
    have h := hsnd h1 h2
    rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m _ (split_react hes2),
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m _ (split_react hes2)] at h
  have hiu' : c'.send.iss.val ≤ c'.send.una.val := by
    rw [k.iss, k_una]
    exact env.iss_le_una
  have hss1 := hsnd1 hft' (Nat.lt_of_le_of_lt hiu' flight)
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
  rw [hp1, ha1] at hss1
  have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
      decide (c.send.iss.val < c.send.una.val) := by
    rw [hss1.2.2.2.1, k.iss, k_una]
  have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := by
    rw [hss1.2.1, k_una]
  have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)) := by
    by_cases acked : c.send.iss.val < c.send.una.val
    · have afterAcked : c'.send.iss.val < c'.send.una.val := by rwa [k.iss, k_una]
      have adopted := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync
        hsnd1 hft' r_tw afterAcked k.una_le
      unfold zeroWindowRegime
      rw [hsa1, decide_eq_true acked, Bool.true_and, Bool.true_and, Bool.eq_iff_iff,
        decide_eq_true_eq]
      exact adopted
    · simp only [zeroWindowRegime, hsa1, decide_eq_false acked, Bool.false_and]
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [hxa]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [hxa]; exact hsyn
  have synced := TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row
    (l' := l') (nm' := nm') (m := m) (rs := optEntry optRtt (Entry.rtt t) ++ es2) hm hft hntw
    env.iss_le_una env.una_le_max env.flight_le k_una k.max s_idle hsa1 huna1 hzw1
    hack_x hsyn_x hact hxt (split_react (optRtt := optRtt) (t := t) hes2)
    (fun acked hz => by
      rw [e_retrans, e_os]
      exact w_zero acked (by rwa [e_send] at hz))
    (fun h0 h1 => by
      rw [e_retrans, e_os]
      exact w_nz h0 (by rwa [e_send] at h1))
    (fun early => by
      rw [e_retrans, e_os, e_send]
      exact w_preSyn early)
  exact synced hft' flight

#print axioms close_go_retrans_sync_stay

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row after an ACK of new
data** (`ack`), the ACK of our SYN included (RFC 6298 section 3). A Karn
marker the run clears with Timestamps off is covered by this ACK
(`w_karn_covered`), so the run takes its sample (`ackRttSample`), the first
reaction entry (`w_rtt_native`), which follows every original send; otherwise
the marker and its history are the old row's
(`TcpLayerTopDataGeneralGo.advancing_ack_karn_received` on `AckAdvancingKarn`). -/
theorem close_go_karn_sync_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (w_karn_covered : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val) :
    Fld.karn_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  obtain ⟨ack', _r, hlift', hle, s_una, -, -, -, -, -, s_agr, -, -, -, -, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  -- the ACK stage's Karn marker (the ACK of our SYN included), kept by the receive tail
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step2, c2', hrun2, s_karn⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift ⟨by omega, hle⟩ env.state env.cold env.send_buf
      env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hadv
  rw [hgo] at hrun2
  obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
  rw [← hc2] at s_karn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have e_karn : c'.karn = c2.karn := by rw [hshape]
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
  · have hcov := w_karn_covered ack hlift hadv hcl.1 hcl.2.1 hcl.2.2
    have hoffc : c.agreed.stamps = .Off := by rw [← s_agr]; exact hcl.1
    obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hm.karn_sync hft).1 hcl.2.2
    have hsent : c.karn.sent_at.val ≤ c.now.val := by
      rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
    have hsome := w_rtt_native ack hlift hadv tv htv
    simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent, and_self,
      ↓reduceIte, Option.map_some] at hsome
    obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
    subst hd
    exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction lwB lwE hcl.2.1 (split_react hes2)
      (j := 0) (t := t) (delay := d) rfl
  · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l') lwB lwE hm hft
      s_karn e_karn (by rw [k_una]) (Nat.le_of_lt hadv) k.max (by rw [s_agr])
      (fun h1 h2 => by
        cases h3 : c.karn.active
        · rfl
        · exact absurd ⟨h1, h2, h3⟩ hcl)
      (split_react hes2)

#print axioms close_go_karn_sync_adv

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row after an ACK of
nothing new that starts no fast retransmit** (`ack`, SEG.ACK ≤ SND.UNA; RFC
6298 section 3, RFC 5681 section 3.2): the ACK stage's duplicate outcome
(`close_go_stage`, `AckDuplicateOutcome`) keeps the Karn marker unless the
segment is a third duplicate ACK `duplicate` handles (`hquiet`: SEG.ACK =
SND.UNA, no text, no FIN, data in flight and `DuplicateFirstGuard`); the
receive tail keeps the stage's marker, and the receive and its reactions keep
`karn_sync` (`rxQuiet_karn`, `karn_reaction_append_any`). As
`TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet` on ESTABLISHED. -/
theorem close_go_karn_sync_stay (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : ¬ c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hquiet : ¬ (ack = c.send.una ∧ sg.text = 0#usize ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
      c.send.iss.val < c.send.una.val)) :
    Fld.karn_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  obtain ⟨ack', _r, hlift', -, s_una, -, -, -, s_karn, -, s_agr, -, -, -, -, -, -, s_dup⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = c.send.una := by rw [s_una]; simp [hadv]
  obtain ⟨before, hbu, hbm, hbi, hbk, hiff, hout, -⟩ := s_dup hadv
  -- the duplicate stage starts no fast retransmit
  have hnot : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) ≠ true ∨
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard before sg.window := by
    by_cases hd : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
        (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
        (before.send.una > before.send.iss)) = true
    · right
      intro hg
      apply hquiet
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdv
      refine ⟨hdv.1.1.1.1.trans hbu, hdv.1.1.1.2, ?_, ?_, hiff.mp hg, ?_⟩
      · cases hx : ((sg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.1.2; rw [hbm, hbu] at this; exact this
      · have := hdv.2; rw [hbi, hbu] at this; exact this
    · exact Or.inl hd
  obtain ⟨hseq, hsent, hactive, -, -⟩ := hout
  have hka : c'.karn.active = c.karn.active := by rw [s_karn, hactive hnot, hbk]
  have hks : c'.karn.seq = c.karn.seq := by rw [s_karn, hseq, hbk]
  have hkt : c'.karn.sent_at = c.karn.sent_at := by rw [s_karn, hsent, hbk]
  have before_holds : Fld.karn_sync.holds lwB lwE l nm c' inc := by
    dsimp only [Fld.holds]
    intro _
    obtain ⟨activeBefore, inactiveBefore⟩ := hm.karn_sync hft
    rw [hka, hks, hkt, k_una, k.max, s_agr]
    exact ⟨activeBefore, inactiveBefore⟩
  have kept : TcpLayerTopFrame.FieldKept .karn_sync nm l l' inc (procInc inc [.received x m]) :=
    TcpLayerTopFrame.rxQuiet_karn (nm := nm) (l := l) (l' := l') (inc := inc) (x := x) (m := m)
  have received := kept B E iR iM eR eM lwB lwE c' before_holds
  have result := TcpLayerTopDataGeneralGoReact.karn_reaction_append_any lwB lwE
    (es := optEntry optRtt (Entry.rtt t) ++ es2)
    (split_react (optRtt := optRtt) (t := t) hes2) received
  simp only [procInc, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append] at result ⊢
  exact result

#print axioms close_go_karn_sync_stay

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row at a third duplicate
ACK** (`hthird`: SEG.ACK = SND.UNA, no text, no FIN, data in flight and
`DuplicateFirstGuard`; RFC 5681 section 3.2, RFC 6298 section 3): the
duplicate stage clears the Karn marker (`close_go_stage`, `AckDuplicateOutcome`),
the receive tail keeps the stage's marker, and every earlier send is followed by
the `.lossDetected` entry of `lossSuffix` (`go_slice_third_duplicate_karn_field`).
As `TcpLayerTopDataGeneralGoReact.same_ack_karn_third` on ESTABLISHED. -/
theorem close_go_karn_sync_third (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {ack : U64} {optUrg : Option Nat}
    (reduced : Bool)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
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
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : ¬ c.send.una.val < ack.val)
    (hthird : ack = c.send.una ∧ sg.text = 0#usize ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
      c.send.iss.val < c.send.una.val) :
    Fld.karn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c2 x.t reduced))) := by
  obtain ⟨ack', _r, hlift', -, -, -, -, -, s_karn, -, -, -, -, -, -, -, -, s_dup⟩ :=
    close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨before, hbu, hbm, hbi, -, hiff, hout, hcong, -⟩ := s_dup hadv
  obtain ⟨hack_eq, hempty, hnofin, hflight, hguard, issued⟩ := hthird
  have hdup : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
    have hf : before.send.una.val < before.send.max.val := by rw [hbu, hbm]; exact hflight
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hack_eq.trans hbu.symm, hempty⟩, by simp [hnofin]⟩, hf⟩, ?_⟩
    rw [hbi, hbu]
    exact issued
  have h := TcpLayerTopDataGeneralGo.go_slice_third_duplicate_karn_field (l := l') (nm := nm')
    (inc := inc) (x := x) (m := m) (urgent := optUrg) (reduced := reduced) lwB lwE hdup
    (hiff.mpr hguard) hout s_karn
  simp only [hbu, ← hcong] at h
  simpa only [TcpLayerTopDataGeneralGoReact.lossSuffix, List.cons_append, List.append_assoc]
    using h

#print axioms close_go_karn_sync_third

end Fields

/-! ## The fields while our SYN stays unacknowledged

A CLOSING row can still have SND.UNA = ISS (FIN-WAIT-1 entered from
SYN-RECEIVED, `RowsInv.syn_una_iss_sync`). An ACK that does not move SND.UNA
leaves the log unestablished (`snd_sync` of the processed row: our SYN is not
acknowledged), so RFC 6298 section 5.7 does not fire and the RTO state stays. -/

section Unestablished

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An entry other than an RTT sample, its clearing or a timer expiry keeps the
RTO state when the log after it is not established (RFC 6298 section 5.7 fires
only when the log becomes established). -/
theorem rtoAfter_snoc_unest (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hkind : (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True))
    (hun : established a (proj (tr ++ [e])) = false) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  dsimp only
  rw [hun]
  simp only [Bool.and_false, Bool.false_and]
  cases e <;> first | rfl | exact (hkind : False).elim

/-- Entries other than RTT samples, their clearing or timer expiries keep the RTO
state while our SYN is not acknowledged. -/
theorem rtoAfter_append_unest (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hkind : ∀ e ∈ es,
      (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True))
    (hsyn : (sndState a (proj (tr ++ es))).synAcked = false) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ y ∈ pre,
        (match y with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True) :=
      fun y hy => hkind y (List.mem_append_left _ hy)
    have hpreSyn : (sndState a (proj (tr ++ pre))).synAcked = false := by
      cases h : (sndState a (proj (tr ++ pre))).synAcked
      · rfl
      · have h2 := TcpProtoSpec.SendStream.sndState_synAcked_append a (proj (tr ++ pre))
          (proj [e]) h
        rw [← TcpProtoSpec.SendStream.proj_append, List.append_assoc] at h2
        rw [h2] at hsyn
        cases hsyn
    have hun : established a (proj ((tr ++ pre) ++ [e])) = false := by
      unfold established
      rw [List.append_assoc, show (sndState a (proj (tr ++ (pre ++ [e])))).synAcked = false from hsyn]
      simp
    rw [← List.append_assoc, rtoAfter_snoc_unest p a _ e
      (hkind e (List.mem_append_right _ List.mem_cons_self)) hun, ih hpre hpreSyn]

#print axioms rtoAfter_snoc_unest
#print axioms rtoAfter_append_unest

/-- The log after the receive and its reaction is not established while the
processed row's SND.UNA is ISS (its `snd_sync`). -/
theorem synAcked_false_of_stay {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    (hft' : HasFourTuple c'.state)
    (hiss : c'.send.iss = c.send.iss) (hmax : c'.send.max = c.send.max)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c'.send.una = c'.send.iss)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c' inc') :
    (sndState inc'.agreed inc'.proto).synAcked = false := by
  have h := (hsnd hft' (by rw [hiss, hmax]; exact hiss_max)).2.2.2.1
  rw [h, hui]
  simp

#print axioms synAcked_false_of_stay

/-- **`rto_sync` and the estimator containment of the processed CLOSING row
while our SYN stays unacknowledged** (SND.UNA = ISS and the ACK moves nothing):
the estimator is the old row's, the run takes no sample (`w_rtt_stay`), and
the receive and the reaction keep the RTO state of the unestablished log
(`rtoAfter_append_unest`). `hsnd` is the processed row's `snd_sync`. -/
theorem close_go_rto_sync_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hui : c.send.una = c.send.iss) (hstay : c'.send.una = c.send.una)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, r, hlift, -, s_una, s_rtt, -, -, -, -, -, -, -, -, s_same, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hadv : ¬ c.send.una.val < ack.val := by
    intro hadv
    rw [hstay] at s_una
    simp only [hadv, ↓reduceIte] at s_una
    rw [← s_una] at hadv
    exact Nat.lt_irrefl _ hadv
  have hnone := w_rtt_stay ack hlift hadv
  subst hnone
  have hsame : c'.rtt = c.rtt := s_rtt.trans (s_same hadv).1
  have hsyn' := synAcked_false_of_stay hft' k.iss k.max hiss_max (by rw [hstay, hui, k.iss]) hsnd
  have hlog : entries (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).log =
      entries inc.log ++ (Entry.received x m :: es2) := by
    rw [procInc_entries]; simp [optEntry]
  have hag : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).agreed =
      inc.agreed := rfl
  have hproj : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).proto =
      proj (entries inc.log ++ (Entry.received x m :: es2)) := by
    rw [← hlog]; rfl
  have hkeep : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ (Entry.received x m :: es2)) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    refine rtoAfter_append_unest _ _ _ _ (fun e he => ?_) (by rw [← hproj]; exact hsyn')
    rcases List.mem_cons.mp he with h | h
    · rw [h]; trivial
    · rcases hes2 e h with ⟨t', r', rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cv, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩
      · cases hes2_rtt _ h
      all_goals trivial
  refine ⟨?_, ?_⟩
  · dsimp only [Fld.holds]
    intro _
    rw [hlog, hag, hkeep, hsame]
    exact hm.rto_sync hft
  · rw [hlog, hag, hkeep, hsame]
    exact contained

#print axioms close_go_rto_sync_syn

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING row while our SYN stays
unacknowledged**: SND.UNA and its last send stay; the timer is the old one or
past it (the old row's field), or, from off, armed at now plus the RTO
(`handle_ece`), past the last send (`htime`) plus its RTO (`lastSend_rto_le` and the
old row's `rto_sync`). -/
theorem close_go_retrans_timer_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hui : c.send.una = c.send.iss) (hstay : c'.send.una = c.send.una)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hshape : ShapeOk (entries inc.log))
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  obtain ⟨ack, r, hlift, -, s_una, -, -, -, -, -, -, -, -, s_rt, s_same, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hadv : ¬ c.send.una.val < ack.val := by
    intro hadv
    rw [hstay] at s_una
    simp only [hadv, ↓reduceIte] at s_una
    rw [← s_una] at hadv
    exact Nat.lt_irrefl _ hadv
  have hnone := w_rtt_stay ack hlift hadv
  subst hnone
  obtain ⟨-, hrt, hge⟩ := s_same hadv
  dsimp only [Fld.holds]
  intro _ running houts t0 r0 last
  have hlog : entries (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).log =
      (entries inc.log ++ [Entry.received x m]) ++ es2 := by
    rw [procInc_entries]; simp [optEntry]
  have hag : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).agreed =
      inc.agreed := rfl
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hsyn' := synAcked_false_of_stay hft' k.iss k.max hiss_max (by rw [hstay, hui, k.iss]) hsnd
  have hunest : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = false := by
    have hproj : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).proto =
        proj ((entries inc.log ++ [Entry.received x m]) ++ es2) := by
      rw [← hlog]; rfl
    rw [hproj, hag] at hsyn'
    cases h : (sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m]))).synAcked
    · unfold established; rw [h]; simp
    · have h2 := TcpProtoSpec.SendStream.sndState_synAcked_append inc.agreed
        (proj (entries inc.log ++ [Entry.received x m])) (proj es2) h
      rw [← TcpProtoSpec.SendStream.proj_append] at h2
      rw [h2] at hsyn'
      cases hsyn'
  rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes2 hes2_rtt,
    TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
      (entries inc.log) (Entry.received x m) _ trivial (synRtoReinit_false_of_unestablished hunest),
    hstay] at last
  rw [hstay] at houts
  have hk_max := congrArg UScalar.val k.max
  have hrt' : c'.timers.retransmit = r.timers.retransmit := by
    rcases s_rt with h | ⟨-, h⟩
    · exact h
    · exact absurd h running
  rw [hrt']
  by_cases hfar : c.timers.retransmit = seq.FAR
  · rcases hrt with kept | armed
    · exact absurd (hrt'.trans (kept.trans hfar)) running
    · -- armed at now plus the old RTO: SND.UNA's last send is at most now, its RTO at
      -- most the old row's (`lastSend_rto_le`, the old row's `rto_sync`)
      have hr0 : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
        lastSend_rto_le _ _ hshape _ t0 r0 last
      have hrto_old := (hm.rto_sync hft).1
      obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
        at deadline
      have hfar' : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar'] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar']
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      linarith [hr0, hrto_old]
  · have h0 := hm.retrans_timer_ge_lastSend hft hfar (by omega) t0 r0 last
    have h1 : (c.timers.retransmit.val : Rat) ≤ (r.timers.retransmit.val : Rat) :=
      Nat.cast_le.mpr (hge hfar)
    linarith

#print axioms close_go_retrans_timer_syn

/-- **`rto_sync` and the estimator containment of the processed CLOSING row whose ACK
acknowledges our SYN** (SND.UNA = ISS < SEG.ACK; RFC 6298 sections 2 and 5.7): the old log
is not established (its `snd_sync`) and the arrival establishes it (the processed row's
`snd_sync`, `hsnd`). The ACK check ends the handshake's RTT state (`begin_data`) and
observes the ACK's sample on that row
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec`), which the
receive tail keeps, so `TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync` gives
the field. -/
theorem close_go_rto_sync_synack (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hui : c.send.una = c.send.iss)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', _r, hlift', hle, s_una, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hiss_max : c.send.iss.val < c.send.max.val :=
    Nat.lt_of_le_of_lt env.iss_le_una (Nat.lt_of_lt_of_le hadv hle)
  -- the old log is not established: our SYN is not acknowledged (SND.UNA = ISS)
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  -- the arrival establishes it: the processed row's SND.UNA is past ISS
  have hes := split_react (optRtt := optRtt) (t := t) hes2
  have hest : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hws := cwndOnly_proj hes
    have hk_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
    have hacked : c'.send.iss.val < c'.send.una.val := by
      rw [k.iss, hk_una]; exact Nat.lt_of_le_of_lt env.iss_le_una hadv
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.2.2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
      exact h.trans (decide_eq_true hacked)
    unfold established
    rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn).1,
      env.peer_syn, hsa']
    rfl
  -- the native RTT state: `begin_data`, then the ACK's sample, kept by the receive tail
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step2, c2', hrun2, syn⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift ⟨by omega, hle⟩ env.state env.cold env.send_buf
      env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun2
  obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
  obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
  rw [← hc2] at obs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := by rw [hshape]
  rw [← e_rtt] at obs
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  have htvx : conn.Conn.tx_tsval iR iM eR eM xr = ok tv := by
    rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
  have hnative : optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
      fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
    exact w_rtt_native ack hlift hadv tv htv
  exact TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync hm hft hnest hest hes2 hes2_rtt
    began cfg obs htvx hnative config contained

#print axioms close_go_rto_sync_synack

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING row whose ACK acknowledges our
SYN** (SND.UNA = ISS < SEG.ACK; RFC 6298 section 5.3): the run restarts the timer at now
plus the RTO, turns it off, or leaves nothing outstanding (`AckAdvancingTimers`). SND.UNA's
last send is an old send (`lastSend_time_keep`), at most now (`htime`), and its RTO is at
most the RTO now (`lastSend_rto_le`), which is at most the row's (`hrto`, the processed
row's `rto_sync`). -/
theorem close_go_retrans_timer_synack (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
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
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hshape : ShapeOk (entries inc.log))
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (hrto : Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin hcwfin hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', r, hlift', -, s_una, s_rtt, -, -, -, -, -, -, -, s_rt, -, -, s_adv, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨⟨-, -, -, a_rt, -, -⟩, -, -, -⟩ := s_adv hadv
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  have hrto1 : (rtoAfter tcpEndpointConfig.rto
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
      (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
    have h := hrto
    dsimp only [Fld.holds] at h
    exact (h hft').1
  have hlog : entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log =
      entries inc.log ++ Entry.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2) := by
    rw [procInc_entries]
  have hshape' : ShapeOk
      (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log) := by
    rw [hlog]; exact shapeOk_receive_react _ x m t optRtt es2 hshape hes2
  have hnosent : ∀ e ∈ Entry.received x m :: (optEntry optRtt (Entry.rtt (Message := Msg) t) ++ es2),
      ∀ x' n', e ≠ .sent x' n' := by
    intro e he x' n' heq
    subst heq
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · cases optRtt <;> simp [optEntry] at h
      · rcases hes2 _ h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
          cases h'
  dsimp only [Fld.holds]
  intro _ running houts t0 r0 last
  -- the RTO the last send recorded is at most the row's
  have hr0 := lastSend_rto_le _ _ hshape' _ t0 r0 last
  have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := hr0.trans hrto1
  -- the last send is an old send, at most now
  rw [hlog] at last
  obtain ⟨_r1, h1⟩ := lastSend_time_keep _ _ _ _ t0 _ hnosent r0 last
  obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
  have sentBy : t0 ≤ c.now.val := het ▸ htime e he
  have hrt' : c'.timers.retransmit = r.timers.retransmit := by
    rcases s_rt with h | ⟨-, h⟩
    · exact h
    · exact absurd h running
  rcases a_rt with afar | deadline | ⟨full, -, -, -⟩
  · exact absurd (hrt'.trans afar) running
  · rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
      at deadline
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR, core.num.U64.MAX, U64.rMax]
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp [U64.max, U64.numBits]
    rw [hmax, hfar] at deadline
    have below : r.timers.retransmit.val < 18446744073709551616 := by
      have := UScalar.hmax r.timers.retransmit
      rw [UScalarTy.U64_numBits_eq] at this
      exact this
    have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
      intro hv
      apply running
      rw [hrt']
      apply UScalar.eq_of_val_eq
      rw [hv, hfar]
    have hrtt : c'.rtt.rto.val = r.rtt.rto.val := by rw [s_rtt]
    have hrt_def : r.incarnation.timers.retransmit.val = r.timers.retransmit.val := rfl
    have restart : t0 + c'.rtt.rto.val ≤ r.timers.retransmit.val := by omega
    have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
      Nat.cast_le.mpr restart
    push_cast at cast
    rw [hrt']
    linarith
  · rw [k_una, k.max, full] at houts
    exact absurd houts (Nat.lt_irrefl _)

#print axioms close_go_retrans_timer_synack

end Unestablished

/-! ## The timestamp state (`ts_sync`) -/

section Ts

open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopDataGeneralGo (tailEcn tailOwes)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ts_sync` of the processed CLOSING or LAST-ACK row against the arrival
alone** (RFC 7323 sections 4.3 and 5.3), the counterpart of
`TcpLayerTopDataGeneralGo.go_slice_ts_sync`: the ACK check and `heard` keep the
timestamp fields, the clock, RCV.NXT and the octets-sent fields;
on a segment the receive test accepts `note_timestamp` records TS.Recent exactly as the log's
processed decision does (`TcpLayerTopDataGeneralGo.tsSync_snoc_open_take`); on one outside
the window (the zero-window allowance) neither runs nor records
(`TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken`); the ECN steps, the
text stage of a CLOSING or LAST-ACK row (which takes no text,
`TcpLayerTopCloseArriveClosingGoTailAny.arrive_text_closing_any`) and the final
`owes` keep them. -/
theorem close_go_ts_rx (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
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
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore) :
    Fld.holds lwB lwE l' nm' c'
      (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]) .ts_sync := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hmiss, -, hm', hpass⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len
      ce reply c' c2 hrun hr' hm' hpass hsyn' hack' hgo
  have hAcc : isAcc = rxInWin c arv.segment := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
  -- The ACK check keeps the timestamp fields.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2now, -, h2agr, -, -, -, -, h2rec,
    h2las, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, -, -, -, -, -, -, -, -, -,
    h2tsat, h2tsb, -⟩ := hin2 hrange
  -- `heard` keeps them.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h3tsb : c3.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [hc3eq]; exact h2tsb
  have h3tsat : c3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [hc3eq]; exact h2tsat
  have h3recv : c3.recv = c.recv := by rw [hc3eq, h2recv]
  -- The ECN steps keep what `note_timestamp` left.
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold = c4.recv_cold ∧ c5.send_cold = c4.send_cold ∧ c5.now = c4.now ∧
      c5.recv = c4.recv ∧ c5.agreed = c4.agreed := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields, the clock, the receive side and the Agreed.
  have h43 : c4.send_cold = c3.send_cold ∧ c4.now = c3.now ∧ c4.recv = c3.recv ∧
      c4.agreed = c3.agreed ∧ c4.state = c3.state := by
    by_cases hA : isAcc = true
    swap
    · rw [hc4b (fun h => absurd h hA)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [h3nxt]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- The state of the ACK check's row: CLOSING, LAST-ACK, or TIME-WAIT.
  obtain ⟨-, hst2, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst
    hrfin hseg hrst hsyn hack hverd hgo hrun
  have h5st : c5.state = c2.state := by
    have e5 : c5.state = c4.state := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
        obtain rfl := TcpLayerArrive.ok_inj hm5
        rfl
      · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
          intro hA hc
          cases he : c4.agreed.ecn
          · rfl
          · exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5b hoff]
    rw [e5, h43.2.2.2.2, hc3eq]
  have h5recv : c5.recv = c.recv := by rw [h54.2.2.2.2.2.1, h43.2.2.1, h3recv]
  -- The text stage takes no text (a FIN in TIME-WAIT re-enters it).
  obtain ⟨final, hrun6, h6⟩ := TcpLayerTopCloseArriveClosingGoTailAny.arrive_text_closing_any
    (iR := iR) (iM := iM) (eR := eR) (eM := eM) c5 sg bytes (by rw [h5st]; exact hst2)
    (by rw [h5recv]; exact hrfin) (by rw [h5recv]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := TcpLayerArrive.ok_inj hrun6
  have h6 : c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold = c5.recv_cold ∧ c6.send_cold = c5.send_cold ∧ c6.now = c5.now ∧
      c6.recv = c5.recv ∧ c6.agreed = c5.agreed ∧ c6.state = c5.state := by
    rcases h6 with h | h | ⟨htw, tm, h, -⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htw.symm⟩
  have hnc6 : c6.state ≠ .Closed := by
    rw [h6.2.2.2.2.2.2.2, h5st]; rcases hst2 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, hc', -⟩ := htail hnc6
  -- The fields of `c'`, against `c` and `c4`.
  have e_rec : c'.ts_recent = c4.ts_recent := by rw [hc']; exact h6.1.trans h54.1
  have e_las : c'.last_ack_sent = c4.last_ack_sent := by
    rw [hc']; exact h6.2.1.trans h54.2.1
  have e_rc : c'.recv_cold = c4.recv_cold := by rw [hc']; exact h6.2.2.1.trans h54.2.2.1
  have e_sc : c'.send_cold = c3.send_cold := by
    rw [hc']; exact (h6.2.2.2.1.trans h54.2.2.2.1).trans h43.1
  have e_now : c'.now = c.now := by
    rw [hc']; exact ((h6.2.2.2.2.1.trans h54.2.2.2.2.1).trans h43.2.1).trans h3now
  have e_recv : c'.recv = c.recv := by rw [hc']; exact h6.2.2.2.2.2.1.trans h5recv
  have e_agr : c'.agreed = c.agreed := by
    rw [hc']; exact ((h6.2.2.2.2.2.2.1.trans h54.2.2.2.2.2.2).trans h43.2.2.2.1).trans h3agr
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [e_sc]; exact h3tsb
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [e_sc]; exact h3tsat
  -- The log.
  have hproto : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).proto =
      inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).agreed =
      inc.agreed := rfl
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  intro _ hon
  show (_ → _) ∧ _
  rw [hproto, hagr]
  have hon_c : c.agreed.stamps = .On := by rw [← e_agr]; exact hon
  have hon' : rxTsOn c = true := by simp [rxTsOn, hon_c]
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := hm.ts_sync hft hon_c
  -- The timestamp state after the arrival.
  have htsSome := env.ts_some hon'
  obtain ⟨tc, htc⟩ : ∃ tc, tsState inc.agreed inc.proto = some tc := by
    cases h0 : tsState inc.agreed inc.proto with
    | none => rw [h0] at htsSome; cases htsSome
    | some tc => exact ⟨tc, rfl⟩
  have hsync := env.ts_sync hon' tc htc
  obtain ⟨-, -, -, -, h7, h8⟩ := (hm.ts_sync hft hon_c).2.2.2.2.2.2 tc htc
  have h3on : c3.agreed.stamps = .On := by rw [h3agr]; exact hon_c
  have hts4 : ∃ tc', tsState inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = some tc' ∧
      TsSync c4 tc' ∧ c4.last_ack_sent = c.last_ack_sent ∧ c4.now = c.now := by
    by_cases hA : isAcc = true
    · -- acceptable: `note_timestamp` records as the log does
      have hin : rxInWin c arv.segment = true := by rw [← hAcc]; exact hA
      exact TcpLayerTopDataGeneralGo.tsSync_snoc_open_take inc.agreed inc.proto env.peer_syn
        env.paws hon' (x := openRx c c.now.val bts arv .process ceHon q samp)
        (by rw [env.ts_now]; exact hon') htc hsync hseg hsyn hack hrst rfl rfl rfl rfl hin hmiss rfl
        env.next_lo env.next_lim env.wnd_le
        (by
          show arv.segment.segLen ≤ 65537
          have h1 := hseg.text
          have h2 := hseg.text_le
          cases hf : arv.segment.header.flags.fin <;>
            simp only [Segment.segLen, hsyn, hf, Bool.false_eq_true, ↓reduceIte] <;> omega)
        hle h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hA h3on)
    · -- outside the window: nothing runs and nothing is recorded
      have hout : rxInWin c arv.segment = false := by rw [← hAcc]; simpa using hA
      have e4 : c4 = c3 := hc4b (fun h => absurd h hA)
      obtain ⟨tc', htc', hs'⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken inc.agreed
        inc.proto env.peer_syn env.paws hon' (x := openRx c c.now.val bts arv .process ceHon q samp)
        (by rw [env.ts_now]; exact hon') htc hsync hrst rfl rfl hout hmiss rfl
        h3rec h3las h3at h3now
      rw [e4]
      exact ⟨tc', htc', hs', h3las, h3now⟩
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ := hts4
  obtain ⟨s1, s2, s3, s4⟩ := hsync'
  simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
  refine ⟨fun _ => by rw [htc']; rfl, ?_, ?_, o4, ?_, ?_, ?_⟩
  · rw [hctsb]; exact o2
  · rw [hctsat, e_now]; exact o3
  · rw [hctsat, hctsb]; exact o5
  · intro t ht
    rw [hctsat] at ht
    exact o6 t ht
  · intro tc2 htc2
    rw [htc'] at htc2
    obtain rfl := Option.some.inj htc2
    have e4 : c'.now = c4.now := by rw [e_now, h4now]
    rw [e_rec, e_las, show c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at by rw [e_rc],
      e4, e_recv]
    refine ⟨s1, s2, s3, s4, ?_, ?_⟩
    · rw [h4las]; omega
    · rw [h4las]; exact h8

#print axioms close_go_ts_rx

/-- **`ts_sync` of the processed CLOSING or LAST-ACK row** against the record's
new last log, the arrival and its reaction: `close_go_ts_rx`, and the reaction's
entries leave `tsState` and the octets sent as they are
(`TcpLayerTopDataGeneralGoAdvRow.ts_sync_react`). -/
theorem close_go_ts_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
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
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) :=
  TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l') (nm := nm') hes
    (close_go_ts_rx lwB lwE (l := l) (l' := l') (nm := nm) (nm' := nm') (bts := bts) env hm hst
      hrfin hle hseg hrst hsyn hack hverd hgo hrun ceHon q samp m)

#print axioms close_go_ts_sync

end Ts

/-! ## The six fields together -/

section Bundle

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The RTT, retransmission and timestamp fields of the processed CLOSING or
LAST-ACK row** against the record's new last log
`procInc inc (.received x m :: (optEntry optRtt (.rtt t) ++ es2))`, `x` the
arrival's processed decision, our SYN acknowledged before the ACK (ISS <
SND.UNA), by it (SND.UNA = ISS < SEG.ACK, a CLOSING row entered from SYN-RECEIVED), or not
yet: `ts_sync` (`close_go_ts_sync`), `rto_sync` and the estimator containment
(`close_go_rto_sync`, `close_go_rto_sync_synack`, `close_go_rto_sync_syn`),
`last_send_rto` (`close_go_last_send_rto`), `retrans_timer_ge_lastSend`
(`close_go_retrans_timer`, `close_go_retrans_timer_synack`, `close_go_retrans_timer_syn`),
after an ACK of new data `retrans_sync` (`close_go_retrans_sync_adv`) and `karn_sync`
(`close_go_karn_sync_adv`), and after an ACK of nothing new `retrans_sync`
(`close_go_retrans_sync_stay`) and `karn_sync` (`close_go_karn_sync_stay`, at a
third duplicate ACK `close_go_karn_sync_third`). `hshape` is the old log's `ShapeOk` (its endpoint trace),
`hiss_max` the old row's ISS < SND.MAX. Named inputs as `goStep_adv_procRowOk` takes them
(the run's sample `w_rtt_native` / `w_rtt_stay`, `w_karn_covered`, `htime`,
the old row's containment `contained` = `RowRecovery.rto_est_sync`).
At a third duplicate ACK the reaction entries `es2` are the urgent report and
`lossSuffix` (`hes2_third`, the loss reaction `karn_sync` reads through
`close_go_karn_sync_third`). `hsnd` is the processed row's
`snd_sync`, `hfin_flight` the old row's `close_fin_flight`. -/
theorem close_go_timing_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hshape : ShapeOk (entries inc.log))
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (w_karn_covered : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hes2_third : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val →
      (ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2 = optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced) :
    Fld.ts_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.last_send_rto.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.retrans_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.karn_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  subst hx
  have hxa : (openRx c c.now.val bts arv .process ceHon q samp).arrival = arv := rfl
  have hact : (openRx c c.now.val bts arv .process ceHon q samp).d.action = .process := rfl
  have hxt : (openRx c c.now.val bts arv .process ceHon q samp).t = c.now.val := rfl
  obtain ⟨ack, _r, hlift, -, s_una, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hui_of : ¬ c.send.iss.val < c.send.una.val → c.send.una = c.send.iss := fun hsa =>
    UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
  have hstay_of : ¬ c.send.una.val < ack.val → c'.send.una = c.send.una := fun hadv => by
    rw [s_una]; simp [hadv]
  have hrto : Fld.rto_sync.holds lwB lwE l' nm' c'
        (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
          (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
            (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
          (entries (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
            (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact close_go_rto_sync lwB lwE (l := l) (l' := l') (nm := nm) (nm' := nm') (t := t)
        (m := m) env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hsa hes2 hes2_rtt
        w_rtt_native w_rtt_stay config contained
    · by_cases hadv : c.send.una.val < ack.val
      · exact close_go_rto_sync_synack lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
          hxa hgo hrun (hui_of hsa) hlift hadv hes2 hes2_rtt w_rtt_native config contained hsnd
      · exact close_go_rto_sync_syn lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo
          hrun (hui_of hsa) (hstay_of hadv) hiss_max hes2 hes2_rtt w_rtt_stay contained hsnd
  have htimer : Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
        (optEntry optRtt (Entry.rtt t) ++ es2))) := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact close_go_retrans_timer lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa
        hgo hrun hsa hes2 hes2_rtt w_rtt_stay htime hrto.1
    · by_cases hadv : c.send.una.val < ack.val
      · exact close_go_retrans_timer_synack lwB lwE env hst hrfin
          (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack
          hverd hgo hrun hlift hadv hes2 hshape htime hrto.1
      · exact close_go_retrans_timer_syn lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
          hgo hrun (hui_of hsa) (hstay_of hadv) hiss_max hes2 hes2_rtt w_rtt_stay hsnd hshape
          htime
  refine ⟨close_go_ts_sync lwB lwE env hm hst hrfin hle hseg hrst hsyn hack hverd hgo
      hrun ceHon q samp m (split_react hes2), hrto.1, close_go_last_send_rto lwB lwE hshape hes2,
    htimer, ?_, ?_, hrto.2⟩
  · by_cases hadv : c.send.una.val < ack.val
    · exact close_go_retrans_sync_adv lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
        hxa hact hxt hgo hrun hlift hadv hes2 hfin_flight hsnd
    · exact close_go_retrans_sync_stay lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa
        hact hxt hgo hrun hlift hadv hes2 hfin_flight hsnd
  · by_cases hadv : c.send.una.val < ack.val
    · exact close_go_karn_sync_adv lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo
        hrun hlift hadv hes2 htime w_rtt_native w_karn_covered
    · by_cases hthird : ack = c.send.una ∧ sg.text = 0#usize ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          c.send.iss.val < c.send.una.val
      · obtain ⟨atUna, empty, noFin, flight, guard, hiu_t⟩ := hthird
        obtain ⟨optUrg, reduced, hes⟩ := hes2_third ack hlift hadv ⟨atUna, empty, noFin, flight, guard⟩
        rw [w_rtt_stay ack hlift hadv, hes]
        exact close_go_karn_sync_third lwB lwE reduced env hst hrfin
          (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack
          hverd hgo hrun hlift hadv ⟨atUna, empty, noFin, flight, guard, hiu_t⟩
      · exact close_go_karn_sync_stay lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
          hgo hrun hlift hadv hes2 hthird

#print axioms close_go_timing_fields

end Bundle

end TcpLayerTopCloseArriveClosingGoTiming
