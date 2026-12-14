import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame.TotalWithTimer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))


open AdvanceUnaInnerInternal

/-- Advancing SND.UNA keeps the recovery point and resets the stall clock
and retransmission count when data remains outstanding. A full ACK without the
RFC 3168 hold stops the retransmission timer (arrive.rs `advance_una_inner`:
`set_retransmit(FAR)`). The SACK scoreboard is pruned below the new SND.UNA
(`advance_una_cold`: `prune_below(ack)`), or, on the hot path, kept and empty. -/
theorem advance_una_inner_keeps_recovery_point (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      row.congestion.recover = c.congestion.recover ∧
      (ack.val < c.send.max.val →
        row.retrans.retry_since = c.now ∧ row.retrans.retransmissions = 0#u8) ∧
      row.congestion.mss = c.congestion.mss ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = false →
        row.incarnation.timers.retransmit = seq.FAR) ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok row.sacked ∨
        (row.sacked = c.sacked ∧ c.sacked.len.val = 0)) := by
  obtain ⟨row, ⟨recover, mss, stall⟩, facts, _, _, _, _, _, _, _, _, stopped, pruned, _⟩ :=
    advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, recover, stall, mss, stopped, pruned⟩

theorem advance_una_inner_host_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      row.next_rtt_config = c.next_rtt_config ∧ row.orphaned = c.orphaned := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, _, _, _, _, hnrtt⟩ :=
    advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, hnrtt⟩

theorem advance_una_inner_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.incarnation.state = c.incarnation.state ∧
      TcpLayerArrive.AdvanceUnaFlightPost iR iM eR eM c c' ack ∧
      c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.incarnation.idle = c.incarnation.idle ∧ c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ c'.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ c'.incarnation.last_send = c.incarnation.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧ c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧ c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      (c'.incarnation.timers.wake.val = min c'.incarnation.timers.retransmit.val
        (min c'.incarnation.timers.ack.val (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
       c'.incarnation.timers = c.incarnation.timers) ∧
      c'.incarnation.send.iss = c.incarnation.send.iss ∧ c'.incarnation.send.una = ack ∧
      c'.incarnation.send.next = (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) ∧
      c'.incarnation.send.max = c.incarnation.send.max ∧ c'.incarnation.send.window = c.incarnation.send.window ∧
      c'.incarnation.send.wl1 = c.incarnation.send.wl1 ∧ c'.incarnation.send.wl2 = c.incarnation.send.wl2 ∧
      c'.incarnation.send.max_window = c.incarnation.send.max_window ∧ c'.incarnation.send.fin = c.incarnation.send.fin ∧
      RingWf lwB c'.send_buffer ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      c'.send_buffer.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send_buffer.len.val →
        ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer (ackedNat + k)) ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
      c'.incarnation.opened = c.incarnation.opened ∧ c'.incarnation.isn = c.incarnation.isn ∧
      c'.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.incarnation.last_heard = c.incarnation.last_heard ∧ c'.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c'.incarnation.soft_error = c.incarnation.soft_error ∧ c'.generation = c.generation ∧
      c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
      c'.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      c'.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.incarnation.challenge = c.incarnation.challenge ∧ c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.recv_cold = c.incarnation.recv_cold ∧
      c'.settings.algorithm = c.settings.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      c'.reopen.prev_max = c.reopen.prev_max ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked (ack.val + 1) c.incarnation.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧
      c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧ c'.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      c'.congestion.repair = c.congestion.repair := by
  obtain ⟨row, -, facts, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts⟩

/-- A partial ACK retains a finite retransmission timer or allocates its actual post-sample RTO. -/
theorem advance_una_inner_retransmit_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.incarnation.send.max.val → row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (row.incarnation.ecn.timer_hold = true ∧ c.incarnation.ecn.timer_hold = true ∧
          row.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) := by
  obtain ⟨row, -, facts, armed, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  have run := facts.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEcn, _⟩ := facts
  have held : row.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
    congrArg conn.EcnState.timer_hold sameEcn
  exact ⟨row, run, fun partialAck => (armed partialAck).imp_right fun rest =>
    rest.imp_right fun ⟨state, timer⟩ => ⟨held.trans state, state, timer⟩⟩

/-- Full advancing ACKs expose exact retention or their actual post-update timer allocation. -/
theorem advance_una_inner_full_ack_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = true →
        (row.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          (core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)).val ≤ row.incarnation.timers.retransmit.val) ∨
        row.incarnation.timers.retransmit = core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)) := by
  obtain ⟨row, -, facts, _, tail, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, facts.1, ?_⟩
  intro full hold
  have cold : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
    intro zero
    have hrx := hcms.2 (by simp only [coldRx, hold, Bool.or_true, Bool.true_or])
    exact hrx (congrArg UScalar.val zero)
  exact tail full cold hold

/-- A full advancing ECE ACK with the hold active retains a timer at
least as late as its actual post-sample timeout allocation. -/
theorem advance_una_inner_full_ack_ece_deadline (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps true = ok row ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = true →
        (core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)).val ≤ row.incarnation.timers.retransmit.val) := by
  obtain ⟨row, run, timer⟩ := advance_una_inner_full_ack_timer iR iM eR eM lwB lwE c ack stamps true
    hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, run, ?_⟩
  intro full hold
  have result := timer full hold
  rcases result with ⟨_, bound⟩ | allocated
  · exact bound
  · rw [allocated]

/-- An advancing ACK can keep only a previously active Karn marker beyond its edge. -/
theorem advance_una_inner_retransmit_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.incarnation.send.max.val → row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (row.incarnation.ecn.timer_hold = true ∧ c.incarnation.ecn.timer_hold = true ∧
          row.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
      row.incarnation.karn.seq = c.incarnation.karn.seq ∧ row.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (row.incarnation.karn.active = true → c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val →
        AckRttObservation iR iM eR eM c stamps ack row.incarnation.rtt hvalid) ∧
      (row.ecn.timer_hold = true → row.timers.retransmit = seq.FAR →
        (c.ecn.timer_hold = true ∧ c.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨row, -, facts, armed, full, k1, k2, k3, k4, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  have run := facts.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEcn, _⟩ := facts
  have held : row.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
    congrArg conn.EcnState.timer_hold sameEcn
  refine ⟨row, run, (fun partialAck => (armed partialAck).imp_right fun rest =>
    rest.imp_right fun ⟨state, timer⟩ => ⟨held.trans state, state, timer⟩), k1, k2, k3.mp, k4, ?_⟩
  intro hold far
  have before := held.symm.trans hold
  by_cases whole : ack = c.send.max
  · have cold : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
      intro zero
      have hrx := hcms.2 (by simp only [coldRx, before, Bool.or_true, Bool.true_or])
      exact hrx (congrArg UScalar.val zero)
    rcases full whole cold before with ⟨kept, _⟩ | allocated
    · exact Or.inl ⟨before, kept.symm.trans far⟩
    · right
      have sat := congrArg UScalar.val (allocated.symm.trans far)
      rw [core.num.U64.saturating_add_val_eq,
        TcpEffect.rtoMs_val] at sat
      have bound := Nat.min_le_right (UScalar.max .U64)
        (row.now.val + min row.rtt.rto.val seq.FAR.val)
      rw [sat] at bound
      omega
  · have partialAck : ack.val < c.send.max.val := by
      have different : ack.val ≠ c.send.max.val := fun equal => whole (UScalar.eq_of_val_eq equal)
      exact Nat.lt_of_le_of_ne (show ack.val ≤ c.send.max.val from hack_le) different
    rcases (armed partialAck).resolve_left (fun finite => finite far) with allocated | ⟨oldHold, kept⟩
    · exact Or.inr allocated
    · exact Or.inl ⟨oldHold, kept.symm.trans far⟩

/-- An advancing ACK keeps an active Karn marker it does not cover, with Timestamps off
(RFC 6298 section 3: the timed segment is not yet acknowledged, so no sample is taken). -/
theorem advance_una_inner_karn_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (c.incarnation.agreed.stamps = .Off → c.incarnation.karn.active = true →
        ack.val < c.incarnation.karn.seq.val → row.incarnation.karn.active = true) := by
  obtain ⟨row, -, facts, _, _, _, _, active, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, fun _ wasActive beyond => active.mpr ⟨wasActive, beyond⟩⟩

/-- The ACK that acknowledges our SYN (SND.UNA = ISS before it, RFC 6298 sections 2.1 to 2.5
and 5.7): `left_handshake_edge` first ends the handshake's RTT state (`begin_data`: the RTO
is 3 s when the SYN timed out, else as it was), then the ACK's RTT sample, if any, is
observed on that row `x` (`AckRttObservation`, which leaves the RTO of `x` when there is
no sample). -/
theorem advance_una_inner_syn_observation (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x stamps ack row.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, _, syn, -⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, syn⟩

/-- The retransmission clocks an advancing ACK leaves (`AdvanceUnaTimers`). -/
theorem advance_una_inner_timer_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : RowFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      AdvanceUnaTimers c row ack ece_block := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, timers, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf flightWf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, timers⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_armed

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_karn

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_karn_kept

end TcpLayerTopCloseArriveUnaSpec

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_ece_deadline

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_timer
