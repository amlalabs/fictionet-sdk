import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.Host.Rtt
import TcpLayer.Lemmas.Data.General.Go.Host.Rto
import TcpLayer.Lemmas.Data.General.Go.Host.ColdMask
import TcpLayer.Lemmas.Data.General.Go.Host.Slot
import TcpLayer.Lemmas.Data.General.Go.EarlyLast
/-! # The processed row of an advancing ACK (`TcpLayerTopDataGeneralGoAdvRow`)

The ESTABLISHED, accepted, pre-FIN slice of `GoStep` whose ACK advances:
`arrive_ack_with` lifts SEG.ACK to `ack` (`seq.lift_seq c.send.una sg.ack`)
with SND.UNA < `ack` (RFC 9293 section 3.10.7.4, fifth check: "If SND.UNA <
SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK"), and answers `Go` with the
row `c2`; the rest of `arrive_open_general_with` leaves `c'`. The record's
new last log is `procInc inc (.received x m :: es)`, with `es` the reaction
entries (`ReactEntry`: RTT samples, reports, congestion steps,
`cwndReduced`, loss detections) and `rest` their host events.

`goStep_adv_procRowOk`: `ProcRowOk` of `c'`. Proved from the translated code:

* the send side (`go_slice_ack_view`, `arrive_ack_with_sync_total_detail_spec`):
  SND.UNA is `ack`, ISS and SND.MAX kept, SYN acknowledged
  (`syn_una_iss_sync`); `send_max_le_buf` and the send rows of `slot_wf`
  (`go_slice_slot_rest`, through the actual send-buffer removal and the local
  FIN relation); `RowMatchesInc.snd_sync` (`go_snd_sync`, carried over the
  reaction's `cwndReduced` events by `sndState_cwnd`), `written_eq` and
  `send_buf_bytes` (`advancing_ack_send_fields`), `karn_sync` when the
  marker was not cleared by this ACK (`go_slice_advancing_karn_received`);
* the receive side of `slot_wf` (`go_slice_slot_wf`) and `early_above_next`;
* the row clauses the receive tail keeps (`go_slice_tail_owes_general`):
  the reset owed, the retransmission limits, the timestamp offset, the ends,
  the reports, the generation, the receive buffer, and `fin_queued_progress`,
  `fin_queued_ready`, `unsent_progress` from the final `owes`;
  `cold_mask_sound` (`go_slice_cold_mask_sound`);
* the timers: `persist_floor`, `persist_at_una`, `time_wait_only`
  (`go_slice_persist_wake`), `rtt_min_floor` and the RTO range
  (`go_slice_rto_range`), `unacked_rto_armed` and the retransmission half of
  `zwp_armed` (`go_slice_advancing_unacked_rto_armed`), and through the
  receive tail (`TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`):
  `timers_wake_eq`, `rto_floor`, the idle clauses, and the clock fields of
  `slot_wf`, from the ACK stage's row `c2`;
* `gen_mono`, `in_names`, `pair_eq`, `from_tw_clear` and the clauses that an
  ESTABLISHED row with its SYN acknowledged meets by its state;
* the ACK stage's timers on `c2`
  (`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_timers`, the
  walk through `advance_una_inner`, `take_window`, `zwp_acked`, `arm_idle` and
  `after_ack`): SND.UNA's time, the probe time and the outstanding time are
  the old row's or now, the idle deadlines are kept with idle off, the
  TIME-WAIT reopen flag is cleared, and the retransmission timer is off or at
  least now plus the RTO after this ACK's sample;
* the log fields of `RowMatchesInc` across the arrival and its reaction (the
  reaction adds only `cwndReduced` protocol events, which `peerSyn`,
  `ourSyns`, `ourFinSeq`, `phase`, `ended`, `owedReplies` and the receive
  observers ignore: `cwnd_list`, `receive_obs_cwnd`; `listening` and
  `connectionLive` ignore reaction entries): `sent_le_now`, `fin_sent_iff`,
  `no_abort_call`, `fin_called_iff`, `settings_sync`, `path_room`,
  `our_syns_ws`, `rx_ack_window_sync`, `not_ended`, `not_awaiting_rst`,
  `not_pending_abort`, `no_owed_rst`, `listening_eq`, `phase_eq`,
  `rcv_sync`, `recv_buf_bytes`, `recv_early_bytes`, `agreed_scaling_sync`,
  `rx_urgent_sync`, `rx_urgent_floor`, `state_sync`, `live_sync`,
  `agreed_sync`;
* `ts_sync`: `go_slice_ts_sync` against the arrival alone, carried over the
  reaction's `cwndReduced` events, which `tsState` and `bytesSent` ignore
  (`ts_sync_react`);
* `owed_conn_replies`: the arrival and its reaction owe no new reply, so
  `DueInv`'s clause for the old row carries over.
* `ack_timer_unacked`: `goStep_slice_ack_armed` (a running delayed-ACK timer
  means unacknowledged text; the row alone);
* `ack_deadline_armed`: `goStep_slice_ack_armed` against the arrival alone,
  carried over the reaction (`ack_armed_react`: no arrival and no send
  among the reaction's protocol events, and the call log only grows);
* the persist half of `zwp_armed`: with SND.UNA = SND.NXT and octets
  buffered, the receive tail sets `owes` (`go_slice_tail_owes_general`).

What is not proved here is named, each as its own premise:

* `w_rto_hold`: the one retransmission timer the ACK stage keeps as it was,
  the RFC 3168 section 6.1.2 hold on a full ACK without ECN-Echo. Its floor
  against the RTO after this ACK's sample does not follow from the old
  row's floor: the sample can raise the RTO past the stored deadline;
* `w_karn_covered`: the run clears an active Karn marker with timestamps
  off only when this ACK covers it (`sample_karn`). The NewReno partial-ACK
  branch of `recovery_acked` (arrive.rs, `karn.active = false` after
  `ep_partial := Seen`) clears the marker without covering it, so this
  premise does not hold there;
* `w_rtt_native`: the reaction's first entry is the run's own RTT sample
  (`ackRttSample`), none when the run takes none (`hes_split`, and
  `hes2_rtt`: no later reaction entry is a sample). With `w_karn_covered`,
  the sample `sample_karn` takes for a covered marker is that entry (the
  marker's send is a log entry, so no later than now), and `karn_sync` of
  the processed row follows (`karn_cleared_by_rtt_reaction`);
* `w_rtt_contained`: the native estimate contains the RFC 6298 estimate
  after the old log. With it, `rto_sync` and the containment after the
  receive and its reaction follow
  (`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync`; the containment
  is part of the conclusion);
* `RowMatchesInc.last_send_rto` of the old row: without a sample, the RTO
  `lastSend` gives the new SND.UNA, outstanding on a partial ACK, is at most
  the old log's `rtoAfter`. With it, `retrans_timer_ge_lastSend` follows
  (`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer`: the timer
  off, restarted at now plus the RTO after the sample, or held on a full
  ACK, where nothing is outstanding); with a sample, `lastSend`'s RTO is
  `rtoAfter` after it;
* `htime`: the old log's entries are no later than now (given by
  `goStep_adv` from the host's clock);
* `w_est_fin_unsent`: an ESTABLISHED row has not sent its FIN; no
  `RowsInv` clause says so, and `state_sync` needs it (an ACK covering a
  sent FIN would make `ourFinAcked` true on a row that stays ESTABLISHED);
* the other fields of `RowMatchesInc` (`hfields`), each named by its `Fld`:
  `no_pending_obl` (given by `TcpLayerTopDataGeneralGoAdvReact.goStep_adv`),
  `cong_sync`, `ecn_sync`, `owed_sync`, `urgent_sync`, `alive_sync`. Proved here:
  `ack_allowance_sync` (`go_slice_unack`, `ack_allowance_sync_react`),
  `sent_before` (`advancing_ack_sent_before`, carried over the reaction's
  `cwndReduced` events), `rto_sync`, `retrans_timer_ge_lastSend`, and
  `retrans_sync` (`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync`:
  on a partial ACK SND.UNA's stall clock is now, R1 is cleared, and with the
  window zero the ACK restarted the zero-window probe count);
* `pending_report_pullable` (given by `goStep_adv`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo TcpLayerTopDataGeneralGoHost
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry proto_procInc sndState_cwnd cwndOnly_proj)
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataProcBurst (optEntry)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAdvRow

/-- The records the reaction's host events name are the arrival's. -/
theorem names_react (nm : Nat) (es : List (Entry Msg)) :
    ∀ n ∈ names (es.map fun e => HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e)),
      n = nm := by
  induction es with
  | nil => intro n hn; cases hn
  | cons e es ih =>
    intro n hn
    simp only [List.map_cons, names, List.mem_cons] at hn
    rcases hn with h | h
    · exact h
    · exact ih n h

/-- `sndState` after the arrival and its reaction is `sndState` after the
arrival: the reaction adds only `cwndReduced` protocol events. -/
theorem sndState_react (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg))
    (hes : ∀ e ∈ es, ReactEntry e) :
    sndState (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto =
      sndState (procInc inc [Entry.received x m]).agreed (procInc inc [Entry.received x m]).proto := by
  change sndState inc.agreed _ = sndState inc.agreed _
  rw [proto_procInc, proto_procInc, sndState_cwnd _ _ _ (cwndOnly_proj hes)]
  simp only [proj, List.filterMap_nil, List.append_nil]

/-- The reaction (only `cwndReduced` events) keeps the peer's initial SYN. -/
theorem peerSyn_react (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg))
    (hes : ∀ e ∈ es, ReactEntry e) :
    peerSyn (procInc inc (Entry.received x m :: es)).proto =
      peerSyn (procInc inc [Entry.received x m]).proto := by
  rw [proto_procInc, proto_procInc]
  unfold peerSyn
  rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ (cwndOnly_proj hes)]
  simp only [proj, List.filterMap_nil, List.append_nil]

/-- Two sequence positions less than 2^32 apart, the first below the second,
differ as 32-bit numbers. -/
theorem ofNat32_bne {u v : Nat} (h1 : u < v) (h2 : v - u < 4294967296) :
    (UInt32.ofNat u != UInt32.ofNat v) = true := by
  rw [bne_iff_ne, ne_eq]
  intro h
  have h3 := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat'] at h3
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at h3
  omega

/-- Serial order and distance of two lifted sequence numbers less than 2^31 apart. -/
theorem ofNat32_lt_sub {u v : Nat} (h1 : u < v) (h2 : v - u < 2147483648) :
    lt32 (UInt32.ofNat u) (UInt32.ofNat v) = true ∧
      (UInt32.ofNat v - UInt32.ofNat u).toNat = v - u := by
  have hsub : (UInt32.ofNat v - UInt32.ofNat u).toNat = v - u := by
    rw [UInt32.toNat_sub]
    simp only [UInt32.toNat_ofNat']
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h32]
    have hv : v = u + (v - u) := by omega
    have hm : v % 4294967296 = (u % 4294967296 + (v - u)) % 4294967296 := by
      conv_lhs => rw [hv]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show v - u < 4294967296 by omega)]
    have hu := Nat.mod_lt u (show 0 < 4294967296 by decide)
    omega
  refine ⟨?_, hsub⟩
  rw [TcpLayerArrive.lt32_nat]
  have e := UInt32.toNat_sub (UInt32.ofNat v) (UInt32.ofNat u)
  simp only [UInt32.toNat_ofNat'] at e
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at e
  simp only [UInt32.toNat_ofNat', h32]
  have hu := Nat.mod_lt u (show 0 < 4294967296 by decide)
  have hv := Nat.mod_lt v (show 0 < 4294967296 by decide)
  have : (v % 4294967296 + 4294967296 - u % 4294967296) % 4294967296 = v - u := by
    rw [← hsub, e]; congr 1; omega
  rw [this]
  simp only [decide_eq_true_eq]
  omega

/-- A position between SND.UNA and SND.NXT, lifted, is outstanding. -/
theorem outstanding_of_nat (st : SndState) (U N yN : Nat)
    (hiss : st.iss.isSome = true) (hU : st.una = UInt32.ofNat U) (hN : st.nxt = UInt32.ofNat N)
    (h1 : U ≤ yN) (h2 : yN < N) (hspan : N - U < 4294967296) :
    outstanding st (UInt32.ofNat yN) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq, hU, hN,
    UInt32.toNat_sub]
  simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
  omega

/-- After an ACK moves SND.UNA from `U` up to `A ≤ N`, with SND.NXT at `N`, every position
still outstanding was outstanding before. -/
theorem outstanding_shrinks {st st' : SndState} {U A N : Nat}
    (hiss : st.iss.isSome = true) (hU : st.una = UInt32.ofNat U) (hN : st.nxt = UInt32.ofNat N)
    (hU' : st'.una = UInt32.ofNat A) (hN' : st'.nxt = UInt32.ofNat N)
    (hUA : U ≤ A) (hAN : A ≤ N) (hspan : N - U < 4294967296) :
    ∀ y, outstanding st' y = true → outstanding st y = true := by
  intro y hout
  by_cases hlt : A < N
  · obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat st' A N y hU' hN'
      (Nat.le_of_lt hlt) (by omega) hout
    exact outstanding_of_nat st U N yN hiss hU hN (by omega) h2 hspan
  · have hAN' : A = N := by omega
    subst hAN'
    exfalso
    unfold outstanding at hout
    rw [Bool.and_eq_true] at hout
    have h2 := hout.2
    rw [hU', hN', UInt32.sub_self] at h2
    simp [TcpLayerAcceptable.inRange32_eq] at h2

open TcpLayerTopDataGeneralGoAckObs (ReactEntry) in
/-- The reaction entries are no `SEND` calls: the urgent end offset ignores them. -/
theorem urgentEndOffset_react (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, ReactEntry e) :
    urgentEndOffset (tr ++ es) = urgentEndOffset tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : ∀ e' ∈ w, ReactEntry e' := fun e' he' => hes e' (List.mem_append_left _ he')
    rw [← List.append_assoc, ← ih hw]
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    unfold urgentEndOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩ <;> rfl

theorem flight_sub_lt {una ack max : Nat} (hadv : una < ack) (hfl : max - una ≤ 1073741826) :
    max - ack < 4294967296 := by
  omega

theorem ack_sub_lt {una ack max : Nat} (hle : ack ≤ max) (hfl : max - una ≤ 1073741826) :
    ack - una < 4294967296 := by
  omega

theorem flight_after {una ack max : Nat} (hadv : una < ack) (hfl : max - una ≤ 1073741826) :
    max - ack ≤ 1073741826 := by
  omega

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-! ## Protocol observers across the reaction's `cwndReduced` events -/

open TcpLayerTopDataGeneralGoAckObs (CwndOnly rxs_cwnd txs_cwnd) in
theorem peerSyn_cwnd (p ws : List Event) (hws : CwndOnly ws) : peerSyn (p ++ ws) = peerSyn p := by
  unfold peerSyn; rw [rxs_cwnd _ _ hws]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly rxs_cwnd txs_cwnd) in
theorem ourSyns_cwnd (p ws : List Event) (hws : CwndOnly ws) : ourSyns (p ++ ws) = ourSyns p := by
  unfold ourSyns; rw [txs_cwnd _ _ hws]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly rxs_cwnd txs_cwnd) in
theorem ourFinSeq_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    ourFinSeq (p ++ ws) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_cwnd _ _ hws]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly rxs_cwnd txs_cwnd) in
theorem crossingSyns_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    crossingSyns (p ++ ws) = crossingSyns p := by
  unfold crossingSyns; rw [ourSyns_cwnd p ws hws, rxs_cwnd _ _ hws]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly sndState_cwnd) in
theorem phase_cwnd (a : Agreed) (p ws : List Event) (hws : CwndOnly ws) :
    phase a (p ++ ws) = phase a p := by
  have hest : established a (p ++ ws) = established a p := by
    unfold established; rw [peerSyn_cwnd p ws hws, sndState_cwnd a p ws hws]
  unfold phase
  rw [hest, peerSyn_cwnd p ws hws, ourFinSeq_cwnd p ws hws, ourSyns_cwnd p ws hws]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
theorem ended_cwnd (p ws : List Event) (hws : CwndOnly ws) : ended (p ++ ws) = ended p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : CwndOnly w := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, ← ih hw]
    unfold ended
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.any_append]
    simp

open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
theorem awaitingRstClose_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    awaitingRstClose (p ++ ws) = awaitingRstClose p := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append, (List.filter_eq_nil_iff (l := ws)).mpr ?_, List.append_nil]
  intro e he
  obtain ⟨t, rfl⟩ := hws e he
  simp

open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
theorem owedReplies_cwnd (a : Agreed) (p ws : List Event) (hws : CwndOnly ws) :
    owedReplies a (p ++ ws) = owedReplies a p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : CwndOnly w := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, ← ih hw]
    unfold owedReplies
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
theorem pendingAbort_rx_cwnd (a : Agreed) (p : List Event) (x : Rx) (ws : List Event)
    (hws : CwndOnly ws) : pendingAbort a (p ++ [.received x] ++ ws) = false := by
  cases ws using List.reverseRecOn with
  | nil => rw [List.append_nil]; unfold pendingAbort; simp
  | append_singleton w e =>
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [show p ++ [Event.received x] ++ (w ++ [Event.cwndReduced t]) =
      (p ++ [Event.received x] ++ w) ++ [Event.cwndReduced t] by simp]
    unfold pendingAbort
    rw [List.getLast?_concat]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
/-- A log observer one `cwndReduced` event leaves unchanged ignores any number of them. -/
theorem cwnd_list {β : Type} (f : List Event → β)
    (hf : ∀ p t, f (p ++ [.cwndReduced t]) = f p) (p ws : List Event) (hws : CwndOnly ws) :
    f (p ++ ws) = f p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : CwndOnly w := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, hf, ih hw]

open TcpLayerTopDataProcBurstObs (cwndReduced_proto_obs) in
open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
/-- The receive-side observers `RowMatchesInc`'s receive clauses read, across
`cwndReduced` events. -/
theorem receive_obs_cwnd (a : Agreed) (p ws : List Event) (hws : CwndOnly ws) :
    receiveState a (p ++ ws) = receiveState a p ∧
    peerFinSeq a (p ++ ws) = peerFinSeq a p ∧
    rcvdData a (p ++ ws) = rcvdData a p ∧
    recvOctets a (p ++ ws) = recvOctets a p ∧
    peerOctets a (p ++ ws) = peerOctets a p ∧
    acceptedBytes a (p ++ ws) = acceptedBytes a p ∧
    rcvUpOffset a (p ++ ws) = rcvUpOffset a p ∧
    sentAcks a (p ++ ws) = sentAcks a p ∧
    peerSyns (p ++ ws) = peerSyns p ∧
    timeWait a (p ++ ws) = timeWait a p ∧
    closing a (p ++ ws) = closing a p ∧
    lastAck a (p ++ ws) = lastAck a p ∧
    ourFinAcked a (p ++ ws) = ourFinAcked a p :=
  ⟨cwnd_list (receiveState a) (fun p t => (cwndReduced_proto_obs a p t).receive_state) p ws hws,
   cwnd_list (peerFinSeq a) (fun p t => (cwndReduced_proto_obs a p t).peer_fin_seq) p ws hws,
   cwnd_list (rcvdData a) (fun p t => (cwndReduced_proto_obs a p t).received_data) p ws hws,
   cwnd_list (recvOctets a) (fun p t => (cwndReduced_proto_obs a p t).recv_octets) p ws hws,
   cwnd_list (peerOctets a) (fun p t => (cwndReduced_proto_obs a p t).peer_octets) p ws hws,
   cwnd_list (acceptedBytes a) (fun p t => (cwndReduced_proto_obs a p t).accepted_bytes) p ws hws,
   cwnd_list (rcvUpOffset a) (fun p t => (cwndReduced_proto_obs a p t).rcv_up_offset) p ws hws,
   cwnd_list (sentAcks a) (fun p t => (cwndReduced_proto_obs a p t).sent_acks) p ws hws,
   cwnd_list peerSyns (fun p t => (cwndReduced_proto_obs a p t).peer_syns) p ws hws,
   cwnd_list (timeWait a)
     (fun p t => (cwndReduced_proto_obs a p t).time_wait) p ws hws,
   cwnd_list (closing a)
     (fun p t => (cwndReduced_proto_obs a p t).closing) p ws hws,
   cwnd_list (lastAck a)
     (fun p t => (cwndReduced_proto_obs a p t).last_ack) p ws hws,
   cwnd_list (ourFinAcked a)
     (fun p t => (cwndReduced_proto_obs a p t).our_fin_acked) p ws hws⟩

open TcpLayerTopDataGeneralGoAckObs (ReactEntry burstEntry_of_react cwndOnly_proj) in
/-- `connectionLive` of an endpoint log does not change with reaction entries appended. -/
theorem connectionLive_react (a : Agreed) (tr es : List (Entry Msg)) (r : Bool)
    (hes : ∀ e ∈ es, ReactEntry e) :
    connectionLive a (tr ++ es) r = connectionLive a tr r := by
  have hws := cwndOnly_proj hes
  obtain ⟨-, -, hopen⟩ := TcpLayerTopDataGeneralGoLog.any_call_append_burst tr es
    (fun e he => burstEntry_of_react (hes e he))
  unfold connectionLive
  rw [hopen, TcpLayerTopDataRfc.proj_append, phase_cwnd _ _ _ hws, ended_cwnd _ _ hws]

open TcpLayerTopDataGeneralGoAckObs (ReactEntry burstEntry_of_react cwndOnly_proj) in
open TcpLayerTopDataGeneralGoLog (lastCall_append_burst) in
/-- `listening` of an endpoint log does not change with reaction entries appended. -/
theorem listening_react (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, ReactEntry e) :
    listening (tr ++ es) = listening tr := by
  have hws := cwndOnly_proj hes
  unfold listening
  rw [lastCall_append_burst tr es (fun e he => burstEntry_of_react (hes e he)), TcpLayerTopDataRfc.proj_append,
    ended_cwnd _ _ hws, peerSyn_cwnd _ _ hws, ourSyns_cwnd _ _ hws]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj) in
/-- `ProcRowOk.ack_deadline_armed` for the arrival alone carries to the arrival
with its reaction: the reaction adds only `cwndReduced` protocol events (no
arrival, no send) and the host events after `procEv` only extend the call log. -/
theorem ack_armed_react {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : Nat}
    {l0 l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) (hsub : ∀ e ∈ l0, e ∈ l')
    (h : ∀ idx rx, (procInc inc [.received x m]).proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed ((procInc inc [.received x m]).proto.take idx) rx = true →
      (∀ k tx, idx < k → (procInc inc [.received x m]).proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed ((procInc inc [.received x m]).proto.take idx) rx tx =
          false) →
      row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
      ((row.ack_owed = true ∧ row.owes = true) ∨
       (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow l0 nm rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clock)) ∨
       (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))) :
    ∀ idx rx, (procInc inc (.received x m :: es)).proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed ((procInc inc (.received x m :: es)).proto.take idx) rx =
        true →
      (∀ k tx, idx < k → (procInc inc (.received x m :: es)).proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed ((procInc inc (.received x m :: es)).proto.take idx) rx tx =
          false) →
      row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
      ((row.ack_owed = true ∧ row.owes = true) ∨
       (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow l' nm rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clock)) ∨
       (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)) := by
  have hws : CwndOnly (proj es) := cwndOnly_proj hes
  have hp0 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  rw [hp0] at h
  rw [proto_procInc]
  intro idx rx hidx hneed hnoack
  have hlt : idx < (inc.proto ++ [Event.received x]).length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_gt hge)] at hidx
    obtain ⟨t, ht⟩ := hws _ (List.mem_of_getElem? hidx)
    cases ht
  rw [List.getElem?_append_left hlt] at hidx
  rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneed hnoack
  have hnoack' : ∀ k tx, idx < k → (inc.proto ++ [Event.received x])[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed ((inc.proto ++ [Event.received x]).take idx) rx tx =
        false := by
    intro k tx hk hkt
    have hk' : k < (inc.proto ++ [Event.received x]).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hge)] at hkt
      cases hkt
    apply hnoack k tx hk
    rw [List.getElem?_append_left hk']; exact hkt
  obtain ⟨h1, h2, h3, h4⟩ := h idx rx hidx hneed hnoack'
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with h4 | ⟨a, b, c⟩ | h4
  · exact Or.inl h4
  · exact Or.inr (Or.inl ⟨a, b, c.imp (TcpLayerTopDataKept.ackDeferredBelow_mono hsub) id⟩)
  · exact Or.inr (Or.inr h4)

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj txs_cwnd) in
open TcpLayerTopDataProcBurstObs (cwndReduced_proto_obs) in
/-- `RowMatchesInc.ts_sync` reads the log through `tsState` and `bytesSent`,
which the reaction's `cwndReduced` events leave as they are. -/
theorem ts_sync_react {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ReactEntry e)
    (h : Fld.ts_sync.holds lwB lwE l nm row (procInc inc [.received x m])) :
    Fld.ts_sync.holds lwB lwE l' nm' row (procInc inc (.received x m :: es)) := by
  have hws := cwndOnly_proj hes
  have hp1 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hts : tsState inc.agreed (inc.proto ++ [.received x] ++ proj es) =
      tsState inc.agreed (inc.proto ++ [.received x]) :=
    cwnd_list (tsState inc.agreed)
      (fun p t => (cwndReduced_proto_obs inc.agreed p t).timestamp_state) _ _ hws
  have hbs : ∀ t, bytesSent (inc.proto ++ [.received x] ++ proj es) t =
      bytesSent (inc.proto ++ [.received x]) t := by
    intro t; unfold bytesSent; rw [txs_cwnd _ _ hws]
  have ha1 : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  have ha2 : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
  dsimp only [Fld.holds] at h ⊢
  rw [proto_procInc, ha2]
  rw [hp1, ha1] at h
  rw [hts]
  simp only [hbs]
  exact h

/-- Our FIN just below SND.MAX is within half the sequence space of an ACK past SND.UNA. -/
theorem fin_gap_small {at' ack una max : Nat} (hmx : at' + 1 = max) (hadv : una < ack)
    (hfl : max - una ≤ 1073741826) : at' - ack < 2147483648 := by
  omega

/-- **The state flags after an advancing ACK short of our FIN** (RFC 9293 section 3.10.7.4,
FIN-WAIT-1 STATE): with our FIN at `at'` in the log, the ACK `ack ≤ at'` within the window, no
peer FIN and the log not LAST-ACK, the log after `.received x` is neither TIME-WAIT, CLOSING nor
LAST-ACK and has our FIN unacknowledged. -/
theorem adv_short_of_fin_state_flags {a : Agreed} {p : List Event} {x : Rx} {at' ack : Nat}
    (hno_syn : x.seg.header.flags.syn = false)
    (hpeer_eq : peerFinSeq a (p ++ [.received x]) = peerFinSeq a p)
    (hpeer : (peerFinSeq a p).isSome = false)
    (hlast_old : lastAck a p = false)
    (hofin : ourFinSeq p = some (UInt32.ofNat at'))
    (hnew : (sndState a (p ++ [.received x])).una = UInt32.ofNat ack)
    (hle : ack ≤ at') (hd : at' - ack < 2147483648) :
    timeWait a (p ++ [.received x]) = false ∧ closing a (p ++ [.received x]) = false ∧
      lastAck a (p ++ [.received x]) = false ∧ ourFinAcked a (p ++ [.received x]) = false := by
  obtain ⟨hfin_acked, hlast, hwait, hclosing⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin a p x hno_syn hpeer_eq
  have hofa : ourFinAcked a (p ++ [.received x]) = false := by
    rw [hfin_acked, hofin, hnew]
    show lt32 (UInt32.ofNat at') (UInt32.ofNat ack) = false
    rw [TcpLayerArrive.lt32_nat]
    simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h32]
    omega
  refine ⟨?_, ?_, hlast.trans hlast_old, hofa⟩
  · rw [hwait, hpeer]; simp
  · rw [hclosing, hpeer]; simp

/-- **The state flags after an advancing ACK that covers our FIN** (RFC 9293 section 3.10.7.4,
FIN-WAIT-1 STATE: "if the FIN segment is now acknowledged, then enter FIN-WAIT-2"): with our FIN
at `at'` in the log and the ACK one past it, no peer FIN and the log not LAST-ACK, the log after
`.received x` is neither TIME-WAIT, CLOSING nor LAST-ACK and has our FIN acknowledged. -/
theorem adv_fin_acked_state_flags {a : Agreed} {p : List Event} {x : Rx} {at' ack : Nat}
    (hno_syn : x.seg.header.flags.syn = false)
    (hpeer_eq : peerFinSeq a (p ++ [.received x]) = peerFinSeq a p)
    (hpeer : (peerFinSeq a p).isSome = false)
    (hlast_old : lastAck a p = false)
    (hofin : ourFinSeq p = some (UInt32.ofNat at'))
    (hnew : (sndState a (p ++ [.received x])).una = UInt32.ofNat ack)
    (hgt : at' < ack) (hle : ack ≤ at' + 1) :
    timeWait a (p ++ [.received x]) = false ∧ closing a (p ++ [.received x]) = false ∧
      lastAck a (p ++ [.received x]) = false ∧ ourFinAcked a (p ++ [.received x]) = true := by
  obtain ⟨hfin_acked, hlast, hwait, hclosing⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin a p x hno_syn hpeer_eq
  have hofa : ourFinAcked a (p ++ [.received x]) = true := by
    rw [hfin_acked, hofin, hnew]
    show lt32 (UInt32.ofNat at') (UInt32.ofNat ack) = true
    rw [TcpLayerArrive.lt32_nat]
    simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h32]
    omega
  refine ⟨?_, ?_, hlast.trans hlast_old, hofa⟩
  · rw [hwait, hpeer]; simp
  · rw [hclosing, hpeer]; simp

/-- `urgent_sync` of the processed row of an advancing ACK, given the acknowledged stream
offset of the old log (`hold_off`: SND.UNA - ISS - 1, 0 while SND.UNA = ISS, our FIN, if
sent, not acknowledged). The run clears the urgent flag exactly when the ACK reaches SND.UP
(`advance_una_cold`), and the acknowledged stream offset grows by the octets this ACK covers,
less our SYN when this ACK is the first to cover it (`hsa`: our SYN acknowledged before, or
SND.UNA = ISS and the log with the receive appended has it acknowledged); the reaction
entries are no `SEND` calls and only `cwndReduced` protocol events. -/
theorem advancing_ack_urgent_sync_of_offset {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {ack : U64}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state)
    (hold_off : ackedStreamOffset inc.agreed inc.proto = c.send.una.val - (c.send.iss.val + 1))
    (huna_le : c.send.una.val ≤ c.send.max.val)
    (hdiff : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hsa : c.send.iss.val < c.send.una.val ∨
      (c.send.una = c.send.iss ∧
        (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true))
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (k_iss : c'.send.iss = c.send.iss)
    (k_urg : c'.send_cold.urgent = c.send_cold.urgent)
    (k_uact : c'.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active)) :
    Fld.urgent_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hile : c.send.iss.val ≤ c.send.una.val := by
    rcases hsa with h | ⟨h, -⟩
    · omega
    · have := congrArg UScalar.val h; omega
  have hss := hm.snd_sync hft (by omega)
  have hgap : ack.val - c.send.una.val < 2147483648 := by omega
  obtain ⟨hlt32, hdelta⟩ := ofNat32_lt_sub (u := c.send.una.val) (v := ack.val) hadv hgap
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hcw : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
      ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
    cwnd_list (fun p => ackedStreamOffset inc.agreed p)
      (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced
        inc.agreed p t) _ _ hws
  have hrx := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed
    inc.proto x
  -- The octets this ACK covers, less our SYN when it is the first ACK of it.
  have hstep_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
      ack.val - c.send.iss.val - 1 := by
    rcases hsa with hsa | ⟨hui, hsa'⟩
    · simp only [hss.1, hss.2.1, hss.2.2.2.1, hnew, Option.isSome_some, hlt32, Bool.and_true,
        ↓reduceIte, hdelta, decide_eq_true hsa, Bool.not_true, Bool.false_and] at hrx
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hrx
      rw [hrx, hold_off]
      omega
    · have hiu : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
      have hnsa : ¬ c.send.iss.val < c.send.una.val := by omega
      simp only [hss.1, hss.2.1, hss.2.2.2.1, hnew, Option.isSome_some, hlt32, Bool.and_true,
        ↓reduceIte, hdelta, decide_eq_false hnsa, hsa', Bool.not_false] at hrx
      rw [hrx, hold_off]
      omega
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hnew_off : ackedStreamOffset (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = ack.val - c.send.iss.val - 1 := by
    rw [hproto]
    change ackedStreamOffset inc.agreed _ = _
    rw [hcw, hstep_off]
  have hurgE : urgentEndOffset (entries (procInc inc (Entry.received x m :: es)).log) =
      urgentEndOffset (entries inc.log) := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    rw [show entries inc.log ++ Entry.received x m :: es = entries inc.log ++ [Entry.received x m] ++ es
      by simp]
    rw [urgentEndOffset_react _ es hes, TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
  have hold := hm.urgent_sync hft
  dsimp only [Fld.holds]
  intro _
  rw [hurgE, k_urg, k_uact, hnew_off, k_iss]
  revert hold
  cases urgentEndOffset (entries inc.log) with
  | none =>
    intro hold
    simp only at hold ⊢
    simp [hold]
  | some off =>
    intro hold
    simp only at hold ⊢
    obtain ⟨hu, hiff⟩ := hold
    rw [hold_off] at hiff
    by_cases hge : ack >= c.send_cold.urgent
    · have hgev : c.send_cold.urgent.val ≤ ack.val := hge
      cases hua : c.send_cold.urgent_active
      · rw [hua] at hiff
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_lt] at hiff ⊢
        exact ⟨False.elim, by omega⟩
      · have hu' := hu hua
        simp only [Bool.true_and, hge, decide_true, ↓reduceIte, Bool.false_eq_true, false_iff,
          Nat.not_lt]
        exact ⟨False.elim, by omega⟩
    · have hltv : ack.val < c.send_cold.urgent.val := by
        have : ¬ (c.send_cold.urgent.val ≤ ack.val) := hge
        omega
      cases hua : c.send_cold.urgent_active
      · rw [hua] at hiff
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_lt] at hiff ⊢
        exact ⟨False.elim, by omega⟩
      · have hu' := hu hua
        rw [hua] at hiff
        simp only [Bool.true_and, hge, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
          at hiff ⊢
        exact ⟨fun _ => hu', by omega⟩

/-- `urgent_sync` of the processed row of an advancing ACK. The run clears the urgent flag
exactly when the ACK reaches SND.UP (`advance_una_cold`), and the acknowledged stream offset,
SND.UNA - ISS - 1 before (`TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`), grows by the
octets this ACK covers; the reaction entries are no `SEND` calls and only `cwndReduced`
protocol events. -/
theorem advancing_ack_urgent_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {ack : U64}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state)
    (hfin : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hiss_le : c.send.iss.val ≤ c.send.una.val)
    (huna_le : c.send.una.val ≤ c.send.max.val)
    (hdiff : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hmax_buf : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      match c.send.fin with
      | conn.Fin.Sent at' => if c.send.una.val ≤ at'.val then 1 else 0
      | _ => 0)
    (hsa : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (k_iss : c'.send.iss = c.send.iss)
    (k_urg : c'.send_cold.urgent = c.send_cold.urgent)
    (k_uact : c'.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active)) :
    Fld.urgent_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hmax_buf' : c.send.max.val ≤ textStart c + c.send_buffer.len.val := by
    rcases hfin with hf | hf <;> rw [hf] at hmax_buf <;> simpa using hmax_buf
  have hold_off := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE
    htr hm hft hfin hiss_le huna_le hdiff hmax_buf'
  have hts : textStart c = c.send.una.val := by unfold textStart; omega
  rw [hts] at hold_off
  exact advancing_ack_urgent_sync_of_offset hm hft hold_off huna_le hdiff (Or.inl hsa) hadv hack_le
    hnew
    hes k_iss k_urg k_uact


open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
/-- `RowMatchesInc.ack_allowance_sync` of the row `c'` a processed arrival left
from `c`, for the record's new protocol log with the arrival's `.received` and
`cwndReduced` events appended: those events leave the ACK allowance as the
`.received` alone does (`same_ack_ack_allowance_sync`). -/
theorem ack_allowance_sync_react {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {ws : List Event}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hnss : c.state ≠ .SynSent) (hws : CwndOnly ws)
    (hproto : inc'.proto = inc.proto ++ [.received x] ++ ws) (hagreed : inc'.agreed = inc.agreed)
    (hact : x.d.action = .process)
    (hunack : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1) :
    Fld.ack_allowance_sync.holds lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨old1, old2, -⟩ := hm.ack_allowance_sync hft hnss
  have hcw : ackAllowance inc.agreed (inc.proto ++ [.received x] ++ ws) =
      ackAllowance inc.agreed (inc.proto ++ [.received x]) :=
    cwnd_list (ackAllowance inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.ackAllowance_and_keepAlives_snoc_cwndReduced
        inc.agreed p t).1) _ ws hws
  rw [hproto, hagreed, hcw, (TcpLayerTopDataProcBurstObs.ackAllowance_and_keepAlives_snoc_received
    inc.agreed inc.proto x hact).1]
  cases hz : (ackAllowance inc.agreed inc.proto).2
  · rw [hz] at old2
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, (fun h => by simp at h), (fun _ => Or.inl (by omega))⟩
  · have zero := old2 hz
    simp only [↓reduceIte]
    have zv : (0#u8).val = 0 := rfl
    rw [zero, zv] at hunack
    exact ⟨hunack, (fun h => by simp at h), (fun _ => Or.inl (by omega))⟩

#print axioms ack_allowance_sync_react

/-- The row parts an advancing ACK on an ESTABLISHED row may change (`goStep_adv_procRowOk`):
every part but the state, the ends, the clock, the Agreed, ISS, SND.MAX, the send FIN, the
idle switch, the user settings and the repair flag. -/
def advRowChanged : List TcpLayerTopFrame.Part :=
  [.bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext, .sendWindow,
    .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs, .recvFin, .recvBuffer,
    .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs, .recvColdFin, .sendColdTs,
    .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed,
    .retransState, .congestion, .cubic, .timersAck, .timersRetransmit, .probesUnanswered, .lastHeard,
    .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn,
    .settingsRead, .crossing, .resend, .recvColdLast]

/-- **The fields an ACK of our SYN reads off the log it establishes** (`IssAdv`: the FIN-WAIT-1
row a CLOSE in SYN-RECEIVED left, SND.UNA = ISS < SEG.ACK; RFC 9293 section 3.10.7.4,
FIN-WAIT-1 does the ESTABLISHED processing and the ACK synchronizes our side). The old log is
not established, so the processed row's send-sequence, RTT, retransmission and urgent fields
come from the SYN-RECEIVED facts (`go_snd_sync_syn`, `establishing_ack_rto_sync`), which this
module cannot import; `goStep_adv_procRowOk` takes them from its caller. -/
structure IssAdvRow {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l' : List (CallsEv Msg)) (nm' : Nat) (c c' : conn.Conn B E) (inc inc' : Inc Msg) (x : Rx) :
    Prop where
  est_after : established inc.agreed (inc.proto ++ [.received x]) = true
  rto_range : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000
  snd : Fld.snd_sync.holds lwB lwE l' nm' c' inc'
  rto : Fld.rto_sync.holds lwB lwE l' nm' c' inc'
  retrans_timer : Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c' inc'
  last_send : Fld.last_send_rto.holds lwB lwE l' nm' c' inc'
  contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate

/-- The groups of log observers an advancing ACK keeps: the record names and the bytes sent
(an arrival and its reactions send nothing). -/
def advRowKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

theorem goStep_adv_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    {rest : List (CallsEv Msg)}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hHoldClock : EcnHoldClock c s.clock)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    -- the ACK `arrive_ack_with` selects advances SND.UNA
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (m : RecvMore)
    -- the record's new last log: the arrival and its reaction
    (hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hinc' : inc' = procInc inc (Entry.received x m :: es))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (hrest : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e))
    -- the RFC 3168 hold timer a full ACK without ECN-Echo keeps (`AdvanceUnaTimers`), against
    -- the RTO after this ACK's sample
    (w_rto_hold : ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val)
    -- the run clears an active Karn marker with timestamps off only when this ACK covers it
    -- (RFC 6298 section 3: `sample_karn`)
    (w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    -- the reaction's first entry is the run's own RTT sample (`ackRttSample`: the echoed
    -- timestamp, or Karn's timed segment), none when the run takes none; no later reaction
    -- entry is a sample
    (optRtt : Option Nat) (es2 : List (Entry Msg))
    (hes_split : es = optEntry optRtt (Entry.rtt c.now.val) ++ es2)
    (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    -- the old log's entries are no later than the row's clock
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    -- the native estimate contains the RFC 6298 estimate after the old log
    (w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the other fields of the processed row's match
    (hfields : ∀ f : Fld, f ≠ .snd_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
      f ≠ .receive_mss_ok → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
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
      f ≠ .ack_allowance_sync → f ≠ .sent_before → f ≠ .rto_sync →
      f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
      f ≠ .last_send_rto → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    -- the other clauses of `ProcRowOk`
    (h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig
        inc'.agreed (entries inc'.log) inc'.start.isReopened →
      c'.reports.pending = true ∧ s'.reports_owed = true)
    -- the host clock after the call
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- at SND.UNA = ISS, the fields the ACK of our SYN reads off the log it establishes
    (hissRow : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
      IssAdvRow (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c c' inc inc' x) :
    ProcRowOk mem laws config key s' l' at_ c' inc' ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_us := (hwf.connected hft).una_since
  have o_os := (hwf.connected hft).outstanding_since
  have o_lh := (hwf.connected hft).last_heard
  have o_fin := (hwf.connected hft).fin_sent
  have hroom := (hwf.connected hft).window_storage
  have o_ps := (hwf.connected hft).probe_since
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have o_kam := hwf.keep_alive_ms_ok
  have o_utm := hwf.user_timeout_ms_ok
  have o_iff := hwf.idle_off_iff
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest.1 with he | he <;> rw [he] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  -- SND.UNA is past the ISS unless this is the ACK of our SYN (`IssAdv`): an ESTABLISHED row
  -- has its SYN acknowledged.
  have hsa_of : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg → c.send.iss.val < c.send.una.val := by
    intro hni
    have hkiss := hest.textIss_of hni
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
    exact (hkiss.not_una_iss (fun he => by rcases hne heq with h | h | h | h <;> rw [he] at h <;> cases h) heq).elim
  have hshift_of := fun (hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg) =>
    TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hest.takesText.openEnvState
      (by rw [hcs_nm]; simp) hmatch0 (hsa_of hni) env.una_le_max
  -- The ACK stage: SND.UNA becomes `ack`, the rest of the send side's sequence
  -- numbers and the idle settings as they were.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, htwk, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, a_iss, a_una, a_max, -, -, -, a_now, -, -, -, -, -, a_idle,
    -, -, -, -, -, -, -, -, -, a_kam, a_utm, a_lh, a_kaf, -, -, -, -, -, -, -, -, -, -, -, -, -, a_urg,
    -, -, -, -, -, -, -, -, a_fa⟩ := hin2 hrange
  have a_after := TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack)
    hest.takesText a_fa
  have a_kao : c2.keep_alive_owed = c.keep_alive_owed := a_after.2.2.2.2.2.2
  have a_sfin : c2.send.fin = c.send.fin := a_after.2.2.2.2.2.1
  have a_una' : c2.send.una = ack := by rw [a_una]; simp [hadv]
  -- The ACK stage's timers (`accept_ack` through `advance_una_inner`, `take_window`,
  -- `zwp_acked`, `arm_idle`, `after_ack`).
  obtain ⟨⟨a_us, a_ps, a_os, a_rt, a_part, a_uact⟩, w_idle_off, w_from_tw, w_probe⟩ :=
    (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv (bufLaw laws) (runsLaw laws) env hgo
      ⟨hest.1, hest.kept⟩ hlift hrange
      (fun he => hsa_of (TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established he))).2.2.1 hadv
  have w_una_since : c2.retrans.una_since.val ≤ c.now.val := by
    rcases a_us with h | h <;> rw [show c2.retrans.una_since = _ from congrArg Prod.fst h]
    exact o_us
  have w_probe_since : c2.retrans.probe_since = seq.FAR ∨
      c2.retrans.probe_since.val ≤ c.now.val := by
    rcases a_ps with h | h <;> rw [h]
    · exact o_ps
    · exact Or.inl rfl
  have w_outstanding : c2.outstanding_since.val ≤ c.now.val := by
    change c2.incarnation.outstanding_since.val ≤ c.now.val
    rcases a_os with h | h
    · rw [h]; exact o_os
    · rw [h]
  -- The receive tail.
  obtain ⟨t_rt, -, -, t_wake, t_send, t_now, t_st, t_rtt, t_cfg, t_retrans, t_os, t_reopen,
    t_idle, t_kam, t_utm, -, t_cold, -, -, -, storageFrame, t_off, t_on, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have t_stA : c'.state = TcpLayerTopDataGeneralGoTakesText.ackedState c ack :=
    t_st.trans (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest.takesText hgo hlift)
  have ht' : TcpLayerTopDataGeneralGoTakesText.TakesText c'.state := by
    rw [t_stA]; exact TcpLayerTopDataGeneralGoTakesText.takesText_ackedState hest.takesText
  have hft' : HasFourTuple c'.state := ht'.hasFourTuple
  have k_now : c'.now = c.now := t_now.trans a_now
  have k_una : c'.send.una = ack := by rw [t_send]; exact a_una'
  have k_iss : c'.send.iss = c.send.iss := by rw [t_send]; exact a_iss
  have k_max : c'.send.max = c.send.max := by rw [t_send]; exact a_max
  have k_idle : c'.idle = c.idle := t_idle.trans a_idle
  have k_kam : c'.keep_alive_ms = c.keep_alive_ms := t_kam.trans a_kam
  have k_utm : c'.user_timeout_ms = c.user_timeout_ms := t_utm.trans a_utm
  -- The row clauses the receive tail keeps, and the final `owes`.
  obtain ⟨hready, -, t_agr, t_reset, t_r2, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_finq, t_len, t_un, t_nm, t_has, t_window, t_settings, t_rcv, t_buf, t_early, t_est0⟩ :=
    go_slice_tail_owes_general (config := config) (key := key) hRows hslot hmatch0 env hrecv hseg
      hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry history
      hfin hverd hce_back hbytes hdata samp hsamp
  have hiss_max0 : c.send.iss.val < c.send.max.val := by
    have := env.iss_le_una; have := hrange.2; omega
  have hid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId
    rw [t_gen]
  -- The send side of `slot_wf`, the RTO range, persist and TIME-WAIT.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes
  have rtoRange : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).rto_range
    exact go_slice_rto_range (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun
      hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes (hsa_of hia)
      (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
  have w_rto : c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
    intro finite
    rcases a_rt with far | deadline | ⟨full, -, hold, kept⟩
    · exact absurd far finite
    · refine ⟨c.now.val, Nat.le_refl _, ?_⟩
      change _ ≤ c2.incarnation.timers.retransmit.val
      have lo : 1000 ≤ c2.rtt.rto.val := by rw [← t_rtt]; exact rtoRange.1
      rw [core.num.U64.saturating_add_val_eq,
        TcpLayerTopDataGeneralGo.connRtoU64_val_far] at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax] at deadline
      rw [hfar] at deadline ⊢
      omega
    · exact w_rto_hold full hold kept finite
  obtain ⟨persist, persistWake, timeWait, farFlag, -, -, configEq⟩ :=
    go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun
      hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes s.clock (hNB.persist_at_una at_ c inc hact)
  have frame := go_slice_ack_view (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
    hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun
    hest hrfin hgeometry hfin hverd hbytes
  -- The receive side of `slot_wf`, given the processed row's match.
  obtain ⟨h_no_recv_fin, h_early_above, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  -- `RowMatchesInc` of the processed row.
  have hact_x : x.d.action = .process := by rw [hx]; rfl
  have harr_x : x.arrival = arv := by rw [hx]; rfl
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).snd
    have hsa := hsa_of hia
    have hshift := hshift_of hia
    dsimp only [Fld.holds]
    intro hft' hlt
    have h := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x) (bufLaw laws)
      (runsLaw laws) env hmatch0 hest.takesText hsa hshift hseg hsyn hack harr_x hact_x hgo t_send hft' hlt
    rw [hinc', sndState_react inc x m es hes, peerSyn_react inc x m es hes]
    exact h
  -- SND.UNA and SND.NXT after the arrival, read off the processed row's `snd_sync`
  obtain ⟨hUnaX, hNxtX⟩ : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val ∧
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val := by
    have h := hsnd hft' (by rw [k_iss, k_max]; exact hiss_max0)
    rw [hinc', sndState_react inc x m es hes, k_una, k_max,
      show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
        rw [proto_procInc inc x m []]; exact List.append_nil _] at h
    exact ⟨h.2.1, h.2.2.1⟩
  have hsend_fields := TcpLayerTopDataGeneralGoHost.advancing_ack_send_fields (l' := l')
    (nm' := slotRecordId at_ c') (x := x) (m := m) (bufLaw laws) (runsLaw laws) env hmatch0 hest
    hgo hlift hadv frame hes (hRows.send_max_le_buf at_ c hslot hft) o_fin
  -- `sent_before` (`advancing_ack_sent_before`, over the reaction's `cwndReduced` events).
  have hsb : Fld.sent_before.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have h := advancing_ack_sent_before (l' := l') (nm' := slotRecordId at_ c') (x := x) (m := m)
      (bufLaw laws) (runsLaw laws) htr env hmatch0 hest hUnaX hgo hlift hadv frame o_fin (fun hui => by
        have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq hui
        have hfw : c.state = .FinWait1 := by
          rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 heq with h0 | h0 | h0 | h0 <;>
            rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> first | exact h1 | cases h0
        have h0 := congrArg UScalar.val (hmatch0.syn_unacked_no_text hft heq hfw)
        rw [h0]; rfl)
    dsimp only [Fld.holds] at h ⊢
    intro hft' y hlo hhi
    have h1 := h hft' y hlo hhi
    have hws0 := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
        sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
      cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
        (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).sent_before (UInt32.ofNat y)) _ _ hws0
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    have hp2 : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
      rw [hinc', proto_procInc]
    have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
    rw [hp1, ha1] at h1
    rw [hp2, show inc'.agreed = inc.agreed by rw [hinc']; rfl, hcw]
    exact h1
  -- A Karn marker the run clears is covered by this ACK, and its sample is in the reaction.
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have w_karn_sample : c'.agreed.stamps = .Off → c'.karn.active = false →
      c.karn.active = true → ∃ (j t delay : Nat), es[j]? = some (Entry.rtt t delay) := by
    intro hoff hcl hact_k
    have hcov := w_karn_covered hoff hcl hact_k
    have hoffc : c.agreed.stamps = .Off := by rw [← t_agr]; exact hoff
    obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hmatch0.karn_sync hft).1 hact_k
    have hsent : c.karn.sent_at.val ≤ c.now.val := by
      rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
    have hsome := w_rtt_native tv htv
    simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hact_k, hcov, hsent, and_self,
      ↓reduceIte, Option.map_some] at hsome
    rw [hes_split, hsome]
    exact ⟨0, c.now.val, _, rfl⟩
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · obtain ⟨j, t, delay, sample⟩ := w_karn_sample hcl.1 hcl.2.1 hcl.2.2
      rw [hinc']
      exact karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws) hcl.2.1 hes sample
    · have h := go_slice_advancing_karn_received (l' := l') (x := x) (m := m) (es := es)
        (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
        hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hlift hadv
        (fun h1 h2 => by
          cases h3 : c.karn.active
          · rfl
          · exact absurd ⟨h1, h2, h3⟩ hcl) hes
      rw [hinc', hid]
      exact h
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    have h1 := congrArg UScalar.val he
    have hun : c'.send.una.val = ack.val := congrArg UScalar.val k_una
    have his : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val k_iss
    have := env.iss_le_una
    omega
  -- The log observers after the arrival and its reaction.
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    rw [hinc', proto_procInc]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] ++ es := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]; simp
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rcases hest.1 with he | he <;> rw [he]
  obtain ⟨-, -, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  -- accepted, the owed replies are kept; outside the window an ACK is owed
  -- (`ended_and_owed_snoc_process_outside`) and the row owes it
  obtain ⟨hended, hawaiting, howedRst, howed⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      (∀ o, TcpProtoSpec.Reply.rst o ∉
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x])) ∧
      (rxInWin c arv.segment = true →
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x]) =
          TcpProtoSpec.owedReplies inc.agreed inc.proto) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact_x (by rw [hx]; exact hacc) hphase hmatch0.not_ended
      exact ⟨a1, a2, by rw [a4]; exact hmatch0.no_owed_rst, fun _ => a4⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact_x (by rw [hx]; exact hout) hphase hmatch0.not_ended
      refine ⟨a1, a2, fun o ho => ?_, fun h0 => by rw [rxInWin_of_outside hout] at h0; cases h0⟩
      rw [a4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · simp at ho
  obtain ⟨-, o_ours, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  have k_sfin : c'.send.fin = c.send.fin := by rw [t_send]; exact a_sfin
  have hSettings := t_settings
  simp only [receiveSettings, Prod.mk.injEq] at hSettings
  obtain ⟨hNagle, hCubic, hR2, hUserTimeout, hKeepAlive, hReports, hTos, hHop, hOpened⟩ :=
    hSettings
  obtain ⟨g_settings, g_abort, g_closecall, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoLog.go_log (row' := c') (es := Entry.received x m :: es) hmatch0
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e h))
      hft hft' (by rcases ht' with e | e | e <;> rw [e] <;> intro hh <;> cases hh) (by rcases ht' with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
      hNagle hCubic hR2 hUserTimeout hKeepAlive hReports hTos hHop hOpened
      (by rw [t_agr]) k_sfin
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, o_up, o_sa, o_pss, o_tw, o_cl, o_la, o_ofa⟩ :=
    receive_obs_cwnd inc.agreed (inc.proto ++ [.received x]) (proj es) hws
  have hnss : c.state ≠ .SynSent := hest.ne_synSent
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he))
  have t_est' : established inc.agreed (inc.proto ++ [.received x]) = true := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).est_after
    rw [hx]; exact t_est0 (hest.textIss_of hia)
  -- RCV.UP and the urgent signal of the processed row against the log after the arrival
  -- (`go_slice_text_urgent`, with or without URG); the reaction entries keep the urgent offset.
  have urgentAfter :
      TcpLayerTopDataGeneralGoTextSpec.RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) := by
    obtain ⟨_, _, _, stage, _, textFacts, tailIn, tailOut⟩ :=
      goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
        hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
    obtain ⟨-, -, -, -, hur, hlo, hsignal⟩ :=
      go_slice_text_urgent (bufLaw laws) (runsLaw laws) (c' := c') (x := x) env hmatch0 hest.takesText hrfin
        stage textFacts.2.2.2.2.2.2.1 (by subst hx; exact hseg) (by subst hx; exact hurgp) hact_x
        (TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest.takesText env.peer_syn x) (by subst hx; rfl)
        (fun _ => tail_any_frame tailIn tailOut)
    exact ⟨hur, hlo, hsignal⟩
  have urgentObserver : rcvUpOffset inc'.agreed inc'.proto =
      rcvUpOffset inc.agreed (inc.proto ++ [.received x]) := by
    rw [hagreed, hproto, o_up]
  have hph1 : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized := by
    unfold phase; simp [t_est']
  have hest_old_of : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg → established inc.agreed inc.proto = true := by
    intro hni
    have hsa := hsa_of hni
    have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, hs, decide_eq_true hsa]
    rfl
  -- The delayed-ACK clauses of the arrival alone (`goStep_slice_ack_armed`).
  have hArm := TcpLayerTopDataGeneralGo.goStep_slice_ack_armed (s' := s') hRows hDue hslot hcs_nm
    hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    history
    hfin hverd hce_back hbytes hdata samp hsamp m
  -- `rto_sync` and the estimator containment (the run's sample against `rtoAfter`), and
  -- `retrans_timer_ge_lastSend` (the timer off, restarted at now plus the RTO, or held on a
  -- full ACK).
  have hes2 : ∀ e ∈ es2, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := fun e he =>
    hes e (by rw [hes_split]; exact List.mem_append_right _ he)
  have hrto_pair : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        inc' ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact ⟨(hissRow hia).rto, (hissRow hia).contained⟩
    have hobs := go_slice_advancing_rtt_observation (bufLaw laws) (runsLaw laws) env hmatch0
      hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin
      hverd hbytes hlift hadv (hsa_of hia)
    have hrto := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync (l' := l')
      (nm' := slotRecordId at_ c') (m := m) (t := c.now.val) hmatch0 hft (hest_old_of hia) t_est' hes2
      hes2_rtt hobs htv (w_rtt_native tv htv) (hNB.rtt_min_floor at_ c hslot).2 w_rtt_contained
    rw [hinc', hes_split]; exact hrto
  have hss_old := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hmatch0 hft hiss_max0
  have hrto_field : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      inc' := hrto_pair.1
  have hretrans : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).retrans_timer
    have hest_old := hest_old_of hia
    rw [hinc', hes_split]
    refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer (now := c.now)
      hest_old t_est' hes2 hes2_rtt htime ?_ ?_ ?_
    · have h := hrto_pair.1
      rw [hinc', hes_split] at h
      dsimp only [Fld.holds] at h
      exact (h (ht'.hasFourTuple)).1
    · intro _ hlt t0 r0 hls
      rw [k_una] at hls
      rw [k_una, k_max] at hlt
      exact hmatch0.last_send_rto hft hest_old _ t0 r0
        (outstanding_of_nat _ c.send.una.val c.send.max.val ack.val (by rw [hss_old.1]; rfl)
          hss_old.2.1 hss_old.2.2 (Nat.le_of_lt hadv) hlt
          (Nat.lt_of_le_of_lt env.flight_le (by norm_num))) hls
    · rcases a_rt with far | deadline | ⟨full, -, -, -⟩
      · left; rw [t_rt]; exact far
      · right; left
        rw [t_rt, show TcpLayerTopCloseSpec.connRtoU64 c' = TcpLayerTopCloseSpec.connRtoU64 c2 by
          unfold TcpLayerTopCloseSpec.connRtoU64; rw [t_rtt]]
        exact deadline
      · right; right; rw [k_una, k_max, full]
  -- `last_send_rto`: the positions outstanding after the ACK were outstanding before.
  have hlast_send_rto : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissRow hia).last_send
    have hest_old := hest_old_of hia
    have hn := hsnd hft' (by rw [k_iss, k_max]; exact hiss_max0)
    have hnu := hn.2.1
    have hnn := hn.2.2.1
    rw [k_una] at hnu
    rw [k_max] at hnn
    rw [hinc', hes_split] at hnu hnn ⊢
    refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hest_old t_est' hes2
      hes2_rtt (hmatch0.last_send_rto hft hest_old) ?_
    exact outstanding_shrinks (by rw [hss_old.1]; rfl) hss_old.2.1 hss_old.2.2 hnu hnn
      (Nat.le_of_lt hadv) hrange.2 (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
  -- `retrans_sync`: on a partial ACK the run restarts SND.UNA's stall clock, clears R1,
  -- and with the window zero the probe clock (`AckAdvancingTimers`).
  have hretrans_sync : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hpart : ack.val < c.send.max.val
    · obtain ⟨clocks, p_r1, p_os⟩ := a_part hpart
      have p_us : c2.retrans.una_since = c.now := congrArg Prod.fst clocks
      have hold := (hmatch0.snd_sync hft hiss_max0).2.1
      have hsnd' : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
          (procInc inc (Entry.received x m :: es)) := by
        have h := hsnd
        rw [hinc'] at h
        exact h
      have hnew := (hsnd' hft' (by rw [k_iss, k_max]; exact hiss_max0)).2.1
      rw [sndState_react inc x m es hes, k_una,
        show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
          rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
      have hnew' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := hnew
      have hmoved : ((sndState inc.agreed inc.proto).una !=
          (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
        rw [hold, hnew']
        exact ofNat32_bne hadv (ack_sub_lt hrange.2 env.flight_le)
      have r_iss : c'.send.iss.val < c'.send.una.val := by
        rw [k_iss, k_una]; have := env.iss_le_una; omega
      have r_flight : c'.send.max.val - c'.send.una.val ≤ 1073741826 := by
        rw [k_una, k_max]; exact flight_after hadv env.flight_le
      have r_tw : c'.state ≠ .TimeWait := ht'.ne_timeWait
      have r_ack : x.seg.header.flags.ack = true := by rw [hx]; exact hack
      have r_since : c'.retrans.una_since.val = x.t := by rw [t_retrans, p_us, hx]; rfl
      have r_r1 : c'.retrans.r1_advised = false := by rw [t_retrans]; exact p_r1
      have r_os : c'.idle = .On → c'.outstanding_since = c'.retrans.una_since := by
        intro hon
        rw [t_os, t_retrans, p_us]
        exact p_os (k_idle.symm.trans hon)
      have r_probe : c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR := by
        intro hw
        rw [t_retrans]
        exact w_probe (by rw [← t_send]; exact hw)
      have h := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd' hmoved r_iss
        r_flight r_tw r_ack hact_x r_since r_r1 r_os r_probe
      rw [hinc']
      exact h
    · intro _ hlt
      rw [k_una, k_max] at hlt
      exact absurd hlt hpart
  -- `urgent_sync`: the urgent flag is cleared exactly when the ACK reaches SND.UP, and the
  -- acknowledged stream offset grows by the octets this ACK covers.
  have hurgent_sync : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hsnd'' : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: es)) := by
      have h := hsnd
      rw [hinc'] at h
      exact h
    have hsnd1 := hsnd'' hft' (by rw [k_iss, k_max]; exact hiss_max0)
    have hnew := hsnd1.2.1
    rw [sndState_react inc x m es hes, k_una,
      show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
        rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
    rw [hinc']
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · -- the ACK of our SYN (RFC 9293 section 3.7.5): nothing of the stream was acknowledged
      -- before (`ackedStreamOffset_zero_of_synAcked_false`), our FIN in flight or not
      have hui := hia.2.1
      have hss0 := hmatch0.snd_sync hft hiss_max0
      have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
        rw [hss0.2.2.2.1, hui]; exact decide_eq_false (Nat.lt_irrefl _)
      have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
        htr.1 htr.events_ok hsa0
      have hold_off : ackedStreamOffset inc.agreed inc.proto =
          c.send.una.val - (c.send.iss.val + 1) := by
        change ackedStreamOffset inc.agreed inc.proto = 0 at h0
        rw [h0]
        have := congrArg UScalar.val hui
        omega
      have hsaNew : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        have h1 := hsnd1.2.2.2.1
        rw [sndState_react inc x m es hes, k_una, k_iss,
          show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
            rw [proto_procInc inc x m []]; exact List.append_nil _] at h1
        exact h1.trans (decide_eq_true (by have := env.iss_le_una; omega))
      exact advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off env.una_le_max env.flight_le
        (Or.inr ⟨hui, hsaNew⟩) hadv hrange.2 hnew hes k_iss (by rw [t_cold]; exact a_urg)
        (by rw [t_cold]; exact a_uact)
    have hsa := hsa_of hia
    by_cases hsent : ∃ at', c.send.fin = .Sent at'
    · -- FIN-WAIT-1 with our FIN in flight: the old offset is SND.UNA - ISS - 1 as well
      -- (`ackedStreamOffset_eq_of_finSent`).
      obtain ⟨at', hf⟩ := hsent
      have hfw1 : c.state = .FinWait1 := by
        rcases hest.1 with he | he
        · exact absurd hf (hRows.est_fin_unsent at_ c hslot he at')
        · exact he
      obtain ⟨hua, hmx⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm
        hmatch0 (Or.inr (Or.inr hfw1)) at' hf
      have hfinpos := (hwf.connected hft).fin_sent
      have hold_off := TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent (bufLaw laws)
        (runsLaw laws) htr hmatch0 hft hf hsa hua ((hfinpos at' hf).1 hua) hmx env.flight_le
      exact advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off env.una_le_max env.flight_le
        (Or.inl hsa) hadv hrange.2 hnew hes k_iss (by rw [t_cold]; exact a_urg)
        (by rw [t_cold]; exact a_uact)
    have hfinNQ : c.send.fin = .None ∨ c.send.fin = .Queued := by
      cases hf : c.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact absurd ⟨at', hf⟩ hsent
    exact advancing_ack_urgent_sync (l' := l') (nm' := slotRecordId at_ c') htr hmatch0 hft
      hfinNQ env.iss_le_una env.una_le_max env.flight_le (hRows.send_max_le_buf at_ c hslot hft)
      hsa hadv hrange.2 hnew hes k_iss (by rw [t_cold]; exact a_urg) (by rw [t_cold]; exact a_uact)
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [t_retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    have hb := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot
    have hrow' : ∀ p, p ∉ advRowChanged → p ≠ .state → p.Same c c' := by
      intro p hp hps
      cases p
      all_goals first
        | exact (hp (by decide)).elim
        | exact (hps rfl).elim
        | simp only [TcpLayerTopFrame.Part.Same, t_ends, k_now, t_agr, k_iss, k_max,
            k_sfin, k_idle, k_kam, k_utm, storageFrame.repair, hNagle, hCubic, hR2,
            hReports, hTos, hHop, hOpened, hProbeAt, Nat.le_refl]
    have hlog : ∀ o ∈ advRowKept, o.Kept (slotRecordId at_ c) l inc l'
        ((Entry.received x m :: es).map Ev.entry) := by
      intro o ho
      simp only [advRowKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · intro n hn
        rw [hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
        exact Or.inl hn
      · intro t
        change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
        rw [← hinc', hproto]
        exact o_bytes t
    have hrest : ∀ f : Fld, f.Touched advRowChanged advRowKept = true →
        f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
      frame_rest
      case snd_sync =>
        exact hsnd
      case probe_at_sync =>
        have hntw : c.state ≠ .TimeWait := by
          intro h0; have h1 := hest.takesText; rw [h0] at h1; rcases h1 with e | e | e <;> cases e
        exact TcpLayerTopFrame.probeAt_advance hmatch0.probe_at_sync hft hntw hProbeAt
          (by rw [k_una]; exact hadv)
          (by intro h0; rw [h0] at ht'; rcases ht' with e | e | e <;> cases e)
          (fun e => by rcases ht' with e' | e' | e' <;> rw [e'] at e <;> rcases e with e | e <;> cases e)
      case written_eq =>
        rw [hinc']; exact hsend_fields.1
      case send_buf_bytes =>
        rw [hinc']; exact hsend_fields.2
      case karn_sync =>
        exact hkarn
      case early_above_next =>
        exact fun _ => h_early_above
      case listen_sync =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_sent_syns =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_passive =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_reopened =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_recv_listen_carried =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_unacked_no_text =>
        intro _ h _
        exact (hsyn_acked h).elim
      case syn_unacked_fin_sent =>
        intro _ h _
        exact (hsyn_acked h).elim
      case syn_unacked_syn_acks =>
        intro _ hui _ _
        exact (hsyn_acked hui).elim
      case syn_ack_peer_sync =>
        intro _ _ h
        exact (hsyn_acked h).elim
      case tw_una_max =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case syn_sent_edge =>
        intro state
        rcases ht' with e | e | e <;> rw [e] at state <;> cases state
      case unsent_syn_no_syns =>
        intro _ h
        exfalso
        have hmx : c'.send.max.val = c.send.max.val := congrArg UScalar.val k_max
        have his : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val k_iss
        have hun := env.una_le_max
        omega
      case ecn_setup_syn_ack =>
        exact fun _ _ h => (hsyn_acked h).elim
      case syn_probe_unanswered =>
        exact fun _ h => (hsyn_acked h).elim
      case fin_sent_iff =>
        change HasFourTuple c'.state →
          (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
            ourFinSeq inc'.proto = some (UInt32.ofNat at'.val)) ∧
          ((c'.send.fin = conn.Fin.None ∨ c'.send.fin = conn.Fin.Queued) →
            ourFinSeq inc'.proto = none)
        intro _
        rw [k_sfin, hproto, o_fin]
        exact hmatch0.fin_sent_iff hft
      case no_abort_call =>
        change (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false
        rw [hinc']; exact g_abort
      case fin_called_iff =>
        change HasFourTuple c'.state →
          (c'.send.fin ≠ conn.Fin.None ↔ List.any (entries inc'.log) TcpProtoSpec.Entry.closeCall = true)
        intro _
        rw [hinc']; exact g_closecall
      case settings_sync =>
        rw [hinc']; exact g_settings
      case path_room =>
        dsimp only [Fld.holds]
        rw [hproto]
        intro e he t n hmtu
        rcases List.mem_append.mp he with hn | hn
        · rcases List.mem_append.mp hn with hn | hn
          · exact hmatch0.path_room e hn t n hmtu
          · rw [List.mem_singleton] at hn
            subst e
            rcases hmtu with hm | hm <;> cases hm
        · obtain ⟨t', rfl⟩ := hws e hn
          rcases hmtu with hm | hm <;> cases hm
      case our_syns_ws =>
        dsimp only [Fld.holds]
        rw [hproto, crossingSyns_cwnd _ _ hws, ourSyns_cwnd _ _ hws, hcrossing, hours]
        exact hmatch0.our_syns_ws
      case syn_ack_ts_stamps =>
        exact TcpLayerTopInv.syn_ack_ts_stamps_of_live hmatch0 hft ht'.ne_synSent
          (by rw [t_agr]) (by rw [hproto, ourSyns_cwnd _ _ hws, hours])
      case rx_ack_window_sync =>
        rw [hinc']
        exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact_x (by rw [hx]; exact hack)
          t_has t_window (by rw [hx]; exact hseg.window)
      case not_ended =>
        change ended inc'.proto = false
        rw [hproto, ended_cwnd _ _ hws]
        exact hended
      case not_awaiting_rst =>
        change awaitingRstClose inc'.proto = false
        rw [hproto, awaitingRstClose_cwnd _ _ hws]
        exact hawaiting
      case not_pending_abort =>
        change pendingAbort inc'.agreed inc'.proto = false
        rw [hproto, hagreed]
        exact pendingAbort_rx_cwnd _ _ _ _ hws
      case no_owed_rst =>
        change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc'.agreed inc'.proto
        rw [hproto, hagreed, owedReplies_cwnd _ _ _ hws]
        exact howedRst
      case listening_eq =>
        change listening (entries inc'.log) =
          (match c'.state with | .Listen => true | _ => false)
        have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
          tcpEndpointConfig (entries inc.log) x m hact_x hno_syn hmatch0.not_ended).2.2.2.2.2.2.2.2.2.1
        rw [hentries, listening_react _ _ hes, hl1, hmatch0.listening_eq]
        rcases hest.1 with he | he <;> rcases ht' with e | e | e <;> simp [he, e]
      case phase_eq =>
        change phase inc'.agreed inc'.proto = rowPhase c'
        rw [hproto, hagreed, phase_cwnd _ _ _ hws, hph1]
        unfold rowPhase
        rcases ht' with e | e | e <;> simp [e]
      case rcv_sync =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
        intro _ _
        have h := t_rcv
        rw [← hx] at h
        unfold TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt at h ⊢
        rw [hproto, hagreed, o_rs, o_pfin, o_sa]
        exact h
      case recv_buf_bytes =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          TcpLayerTopDataGeneralGoTextSpec.RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto
            (receivedStream (entries inc'.log)).length
        intro _ _
        have h := t_buf
        rw [← hx] at h
        unfold TcpLayerTopDataGeneralGoTextSpec.RecvBufAt at h ⊢
        rw [hproto, hagreed, hdelivered, o_rd, o_po, o_ab]
        exact h
      case recv_early_bytes =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt (bufLaw laws) (runsLaw laws) c'
            inc'.agreed inc'.proto
        intro _ _
        have h := t_early
        rw [← hx] at h
        unfold TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt at h ⊢
        rw [hproto, hagreed, o_ro, o_ab]
        exact h
      case agreed_scaling_sync =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent →
          (c'.agreed.scaling = conn.Scaling.On ↔
            TcpLayerTopInv.peerWsOffered (TcpProtoSpec.peerSyns inc'.proto) = true) ∧
          (c'.agreed.scaling = conn.Scaling.On →
            ∃ ps ∈ TcpProtoSpec.peerSyns inc'.proto, ∃ sc ∈ ps.wsValues,
              c'.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
          (c'.agreed.stamps = conn.Stamps.On →
            (TcpProtoSpec.peerSyns inc'.proto).any (fun s => !s.tsValues.isEmpty) = true)
        intro _ _
        obtain ⟨-, hpeer_syns, -⟩ :=
          TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
        rw [t_agr, hproto, o_pss, hpeer_syns]
        exact hmatch0.agreed_scaling_sync hft hnss
      case agreed_sack_sync =>
        change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.state ≠ .TimeWait →
          (c'.agreed.sack = conn.Sack.On ↔
            (TcpProtoSpec.peerSyn inc'.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
          (c'.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc'.proto ≠ [] →
            (TcpProtoSpec.ourSyns inc'.proto).any (·.hasSackPermitted) = true)
        intro _ _ _
        obtain ⟨hpeer1, -, -, hours1, -⟩ :=
          TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
        rw [t_agr, hproto,
          cwnd_list TcpProtoSpec.peerSyn
            (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
          ourSyns_cwnd _ _ hws, hpeer1, hours1]
        exact hmatch0.agreed_sack_sync hft hnss (by rcases hest.1 with he | he <;> rw [he] <;> intro hh <;> cases hh)
      case rx_urgent_sync =>
        intro _ _ _
        dsimp only
        rw [urgentObserver, hdelivered]
        exact urgentAfter.1
      case rx_urgent_floor =>
        intro _ _ _
        rw [urgentObserver, hdelivered]
        exact urgentAfter.2
      case state_sync =>
        change HasFourTuple c'.state →
          TcpProtoSpec.timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
          closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
          lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
          ourFinAcked inc'.agreed inc'.proto =
            (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
        intro _
        obtain ⟨-, -, -, -, -, hpeer, -⟩ := hmatch0.rcv_sync hft hnss
        obtain ⟨-, -, -, -, -, hpeer_new, -⟩ := t_rcv
        rw [hrfin] at hpeer
        rw [h_no_recv_fin, ← hx] at hpeer_new
        have hpeer_eq : peerFinSeq inc.agreed (inc.proto ++ [.received x]) =
            peerFinSeq inc.agreed inc.proto := by
          have eq_none (peer : Option UInt32) (h : peer.isSome = false) : peer = none := by
            cases peer with
            | none => rfl
            | some _ => cases h
          exact (eq_none _ hpeer_new).trans (eq_none _ hpeer).symm
        obtain ⟨hfin_acked, hlast, hwait, hclosing⟩ :=
          TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hno_syn
            hpeer_eq
        obtain ⟨-, -, hlast_old, -⟩ := hmatch0.state_sync hft
        by_cases hsent : ∃ at', c.send.fin = .Sent at'
        · -- FIN-WAIT-1 with our FIN in flight: the ACK stops short of it (`TextAckKept`), so the
          -- log's FIN stays unacknowledged (RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE).
          obtain ⟨at', hf⟩ := hsent
          have hfw1 : c.state = .FinWait1 := by
            rcases hest.1 with he | he
            · exact absurd hf (hRows.est_fin_unsent at_ c hslot he at')
            · exact he
          have hofin : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
            (hmatch0.fin_sent_iff hft).1 at' hf
          obtain ⟨hua, hmx⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot
            hcs_nm hmatch0 (Or.inr (Or.inr hfw1)) at' hf
          have hsnd' : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
              (procInc inc (Entry.received x m :: es)) := by
            have h := hsnd
            rw [hinc'] at h
            exact h
          have hnew := (hsnd' hft' (by
            rw [k_iss, k_max]; exact hiss_max0)).2.1
          rw [sndState_react inc x m es hes, k_una,
            show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
              rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
          have hdiff : at'.val - ack.val < 2147483648 := fin_gap_small hmx hadv env.flight_le
          by_cases hacked : at'.val < ack.val
          · -- The ACK covers our FIN: the row and the log are in FIN-WAIT-2.
            have hfa : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true := by
              unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy; rw [hf]; simp [hadv, hacked]
            rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, t_stA, TcpLayerTopDataGeneralGoTakesText.ackedState_of_acked hfw1 hfa]
            exact adv_fin_acked_state_flags hno_syn hpeer_eq hpeer
              (hlast_old.trans (by rw [hfw1])) hofin hnew hacked (by have := hrange.2; omega)
          have hnotacked : ack.val ≤ at'.val := Nat.le_of_not_lt hacked
          have hfa : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = false := by
            unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy; rw [hf]; simp [hadv, hacked]
          rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, t_stA, TcpLayerTopDataGeneralGoTakesText.ackedState_of_not_acked hfa, hfw1]
          exact adv_short_of_fin_state_flags hno_syn hpeer_eq hpeer
            (hlast_old.trans (by rw [hfw1])) hofin hnew hnotacked hdiff
        have hnofin : ourFinSeq inc.proto = none := by
          apply (hmatch0.fin_sent_iff hft).2
          cases hf : c.send.fin with
          | None => exact Or.inl rfl
          | Queued => exact Or.inr rfl
          | Sent at' => exact absurd ⟨at', hf⟩ hsent
        have hfa : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = false := by
          unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy
          cases hf : c.send.fin with
          | Sent at' => exact absurd ⟨at', hf⟩ hsent
          | _ => rfl
        rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, t_stA, TcpLayerTopDataGeneralGoTakesText.ackedState_of_not_acked hfa]
        refine ⟨?_, ?_, hlast.trans hlast_old, ?_⟩
        · rw [hwait, hpeer]
          rcases hest.1 with he | he <;> simp [he]
        · rw [hclosing, hpeer]
          rcases hest.1 with he | he <;> simp [he]
        · rw [hfin_acked, hnofin]
          rcases hest.1 with he | he <;> simp [he]
      case live_sync =>
        change HasFourTuple c'.state →
          connectionLive inc'.agreed (entries inc'.log) inc'.start.isReopened = true ∧
            (c'.state = .SynSent → listens inc'.log = false)
        intro _
        refine ⟨?_, fun h => absurd h ht'.ne_synSent⟩
        have hstart : inc'.start = inc.start := by rw [hinc']; rfl
        rw [hentries, hagreed, hstart, connectionLive_react _ _ _ _ hes,
          TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
            x m inc.start.isReopened hact_x hphase hph1 hmatch0.not_ended]
        exact (hmatch0.live_sync hft).1
      case agreed_sync =>
        -- an established log with crossed SYNs has processed the ACK of our SYN
        -- (`crossingAckSeen_of_established`, RFC 9293 section 3.10.7.4): its options are settled
        dsimp only [Fld.holds]
        intro _ _
        rw [t_agr, t_ends, hagreed, hproto]
        obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hmatch0.agreed_sync hft hnss
        refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun hest' hc => ?_⟩
        unfold crossingOptionsSettled
        rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
        rfl
      case ack_timer_unacked =>
        exact hArm.2
      case ts_sync =>
        rw [hinc', hid]
        rw [hx]
        exact ts_sync_react hes (TcpLayerTopDataGeneralGo.go_slice_ts_sync (bufLaw laws) (runsLaw laws)
          (l' := l) (nm' := slotRecordId at_ c) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
          hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes _ _ samp m)
      case ack_allowance_sync =>
        exact ack_allowance_sync_react hmatch0 hft hnss (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)
          hproto hagreed hact_x
          (TcpLayerTopDataGeneralGoSameAck.go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0
            hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin
            hverd hbytes)
      case sent_before =>
        exact hsb
      case rto_sync =>
        exact hrto_field
      case retrans_timer_ge_lastSend =>
        exact hretrans
      case retrans_sync =>
        exact hretrans_sync
      case urgent_sync =>
        exact hurgent_sync
      case last_send_rto =>
        exact hlast_send_rto
      case unacked_rx_le =>
        change UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc'.agreed inc'.proto
        rw [hproto, hagreed]
        exact TcpLayerTopDataGeneralGoSameAckFields.go_slice_unacked_rx_le (bufLaw laws)
          (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack
          hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
          (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht)
          (by
            have h := t_rcv
            rw [← hx] at h
            obtain ⟨rs', h1, h2, -⟩ := h
            exact ⟨rs', by rw [o_rs]; exact h1, h2⟩)
          ht'.ne_synSent
      case early_last_newest =>
        obtain ⟨c5, c6, h6, stage, -, -, tailIn, tailOut⟩ :=
          goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo
            hrun hest.takesText hest.kept hrfin hgeometry history hfin hverd hce_back hbytes hdata
            samp hsamp
        have rowEq := tail_any_frame tailIn tailOut
        obtain ⟨krecv, -, -, kmove, -, -, -, -, -, -, -, -, -, -, -, -, -, kbuf, kearly, kfin, -⟩ :=
          stage
        have hnss : c.state ≠ .SynSent := by
          rcases hest.takesText with e | e | e <;> rw [e] <;> exact nofun
        obtain ⟨rs1, hrs1, -, -, hkept, -, hsa, -⟩ := hmatch0.rcv_sync hft hnss
        exact TcpLayerTopDataGeneralGoEarlyLast.earlyLastNewest_of_text (bufLaw laws)
          (runsLaw laws) h6 krecv kbuf kearly kfin (kmove.takesText hest.takesText) hrfin
          (by rw [hx]; exact hseg) hno_syn hwf.recv_ring hwf.early_runs
          (hwf.connected hft).window_storage env.next_lo hle (by omega) env.wnd_le
          (by rw [hx]; rfl) (by rw [hx]; rfl) env.peer_syn hrs1 (hkept hrfin) hsa hproto hagreed
          (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl) (by rw [rowEq]) (by rw [rowEq])
      all_goals (apply hfields <;> intro hcontra <;> cases hcontra)
    rw [hid, hinc'] at hrest ⊢
    by_cases hmv : TcpLayerTopFrame.FinAckMove c.state c'.state = true
    · -- FIN-WAIT-1 to FIN-WAIT-2: the ACK covers our FIN.
      obtain ⟨hfw1, hfw2⟩ := TcpLayerTopFrame.states_of_finAckMove hmv
      refine TcpLayerTopFrame.rowMatchesInc_frame_fin hmatch0 hb advRowChanged hrow' hmv
        advRowKept hlog ?_
      intro f hf
      cases hT : f.Touched advRowChanged advRowKept
      · simp only [TcpLayerTopFrame.Fld.TouchedFin, hT, Bool.false_or] at hf
        cases f
        all_goals try exact absurd hf (by decide)
        all_goals try exact absurd hT (by decide)
        case fin_in_closing =>
          intro _
          rw [k_sfin]
          exact hmatch0.fin_in_closing (Or.inl hfw1)
        case syn_recv_not_resumed =>
          exact TcpLayerTopFrame.Fld.off_holds _ (by rw [hfw2]; rfl)
      · exact hrest f hT
    · have hst : c'.state = c.state := by
        rw [t_stA]
        unfold TcpLayerTopDataGeneralGoTakesText.ackedState
        cases hs : c.state <;> cases hf : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack <;> try rfl
        rw [t_stA, hs, TcpLayerTopDataGeneralGoTakesText.ackedState_of_acked hs hf] at hmv
        exact absurd rfl hmv
      refine TcpLayerTopFrame.rowMatchesInc_frame hmatch0 hb advRowChanged
        (fun p hp => ?_) advRowKept hlog hrest
      by_cases hps : p = .state
      · subst hps; exact hst
      · exact hrow' p hp hps
  -- The idle clauses.
  have hidl_dl := hNB.idle_deadlines_exact at_ c hslot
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
      have hoff2 : c2.idle = .Off := a_idle.trans hid0
      obtain ⟨e_idle, e_ka, e_ut, e_kao, e_kaf, e_lh⟩ := t_off hoff2
      obtain ⟨w1, w2, w3⟩ := w_idle_off hid0
      obtain ⟨d_min, d_kao, d_off, -⟩ := hidl_dl
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hid0
      have ka' : c'.keep_alive_at = seq.FAR := (e_ka.trans w2).trans f_ka
      have ut' : c'.user_timeout_at = seq.FAR := (e_ut.trans w3).trans f_ut
      have kao' : c'.keep_alive_owed = conn.KeepAlive.No := (e_kao.trans a_kao).trans f_kao
      have hfar_idle : c'.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [e_idle, w1, d_min, f_ka, f_ut, Nat.min_self]
      refine ⟨fun hne => absurd ut' hne, fun hne => absurd hfar_idle hne,
        ⟨by rw [hfar_idle, ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, (fun hon => by rw [k_idle, hid0] at hon; cases hon),
          KaOwedDue.of_no kao'⟩,
        by rw [e_kaf, a_kaf, k_now]; exact o_kaf, by rw [e_lh, a_lh, k_now]; exact o_lh⟩
    | On =>
      have hon2 : c2.idle = .On := a_idle.trans hid0
      obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := t_on hon2 (by rw [a_kam]; exact o_kam)
        (by rw [a_utm]; exact o_utm)
        (by rw [a_kam, a_utm]; intro hb; rw [o_iff.mpr hb] at hid0; cases hid0)
        (by rw [a_iss, a_una']; have := env.iss_le_una; omega)
        (by rw [a_now]; exact w_outstanding)
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff => by rw [k_idle, hid0] at hoff; cases hoff),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩, KaOwedDue.of_no e_kao⟩,
        by rw [e_kaf, k_now, a_now], by rw [e_lh, k_now, a_now]⟩
  -- `unacked_rto_armed` and the retransmission half of `zwp_armed`.
  have h_unacked_core : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto = some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock) := by
    intro t0 ht0
    rw [hinc'] at ht0
    obtain ⟨sameNow, hlt, harm⟩ := go_slice_advancing_unacked_rto_armed (bufLaw laws)
      (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack
      hgo hrun hest hrfin hgeometry hfin hverd hbytes hlift hadv hes hUnaX hNxtX t0 ht0
    have live : c.state ≠ .TimeWait := hest.takesText.ne_timeWait
    exact ⟨hlt, ack_rto_armed_at_host harm hHoldClock hft live o_rhi hclk hnow'
      (by rw [sameNow]; exact hnow')⟩
  have h_unacked : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto = some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock) :=
    fun t0 ht0 => ⟨(h_unacked_core t0 ht0).1, Or.inr (h_unacked_core t0 ht0).2⟩
  -- `unacked_retransmit_armed`: `una < max` is the spec's outstanding data (`una ≠ nxt`).
  have h_unacked_retransmit : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen := by
    intro hlt
    have hft' : HasFourTuple c'.state := ht'.hasFourTuple
    have hlt' : c'.send.iss.val < c'.send.max.val := by
      rw [k_iss, k_max]; have := env.una_le_max; omega
    obtain ⟨n_iss, n_una, n_nxt, -⟩ := hsnd hft' hlt'
    have hne : (UInt32.ofNat c'.send.una.val != UInt32.ofNat c'.send.max.val) = true :=
      ofNat32_bne hlt
        (by rw [congrArg UScalar.val k_max, congrArg UScalar.val k_una]
            exact flight_sub_lt hadv env.flight_le)
    have heo : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some (UInt32.ofNat c'.send.una.val) := by
      show (if (sndState inc'.agreed inc'.proto).iss.isSome &&
          (sndState inc'.agreed inc'.proto).una != (sndState inc'.agreed inc'.proto).nxt
        then some (sndState inc'.agreed inc'.proto).una else none) = _
      rw [n_iss, n_una, n_nxt, hne]
      rfl
    exact (h_unacked_core _ heo).2.imp id Or.inl
  have h_zwp_rto : c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
    intro hlt
    have hft' : HasFourTuple c'.state := ht'.hasFourTuple
    have hlt' : c'.send.iss.val < c'.send.max.val := by
      rw [k_iss, k_max]; have := env.una_le_max; omega
    obtain ⟨n_iss, n_una, n_nxt, -⟩ := hsnd hft' hlt'
    have hne : (UInt32.ofNat c'.send.una.val != UInt32.ofNat c'.send.max.val) = true :=
      ofNat32_bne (Nat.lt_of_lt_of_le hlt t_nm)
        (by rw [congrArg UScalar.val k_max, congrArg UScalar.val k_una]
            exact flight_sub_lt hadv env.flight_le)
    have heo : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some (UInt32.ofNat c'.send.una.val) := by
      show (if (sndState inc'.agreed inc'.proto).iss.isSome &&
          (sndState inc'.agreed inc'.proto).una != (sndState inc'.agreed inc'.proto).nxt
        then some (sndState inc'.agreed inc'.proto).una else none) = _
      rw [n_iss, n_una, n_nxt, hne]
      rfl
    exact (h_unacked _ heo).2
  refine ⟨{
    gen_mono := fun g hg => by
      rw [t_gen]
      rw [hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact hRows.gen_mono at_ c g hslot hg
      · have heq : tcpNameId { row := at_, generation := g } = slotRecordId at_ c := by
          simp only [toHostLog, procEv, names, List.mem_cons] at hg
          rcases hg with hg | hg
          · exact hg
          · rw [hrest] at hg
            exact names_react _ es _ hg
        have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
        simp only at hg'
        rw [hg']
    cold_mask_sound := go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env hwf.recv_ring
      hwf.early_runs hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hverd hbytes
    live_no_reset := fun _ => t_reset.trans (hRows.live_no_reset at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h))
    live_no_close_report := fun _ => by
      rw [t_rep.1]; exact hRows.live_no_close_report at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h)
    est_fin_none := fun h => by
      rw [k_sfin]
      exact hRows.est_fin_none at_ c hslot (TcpLayerTopDataGeneralGoTakesText.ackedState_eq_established (t_stA.symm.trans h))
    est_recv_fin := fun _ => h_no_recv_fin
    rx_shift_eq := by rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
    retrans_limits_wf := by
      rw [t_r2s]; exact hRows.retrans_limits_wf at_ c hslot
    syn_una_iss_sync := by
      intro _
      refine ⟨fun h => ?_, fun h => (hsyn_acked h).elim⟩
      exact absurd h (by rcases ht' with e | e | e <;> rw [e] <;> intro hh <;> rcases hh with hh | hh <;> cases hh)
    ts_offset_sync := fun _ => by
      rw [t_tso, t_ends]
      exact hRows.ts_offset_sync at_ c hslot hft
    receive_shift_sync := fun _ => by
      have h0 := hRows.receive_shift_sync at_ c hslot hft
      rw [t_agr]
      rcases hest.1 with he | he <;> rcases ht' with e | e | e <;> rw [he] at h0 <;> rw [e] <;>
        exact h0.trans (by cases c.agreed.scaling <;> rfl)
    pre_sync_clean := by
      rcases ht' with e | e | e <;> rw [e] <;>
        exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun hh => by cases hh)⟩
    send_max_le_buf := fun _ => sendSpace
    slot_wf := by
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w14, w15, w16⟩ := h_slot_wf hmatch'
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, by rw [k_kam]; exact o_kam,
        by rw [k_utm]; exact o_utm, by rw [k_idle, k_kam, k_utm]; exact o_iff, w14, w15,
        fun hft' => ?_⟩
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        x25, x26, x27, x28, x30⟩ := w16 hft'
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        rtoRange.1, rtoRange.2, hidle_cl.2.2.2.1,
        by rw [t_retrans, k_now]; exact w_una_since,
        by rw [t_os, k_now]; exact w_outstanding,
        hidle_cl.2.2.2.2,
        x25, x26, x27, x28,
        by rw [t_retrans, k_now]; exact w_probe_since, x30⟩
    rto_floor := fun hne => by
      rw [t_rt] at hne ⊢
      obtain ⟨t, ht, hfl⟩ := w_rto hne
      exact ⟨t, by rw [k_now]; exact ht, by rw [t_rtt]; exact hfl⟩
    persist_floor := fun finite => by
      have kept := persist.resolve_right finite
      have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
      obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc hact oldFinite
      exact ⟨t, by rw [k_now]; exact before, by rw [kept]; exact floor⟩
    persist_at_una := persistWake.clock_mono hclk
    time_wait_exact := fun tw => absurd tw ht'.ne_timeWait
    time_wait_only := fun _ => by
      obtain ⟨a, b⟩ := hNB.time_wait_only at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro hh <;> cases hh)
      exact ⟨timeWait.trans a, farFlag.trans b⟩
    user_timeout_valid := hidle_cl.1
    idle_positive_and_eligible := hidle_cl.2.1
    idle_deadlines_exact := hidle_cl.2.2.1
    rtt_min_floor := by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot
    timers_wake_eq := by
      rcases t_wake with h | h
      · exact h
      · rw [h]
        rcases (htwk hest.ne_closing hest.ne_lastAck).2.2 with h2 | h2
        · exact h2
        · rw [h2]; exact hNB.timers_wake_eq at_ c hslot
    owed_conn_replies := fun hne => by
      cases hin : rxInWin c arv.segment
      · exact Or.inl (goStep_slice_recv_tail_untaken hRows hslot hmatch0 env hrecv hseg hdisc hce
          hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
          history hfin hverd hce_back hbytes hdata samp hsamp hin).1
      apply hready
      apply hDue.owed_conn_replies at_ c inc hact
      rwa [hproto, hagreed, owedReplies_cwnd _ _ _ hws, howed hin] at hne
    active_open_syn_due := fun hss => absurd hss ht'.ne_synSent
    ack_deadline_armed := by
      have h0 := hArm
      rw [hagreed, hinc', hl', hid]
      rw [← hx, hid] at h0
      exact ack_armed_react hes
        (fun e he => by
          rw [List.mem_append] at he ⊢
          rcases he with he | he
          · exact Or.inl he
          · rw [List.mem_singleton] at he; subst he; exact Or.inr List.mem_cons_self)
        h0.1
    unacked_rto_armed := h_unacked
    unacked_retransmit_armed := h_unacked_retransmit
    zwp_armed := fun b hb hlen =>
      ⟨fun he => Or.inl (Or.inl (t_len (by rw [he]; omega))), h_zwp_rto⟩
    fin_queued_progress := fun hq => Or.inl (Or.inl (t_finq (by rw [hq]; intro hh; cases hh)))
    fin_queued_ready := fun hq _ _ _ => Or.inl (t_finq (by rw [hq]; intro hh; cases hh))
    unsent_progress := fun _ _ hlen he => Or.inl (Or.inl (t_len (by
      have e : c'.send.una.val = c'.send.max.val := by rw [he]
      omega)))
    pending_reset_tracked := fun hne =>
      absurd (t_reset.trans (hRows.live_no_reset at_ c hslot (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h))) hne
    pending_report_pullable := h_pending_report_pullable
    from_tw_clear := by rw [t_reopen]; exact w_from_tw
    ecn_hold_clock := ack_hold_source_at_host
      (go_slice_hold_source (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs
        hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes)
      hHoldClock hft (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) o_rhi rtoRange.2 hclk hnow'
      (by rw [k_now]; exact hnow')
    fresh_isn := FreshIsnClock.of_takes_text ht' }, ?_⟩
  exact hrto_pair.2

#print axioms goStep_adv_procRowOk

end TcpLayerTopDataGeneralGoAdvRow
