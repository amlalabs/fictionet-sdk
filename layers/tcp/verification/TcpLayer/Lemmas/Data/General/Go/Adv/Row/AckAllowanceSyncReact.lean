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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Frame.ButKarn
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry proto_procInc sndState_cwnd cwndOnly_proj)
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvRow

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
* `in_names`, `pair_eq`, `from_tw_clear` and the clauses that an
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
    owedReplies a (p ++ ws) = owedReplies a p :=
  TcpLayerTopRowSynUnacked.owedReplies_cwnd a p ws hws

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
    (h : Fld.ts_sync.holds deviceMtu lwB lwE l nm row (procInc inc [.received x m])) :
    Fld.ts_sync.holds deviceMtu lwB lwE l' nm' row (procInc inc (.received x m :: es)) := by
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

/-- A row a withheld reply left as it was keeps `ack_allowance_sync`: the arrival
gives no credit, and the replies owed before it are still owed. -/
theorem ack_allowance_sync_withheld {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fld.ack_allowance_sync.holds deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (kept : TcpLayerGoReply.BareKept c c')
    (credit : ackAllowance inc'.agreed inc'.proto = ackAllowance inc.agreed inc.proto)
    (replies : (owedReplies inc.agreed inc.proto).any Reply.isAck = true →
      (owedReplies inc'.agreed inc'.proto).any Reply.isAck = true) :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨old1, old2, old3⟩ := old hft hnss
  have unack : c'.recv.unacknowledged = c.recv.unacknowledged :=
    congrArg (fun r => r.unacknowledged) kept.recv
  have next : c'.recv.next = c.recv.next := congrArg (fun r => r.next) kept.recv
  have edge : c'.recv.edge = c.recv.edge := congrArg (fun r => r.edge) kept.recv
  have agreed : c'.agreed = c.agreed := kept.agreed
  rw [credit]
  refine ⟨by rw [unack]; exact old1, fun h => by rw [unack]; exact old2 h, fun owed => ?_⟩
  rcases old3 (kept.ack_owed.symm.trans owed) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (replies h))
  · refine Or.inr (Or.inr ?_)
    unfold OfferOpens at h ⊢
    rw [next, edge, kept.ring, agreed]
    exact h

/-- On a synchronized log a withheld reply adds nothing to the replies owed. -/
theorem owedReplies_withheld {a : Agreed} {p ws : List Event} {x : Rx}
    (hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly ws)
    (synced : phase a p = .synchronized) (notEnded : ended p = false)
    (withheld : x.replyWithheld = true) :
    owedReplies a (p ++ [.received x] ++ ws) = owedReplies a p := by
  have empty : zeroWindowEmptyAck x = true := by
    unfold Rx.replyWithheld at withheld
    exact (Bool.and_eq_true _ _ |>.mp withheld).1
  unfold zeroWindowEmptyAck at empty
  simp only [Bool.and_eq_true, beq_iff_eq] at empty
  have outside : x.d.verdict = .outsideWindow := by
    have verdict := empty.1.1.2
    cases h : x.d.verdict
    case outsideWindow => rfl
    all_goals rw [h] at verdict; cases verdict
  rw [owedReplies_cwnd _ _ _ hws,
    (TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside a p x empty.1.1.1 outside synced
      notEnded).2.2.2, withheld]
  simp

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
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hnss : c.state ≠ .SynSent) (hws : CwndOnly ws)
    (hproto : inc'.proto = inc.proto ++ [.received x] ++ ws) (hagreed : inc'.agreed = inc.agreed)
    (hact : x.d.action = .process)
    (hunack : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (withheld : x.replyWithheld = true → TcpLayerGoReply.BareKept c c' ∧
      ((owedReplies inc.agreed inc.proto).any Reply.isAck = true →
        (owedReplies inc.agreed (inc.proto ++ [.received x] ++ ws)).any Reply.isAck = true)) :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm' c' inc' := by
  have hcw : ackAllowance inc.agreed (inc.proto ++ [.received x] ++ ws) =
      ackAllowance inc.agreed (inc.proto ++ [.received x]) :=
    cwnd_list (ackAllowance inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.ackAllowance_and_keepAlives_snoc_cwndReduced
        inc.agreed p t).1) _ ws hws
  have step := (TcpLayerTopDataProcBurstObs.ackAllowance_and_keepAlives_snoc_received
    inc.agreed inc.proto x hact).1
  cases held : x.replyWithheld
  case true =>
    obtain ⟨kept, replies⟩ := withheld held
    refine ack_allowance_sync_withheld (l := l) (nm := nm) hm.ack_allowance_sync hft hnss kept ?_ ?_
    · rw [hproto, hagreed, hcw, step, held]; rfl
    · rw [hproto, hagreed]; exact replies
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨old1, old2, -⟩ := hm.ack_allowance_sync hft hnss
  rw [hproto, hagreed, hcw, step, held]
  simp only [Bool.false_eq_true, ↓reduceIte]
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
    .settingsRead, .crossing, .resend, .recvColdLast, .recvColdInvalidAck]

/-- **The fields an ACK of our SYN reads off the log it establishes** (`IssAdv`: the FIN-WAIT-1
row a CLOSE in SYN-RECEIVED left, SND.UNA = ISS < SEG.ACK; RFC 9293 section 3.10.7.4,
FIN-WAIT-1 does the ESTABLISHED processing and the ACK synchronizes our side). The old log is
not established, so the processed row's send-sequence, RTT, retransmission and urgent fields
come from the SYN-RECEIVED facts (`go_snd_sync_syn`, `establishing_ack_rto_sync`), which this
module cannot import; `goStep_adv_procRowOk` takes them from its caller. -/
structure IssAdvRow (deviceMtu : Aeneas.Std.U32) {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l' : List (CallsEv Msg)) (nm' : Nat) (c c' : conn.Conn B E) (inc inc' : Inc Msg) (x : Rx) :
    Prop where
  est_after : established inc.agreed (inc.proto ++ [.received x]) = true
  rto_range : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000
  snd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' inc'
  rto : Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c' inc'
  retrans_timer : Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c' inc'
  last_send : Fld.last_send_rto.holds deviceMtu lwB lwE l' nm' c' inc'
  contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate

/-- The groups of log observers an advancing ACK keeps: the record names and the bytes sent
(an arrival and its reactions send nothing). -/
def advRowKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

end TcpLayerTopDataGeneralGoAdvRow
