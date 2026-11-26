import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckCong
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopTimersTickRtoRmiQuiet
import TcpLayerTopTimersTickReadsLists

/-! # The same-ACK slice with its reaction entries (`TcpLayerTopDataGeneralGoSameAckReact`)

`TcpLayerTopDataGeneralGoHost.take_general_go_slice` proves the host step of
`Tcp.take_general` on the same-ACK slice against the record's log with the
arrival alone appended. The row the run leaves can carry a congestion
reaction that this log does not record: a third duplicate ACK starts fast
retransmit (`lossSuffix`), and a duplicate ACK that starts none can still
change cwnd or ssthresh (`quietReaction`). This module states the same step
with the reaction appended after the arrival.

* `QuietReact`: a congestion record, `cwndReduced` or a loss detection (a
  reaction entry other than an RTT sample or a report). `quietReaction` and
  `lossSuffix` are lists of them.
* `react_kept`: appending such entries keeps every group of log observers
  except the congestion, ECN, Karn, stall and LISTEN ones.
* `Fld.react_frame`: a field other than `retrans_sync` holds after a log
  step that keeps every group it reads (`TcpLayerTopFrame.Fld.log_frame`
  without the old match, which only `retrans_sync` reads).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckReact

open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)

/-! ## Reaction entries without an RTT sample or a report -/

/-- A congestion record, `cwndReduced` or a loss detection. -/
def QuietReact (e : Entry Msg) : Prop :=
  (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨ (∃ t y, e = .lossDetected t y)

theorem quietReact_reaction {e : Entry Msg} (h : QuietReact e) :
    TcpLayerTopDataGeneralGoReact.Reaction e := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem quietReact_react {e : Entry Msg} (h : QuietReact e) :
    TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
  TcpLayerTopDataGeneralGoReact.reaction_ackObs (quietReact_reaction h)

theorem quietReact_burst {e : Entry Msg} (h : QuietReact e) : BurstEntry e :=
  TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (quietReact_react h)

theorem optCwnd_quiet (reduced : Bool) (t : Nat) :
    ∀ e ∈ (TcpLayerTopDataProcBurst.optCwnd reduced t : List (Entry Msg)), QuietReact e := by
  intro e he
  cases reduced
  · cases he
  · simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at he
    exact Or.inr (Or.inl ⟨t, he⟩)

theorem quietReaction_quiet {B E : Type} (c c' : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced, QuietReact e := by
  intro e he
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at he
  split at he
  · cases he
  rcases List.mem_cons.mp he with rfl | he
  · exact Or.inl ⟨_, _, rfl⟩
  · exact optCwnd_quiet reduced t e he

theorem lossSuffix_quiet {B E : Type} (c c' : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced, QuietReact e := by
  intro e he
  unfold TcpLayerTopDataGeneralGoReact.lossSuffix at he
  rcases List.mem_cons.mp he with rfl | he
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  rcases List.mem_append.mp he with he | he
  · rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
    exact Or.inl ⟨_, _, he⟩
  · exact optCwnd_quiet reduced t e he

/-! ## Entry observers across quiet reaction entries -/

theorem urgentEndOffset_append_quiet (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietReact e) :
    urgentEndOffset (tr ++ es) = urgentEndOffset tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    rw [← List.append_assoc, ← ih (fun e' he' => hes e' (List.mem_append_left _ he'))]
    unfold urgentEndOffset
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rcases hes e (List.mem_append_right _ List.mem_cons_self) with
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem sendStream_append_quiet (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietReact e) :
    sendStream (tr ++ es) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append, (List.filterMap_eq_nil_iff (l := es)).mpr ?_]
  · simp
  intro e he
  rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem written_append_quiet (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietReact e) :
    written (tr ++ es) = written tr := by
  unfold written
  rw [sendStream_append_quiet tr es hes]

theorem sentNew_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, QuietReact e) : sentNew a (tr ++ es) = sentNew a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    rw [← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ e
      (by
        rcases hes e (List.mem_append_right _ List.mem_cons_self) with
          ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> intro s m h <;> cases h)]
    exact ih (fun e' he' => hes e' (List.mem_append_left _ he'))

open TcpLayerTopDataGeneralGoAckObs (CwndOnly) in
theorem pendingAbort_append_cwnd (a : Agreed) (p ws : List Event) (hws : CwndOnly ws)
    (h : pendingAbort a p = false) : pendingAbort a (p ++ ws) = false := by
  cases ws using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact h
  | append_singleton w e =>
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc]
    exact TcpLayerTopTimersTickRtoRmiQuiet.pendingAbort_cr t _ a

/-- The RTO observers do not move across quiet reaction entries after an
established log: none is an RTT sample, a cleared sample, a timer expiry or
a send. -/
theorem rto_append_quiet (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hest : established a (proj tr) = true) (hes : ∀ e ∈ es, QuietReact e) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr ∧
      ∀ y, lastSend p a (tr ++ es) y = lastSend p a tr y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    have hw : ∀ e' ∈ w, QuietReact e' := fun e' he' => hes e' (List.mem_append_left _ he')
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih hw
    have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e' he' => quietReact_react (hw e' he'))
    have hestw : established a (proj (tr ++ w)) = true := by
      rw [TcpLayerTopDataRfc.proj_append]
      unfold established
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
      exact hest
    rw [← List.append_assoc]
    refine ⟨?_, fun y => ?_⟩
    · rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hestw
        (by rcases he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial), ih1]
    · rw [TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ _
        (by rcases he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial), ih2]

/-! ## The frame without the old match -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `TcpLayerTopFrame.Fld.log_frame` for a field other than `retrans_sync`,
without the old match: a field holds for the same row after a log step that
keeps every group of log observers it reads. -/
theorem react_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (hf : f ≠ .retrans_sync)
    (hk : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx)
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
  cases f
  case retrans_sync => exact absurd rfl hf
  case in_names => exact (hk .names (by decide)) nm h
  case not_ended =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.1 h
  case not_awaiting_rst =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.1 h
  case not_pending_abort =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.2.1 h
  case no_abort_call =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.2.2.1 h
  case no_pending_obl =>
    have k := hk .obl (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k h
  case live_sync =>
    have k := hk .live (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.Kept, keptOf] at k kc
    dsimp only [Fld.holds, appendOwn_agreed, appendOwn_start] at h ⊢
    intro hft
    obtain ⟨h1, h2⟩ := h hft
    exact ⟨k.2.2.2.2 h1, fun hss => by rw [kc.2.1]; exact h2 hss⟩
  case path_room =>
    have k := hk .pathRoom (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k h
  case listen_sync =>
    have k := hk .listenLog (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact fun hst => k (boundToAddr row.bound) (UInt16.ofNat row.ends.local_port.val) (h hst)
  case ts_sync =>
    have kt := hk .ts (by decide)
    have kb := hk .bytesSent (by decide)
    simp only [Obs.Kept, keptOf] at kt kb
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hs
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hs
    refine ⟨fun hss => kt.1 (p1 hss), p2, p3, fun t => by simpa only [kb] using p4 t,
      by simpa only [kb] using p5, fun t ht => by simpa only [kb] using p6 t ht,
      fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, e1, e2, e3, e4⟩ := kt.2 tc' htc'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
    exact ⟨e1.trans q1, e2.trans q2, e3.trans q3, fun hv => q4 (by rw [← e4]; exact hv), q5, q6⟩
  case cong_sync => exact (hk .congF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case ecn_sync => exact (hk .ecnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case karn_sync => exact (hk .karnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case rcv_sync =>
    have kr := hk .rcv (by decide)
    have ks := hk .sentAcks (by decide)
    simp only [Obs.Kept, keptOf] at kr ks
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hss
    obtain ⟨rs, hrs, hn, hfd, hfn, hpf, hs1, hs2, hq⟩ := h hft hss
    have hok : SentAcksOk inc.agreed inc.proto row.recv.next.val row.recv.edge.val := by
      unfold SentAcksOk; exact ⟨hs1, hs2⟩
    have hok' := ks.2 row.recv.next.val row.recv.edge.val
      ⟨rs, hrs, hn⟩ hok
    unfold SentAcksOk at hok'
    obtain ⟨t1, t2⟩ := hok'
    exact ⟨rs, by rw [kr.1]; exact hrs, hn, hfd, hfn, by rw [kr.2.1]; exact hpf, t1, t2, hq⟩
  all_goals
    simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Obs.Kept, keptOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true] at hk
    simpa only [Fld.holds, appendOwn_agreed, appendOwn_start, appendOwn_pair, hk] using h

end

#print axioms react_frame

/-! ## The groups of log observers quiet reaction entries keep -/

open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj) in
open TcpLayerTopDataGeneralGoAdvRow (cwnd_list) in
/-- A protocol observer that one `cwndReduced` event leaves unchanged (stated on
`cwOpt true`) ignores any number of them. -/
theorem cw_list {β : Type} (f : List Event → β)
    (hf : ∀ t p, f (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt true t p) = f p) (p ws : List Event)
    (hws : CwndOnly ws) : f (p ++ ws) = f p :=
  cwnd_list f (fun p t => hf t p) p ws hws

/-- The groups of log observers that quiet reaction entries keep. -/
def reactKept : List Obs :=
  [.names, .live, .owed, .bytesSent, .phase, .calls, .syns, .stateFlags, .snd, .streams,
    .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .pathRoom, .ackAllowance]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj sndState_cwnd txs_cwnd rxs_cwnd) in
open TcpLayerTopDataGeneralGoAdvRow in
open TcpLayerTopTimersTickRtoRmiQuiet in
/-- Quiet reaction entries `es` after an established log, with host events
`rest` that name no new record, keep every group in `reactKept`. -/
theorem react_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (rest : List (CallsEv Msg)) (es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietReact e)
    (hest : established inc.agreed inc.proto = true) :
    ∀ o ∈ reactKept, o.Kept nm l inc (l ++ rest) (es.map Ev.entry) := by
  have hreact : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietReact_react (hes e he)
  have hburst : ∀ e ∈ es, BurstEntry e := fun e he => quietReact_burst (hes e he)
  have hws : CwndOnly (proj es) := cwndOnly_proj hreact
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, TcpLayerTopDataGeneralGoLog.entries_map_entry]
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = inc.proto ++ proj es := by
    rw [appendOwn_proto, TcpLayerTopDataGeneralGoLog.entries_map_entry]
  have hnoOpen : ∀ e ∈ es.map Ev.entry, e.isOpen = false := by
    intro e he
    obtain ⟨entry, member, rfl⟩ := List.mem_map.1 he
    rcases hes entry member with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hcalls := TcpLayerTopDataGeneralGoLog.any_call_append_burst (entries inc.log) es hburst
  have hrecv := receive_obs_cwnd inc.agreed inc.proto (proj es) hws
  intro o kept
  cases o <;>
    first
    | exact False.elim ((by decide : _ ∉ reactKept) kept)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case names =>
    intro n hn
    rw [toHostLog_append, TcpLayerTopDataRfc.names_append]
    exact List.mem_append_left _ hn
  case live =>
    refine ⟨by rw [ended_cwnd _ _ hws]; exact id, by rw [awaitingRstClose_cwnd _ _ hws]; exact id,
      ?_, by rw [hcalls.2.1]; exact id,
      by rw [connectionLive_react _ _ _ _ hreact]; exact id⟩
    exact pendingAbort_append_cwnd _ _ _ hws
  case owed => exact owedReplies_cwnd _ _ _ hws
  case bytesSent => intro t; unfold bytesSent; rw [txs_cwnd _ _ hws]
  case phase => exact phase_cwnd _ _ _ hws
  case calls =>
    refine ⟨listening_react _ _ hreact, ?_, hcalls.1, ?_⟩
    · rw [appendOwn_log]
      exact TcpLayerTopTimersTickReads.listens_append_noOpen _ _ hnoOpen
    · simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
        diffservNow, ttlNow, openedPassively,
        TcpLayerTopDataGeneralGoLog.lastCall_append_burst _ _ hburst, and_self]
  case syns =>
    refine ⟨ourSyns_cwnd _ _ hws, hrecv.2.2.2.2.2.2.2.2.1, peerSyn_cwnd _ _ hws,
      cw_list passiveOpen (fun t p => passiveOpen_cw true t p) _ _ hws,
      crossingSyns_cwnd _ _ hws,
      cw_list crossingOptionsSettled (fun t p => crossingOptionsSettled_cw true t p) _ _ hws,
      cw_list (established inc.agreed) (fun t p => established_cw true t p inc.agreed) _ _ hws⟩
  case stateFlags =>
    exact ⟨hrecv.2.2.2.2.2.2.2.2.2.1, hrecv.2.2.2.2.2.2.2.2.2.2.1,
      hrecv.2.2.2.2.2.2.2.2.2.2.2.1, hrecv.2.2.2.2.2.2.2.2.2.2.2.2⟩
  case snd =>
    exact ⟨sndState_cwnd _ _ _ hws, ourFinSeq_cwnd _ _ hws,
      fun y => cw_list (fun q => sentBefore inc.agreed q y)
        (fun t p => sentBefore_cw true t p inc.agreed y) _ _ hws,
      cw_list (ackedStreamOffset inc.agreed)
        (fun t p => ackedStreamOffset_cw true t p inc.agreed) _ _ hws⟩
  case streams =>
    have hsend := sendStream_append_quiet (entries inc.log) es hes
    have hnew := sentNew_append_quiet inc.agreed (entries inc.log) es hes
    exact ⟨hsend, written_append_quiet _ _ hes, hnew,
      TcpLayerTopDataGeneralGoTextRecv.receivedStream_append_burst _ _ hburst,
      urgentEndOffset_append_quiet _ _ hes⟩
  case rcv =>
    exact ⟨hrecv.1, hrecv.2.1, hrecv.2.2.2.2.2.2.1, hrecv.2.2.1, hrecv.2.2.2.2.1,
      hrecv.2.2.2.2.2.1, hrecv.2.2.2.1⟩
  case sentAcks =>
    refine ⟨hrecv.1, ?_⟩
    intro n e _ accepted
    simpa only [SentAcksOk, hrecv.2.2.2.2.2.2.2.1] using accepted
  case ts =>
    rw [cw_list (tsState inc.agreed) (fun t p => tsState_cw true t p inc.agreed) _ _ hws]
    exact ⟨id, fun state stateEq => ⟨state, stateEq, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp only [rxs_cwnd _ _ hws, and_self]
  case alive =>
    exact ⟨cw_list (keepAlivesUnanswered inc.agreed)
        (fun t p => keepAlivesUnanswered_cw true t p inc.agreed) _ _ hws,
      cw_list (lastKeepAliveTime inc.agreed)
        (fun t p => lastKeepAliveTime_cw true t p inc.agreed) _ _ hws,
      cw_list (probesAnswered inc.agreed)
        (fun t p => probesAnswered_cw true t p inc.agreed) _ _ hws⟩
  case rto => exact rto_append_quiet _ _ _ _ hest hes
  case pathRoom =>
    intro old e member time mtu kind
    rcases List.mem_append.mp member with previous | reduced
    · exact old e previous time mtu kind
    · obtain ⟨t, rfl⟩ := hws e reduced
      rcases kind with impossible | impossible <;> cases impossible
  case ackAllowance =>
    exact cw_list (ackAllowance inc.agreed) (fun t p => ackAllowance_cw true t p inc.agreed) _ _ hws

#print axioms react_kept

/-! ## The processed row with the reaction -/

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- `TcpLayerTopDataGeneralGo.goStep_slice_procRowOk` for the record's log with
quiet reaction entries `es` after the arrival (`hes`), and their host events
after `procEv`. The three fields that lemma proves are carried over the
reaction: `ts_sync` (`TcpLayerTopDataGeneralGoAdvRow.ts_sync_react`),
`ack_timer_unacked` (reads no log) and `snd_sync` (`react_frame` with
`react_kept`); `ack_deadline_armed` by
`TcpLayerTopDataGeneralGoAdvRow.ack_armed_react`; `unacked_rto_armed` and the
retransmission half of `zwp_armed` from the earliest outstanding octet, which
`cwndReduced` events leave as it was. -/
theorem same_ack_procRowOk_react {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (m : RecvMore)
    -- the record's new last log
    (hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hes : ∀ e ∈ es, QuietReact e)
    (hinc' : inc' = procInc inc (Entry.received x m :: es))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      es.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    -- the fields of the processed row's match other than `ts_sync`, `ack_timer_unacked`
    -- and `snd_sync`
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    -- the other clauses of `ProcRowOk`
    (h_gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
    g.val ≤ c'.generation.val)
    (h_cold_mask_sound : ColdMaskSound c')
    (h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None)
    (h_live_no_close_report : c'.state ≠ .Closed →
    c'.reports.close = conn.CloseReport.None)
    (h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv.buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (h_retrans_limits_wf : c'.retrans.r1_ms = 3000#u64 ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (c'.retrans.r2_ms = seq.FAR ∨ 3000 < c'.retrans.r2_ms.val))
    (h_ts_offset_sync : HasFourTuple c'.state →
    let net := match c'.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    c'.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
        (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296)
    (h_receive_shift_sync : HasFourTuple c'.state →
    c'.agreed.receive_shift.val =
      (match c'.state, c'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0))
    (h_pre_sync_clean : (c'.state = .Closed →
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .Listen →
      c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .SynSent →
      c'.recv.fin = false ∧ c'.recv.buffer.len = 0#usize ∧
      c'.send.max.val ≤ c'.send.iss.val + 1 ∧
      c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      c'.recv.early.len = 0#usize))
    (h_rto_range : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000)
    (h_timers :
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s.clock c' ∧
      (c'.state = .TimeWait →
        c'.timers.time_wait.val =
          min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.reopen.tw_at_far =
          decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
      (1000 ≤ c'.rtt_config.minimum.val ∧
        c'.rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64,
            minimum := 1000#u64, maximum := some 60000#u64 }))
    (h_send_max_le_buf : c'.send.max.val ≤ textStart c' + c'.send.buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (h_slot_wf : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv.buffer ∧
      RingWf (bufLaw laws) c'.send.buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv.buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send.buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.recv.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.recv.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv.buffer.storage).length - c'.recv.buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.challenge.limit.val ∧
      (c'.state = .Closed →
        c'.owes = (match c'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        c'.timers.wake = seq.FAR ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (c'.state = .Listen →
        c'.timers.wake = seq.FAR ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
        c'.generation.val > 0) ∧
      (HasFourTuple c'.state →
        seq.CYCLE.val ≤ c'.send.iss.val ∧
        c'.send.iss.val ≤ c'.send.una.val ∧
        c'.send.una.val ≤ c'.send.next.val ∧
        c'.send.next.val ≤ c'.send.max.val ∧
        c'.send.max.val < seq.LIMIT.val ∧
        c'.send.max.val - c'.send.una.val ≤ 1073741826 ∧
        c'.send.window.val ≤ 1073741824 ∧
        c'.send.max_window.val ≤ 1073725440 ∧
        c'.agreed.send_shift.val ≤ 14 ∧
        c'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ c'.recv.irs.val ∧
        c'.recv.irs.val ≤ c'.recv.next.val ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
        c'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config c'.rtt_config).Valid ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        TxChecksumAndMtuOk c' ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send.buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send.buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv.buffer.storage).length - c'.recv.buffer.len.val ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0))
    (h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
    RowReadyOrDeferred c')
    -- for `unacked_rto_armed`: the host clock does not go back, the row's clock is at
    -- most the host's, and a row ready to send or deferred stays so
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hready : RowReadyOrDeferred c → RowReadyOrDeferred c')
    -- the persist half of `zwp_armed` (SND.UNA = SND.NXT)
    (h_zwp_persist : ∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
    0 < c'.send.buffer.len.val →
    c'.send.una = c'.send.next →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_fin_queued_progress : c'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred c' ∨
    c'.send.una.val < c'.send.max.val ∨
    c'.timers.persist ≠ seq.FAR ∨
    seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_fin_queued_ready : c'.send.fin = conn.Fin.Queued →
    c'.send.una = c'.send.max → c'.send.buffer.len = 0#usize →
    RowReadyOrDeferred c')
    (h_unsent_progress : HasFourTuple c'.state →
    c'.state ≠ .SynSent →
    0 < c'.send.buffer.len.val →
    c'.send.una = c'.send.max →
    RowReadyOrDeferred c' ∨
    c'.timers.persist ≠ seq.FAR ∨
    seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true)
    (h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened →
    c'.reports.pending = true ∧ s'.reports_owed = true) :
    ProcRowOk mem laws config key s' l' at_ c' inc' := by
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, o_rlo, o_rhi, o_kaf, o_us,
    o_os, o_lh, -, -, -, hroom, o_ps, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have o_kam := hwf.2.2.2.2.2.2.2.2.2.2.1
  have o_utm := hwf.2.2.2.2.2.2.2.2.2.2.2.1
  have o_iff := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  obtain ⟨t1, t2, t3, t4⟩ := h_timers
  have hts := go_slice_ts_sync (bufLaw laws) (runsLaw laws) (l' := l') (nm' := slotRecordId at_ c')
    (bts := bts)
    env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle (by have := hedge; omega) hseg hrst hsyn hack
    hgo hrun hest hrfin hfin hverd hbytes (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp m
  obtain ⟨a1, a2⟩ := goStep_slice_ack_armed (s' := s') hRows hDue hslot hcs_nm hmatch0 env hrecv
    hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata samp hsamp
    m
  obtain ⟨-, -, k_una, k_next, k_now, h'st, h'tw, h'twf, h'wake, hsend, k_iss, k_max, k_buf, k_fin, k_rtt,
    k_ro, -, k_rt, k_us, k_ps, k_os, k_idle, k_kam, k_utm, k_off, k_on, -, k_echo⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hak hbytes o_kam o_utm o_iff o_os
  -- SND.UNA is past the ISS: an ESTABLISHED row has its SYN acknowledged.
  have hsa : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases hne heq with h | h | h | h <;> rw [hest] at h <;> cases h
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hsa env.una_le_max
  -- The clock clauses of `slot_wf`: SND.UNA's, the outstanding, keep-alive, last-heard and
  -- probe times are at most now; the RTO is in range.
  have w_kaf : c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val := by
    rw [k_now]
    cases hid : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e1, e2⟩ := k_off hid
      rw [e1, e2]; exact ⟨o_kaf, o_lh⟩
    | On =>
      obtain ⟨-, e1, e2, -⟩ := k_on hid
      rw [e1, e2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have w_us : c'.retrans.una_since.val ≤ c'.now.val := by
    rw [k_now]; rcases k_us with h | h <;> rw [h]; exact o_us
  have w_os : c'.outstanding_since.val ≤ c'.now.val := by
    rw [k_now]; rcases k_os with h | h <;> rw [h]; exact o_os
  have w_ps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val := by
    rw [k_now]
    rcases k_ps with h | h
    · rw [h]; exact o_ps
    · exact Or.inl h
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
          c'.user_timeout_at.val = userTimeoutDeadline c')) := by
    cases hid : c.idle with
    | Off =>
      obtain ⟨e_idle, e_ka, e_ut, e_kao, -, -⟩ := k_off hid
      obtain ⟨d_min, d_kao, d_off, -⟩ := hidl_dl
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hid
      have hfar_idle : c'.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [e_idle, d_min, f_ka, f_ut, Nat.min_self]
      refine ⟨fun hne => absurd (e_ut.trans f_ut) hne, fun hne => absurd hfar_idle hne,
        ⟨by rw [hfar_idle, e_ka, e_ut, f_ka, f_ut, Nat.min_self], fun _ => e_kao.trans f_kao,
          fun _ => ⟨e_ka.trans f_ka, e_ut.trans f_ut, e_kao.trans f_kao⟩,
          fun hon => by rw [k_idle, hid] at hon; cases hon⟩⟩
    | On =>
      obtain ⟨e_kao, -, -, hcl⟩ := k_on hid
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff => by rw [k_idle, hid] at hoff; cases hoff),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩⟩⟩
  have hfar60 : 60000 < seq.FAR.val := by unfold seq.FAR; decide
  have hreact : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietReact_react (hes e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  subst hx
  -- the log with the arrival alone (`inc1`, `l1`) and the reaction after it
  have hsplit : procInc inc (Entry.received
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m ::
        es) =
      Inc.appendOwn (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m])
        (es.map Ev.entry) := by
    simp [procInc, Inc.appendOwn, List.append_assoc]
  have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m])
      (slotRecordId at_ c') c' (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]) := by
    dsimp only [Fld.holds]
    exact TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (bufLaw laws) (runsLaw laws) env
      hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
  have hest1 : established (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]).agreed
      (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]).proto = true := by
    have h4 := (hsnd1 (by rw [h'st]; trivial)
      (by rw [k_iss, k_max]; have := env.una_le_max; omega)).2.2.2.1
    rw [k_iss, k_una] at h4
    unfold established
    rw [h4, decide_eq_true hsa, TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    simp only [proj, List.filterMap_nil, List.append_nil]
    rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto _ hsyn).1, env.peer_syn]
    rfl
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m])
    (procInc inc [Entry.received
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m])
    (es.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))) es hes
    hest1
  have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m ::
      es.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) =
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]) ++
      es.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    simp
  -- the earliest outstanding octet: the reaction adds only `cwndReduced` events
  have hEO : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
      TcpProtoSpec.earliestOutstanding inc.agreed inc.proto := by
    obtain ⟨heq, -⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [← heq, hinc', hsplit, appendOwn_proto, TcpLayerTopDataGeneralGoLog.entries_map_entry,
      appendOwn_agreed]
    exact cw_list (TcpProtoSpec.earliestOutstanding _)
      (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.earliestOutstanding_cw true t p _) _ _ hws
  have h_unacked_rto_armed : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) := by
    intro t0 ht0
    rw [hEO] at ht0
    obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ c inc t0 hact ht0
    refine ⟨by rw [k_una, k_max]; exact hlt, ?_⟩
    rcases k_rt.1 with hk | hk
    · rcases hdisj with h | h | h
      · exact Or.inl (hready h)
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (by rw [k_rtt]; omega))
    · rcases rto_deadline_armed c with h | h
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (by rw [k_rtt]; omega))
  -- the retransmission half of `zwp_armed`
  have h_zwp_rto : c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val := by
    intro hlt
    obtain ⟨-, -, -, w_nm, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    obtain ⟨-, hold⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [k_una, k_next] at hlt
    have hne : (UInt32.ofNat c.send.una.val != UInt32.ofNat c.send.max.val) = true := by
      rw [bne_iff_ne, ne_eq]
      intro h
      have h2 := congrArg UInt32.toNat h
      simp only [UInt32.toNat_ofNat'] at h2
      have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [h32] at h2
      have := env.flight_le
      omega
    rw [hne] at hold
    simp only [↓reduceIte] at hold
    exact (h_unacked_rto_armed _ (hEO.trans hold)).2
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    apply rowMatchesInc_ofFields
    intro f
    by_cases hf1 : f = .ts_sync
    · subst hf1
      rw [hinc']
      exact TcpLayerTopDataGeneralGoAdvRow.ts_sync_react hreact hts
    · by_cases hf2 : f = .ack_timer_unacked
      · subst hf2
        exact a2
      · by_cases hf3 : f = .snd_sync
        · subst hf3
          rw [hinc', hl', hsplit, hl1]
          exact react_frame .snd_sync (by decide)
            (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
            hsnd1
        · exact hfields f hf1 hf2 hf3
  subst hinc' hl'
  exact {
    gen_mono := h_gen_mono
    cold_mask_sound := h_cold_mask_sound
    live_no_reset := h_live_no_reset
    live_no_close_report := h_live_no_close_report
    est_fin_none := fun _ => by rw [k_fin]; exact hRows.est_fin_none at_ c hslot hest
    echo_negotiated := k_echo (hRows.echo_negotiated at_ c hslot)
    rx_shift_eq := h_rx_shift_eq
    retrans_limits_wf := h_retrans_limits_wf
    syn_una_iss_sync := fun _ => by
      refine ⟨(fun h => by rw [h'st] at h; rcases h with h | h <;> cases h), fun h => ?_⟩
      rw [k_una, k_iss] at h
      rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 h with h1 | h1 | h1 | h1 <;>
        rw [hest] at h1 <;> cases h1
    ts_offset_sync := h_ts_offset_sync
    receive_shift_sync := h_receive_shift_sync
    pre_sync_clean := h_pre_sync_clean
    send_max_le_buf := fun _ => h_send_max_le_buf
    slot_wf := by
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w14, w15, w16⟩ := h_slot_wf hmatch'
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, by rw [k_kam]; exact o_kam,
        by rw [k_utm]; exact o_utm, by rw [k_idle, k_kam, k_utm]; exact o_iff, w14, w15,
        fun hft' => ?_⟩
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        x25, x26, x27, x28, x30⟩ := w16 hft'
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        h_rto_range.1, h_rto_range.2, w_kaf.1, w_us, w_os, w_kaf.2,
        x25, x26, x27, x28, w_ps, x30⟩
    rto_floor := fun hne => by
      rcases k_rt.1 with h | h
      · rw [h] at hne ⊢
        obtain ⟨t, ht, hfl⟩ := hNB.rto_floor at_ c inc hact hne
        exact ⟨t, by rw [k_now]; exact ht, by rw [k_rtt]; exact hfl⟩
      · refine ⟨c'.now.val, Nat.le_refl _, ?_⟩
        rw [h, k_rtt, k_now, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
          connRtoU64_val_far]
        omega
    persist_floor := t1
    persist_at_una := t2.clock_mono hclk
    time_wait_exact := t3
    time_wait_only := fun _ => by
      obtain ⟨a, b⟩ := hNB.time_wait_only at_ c hslot (by rw [hest]; intro hh; cases hh)
      exact ⟨h'tw.trans a, h'twf.trans b⟩
    user_timeout_valid := hidle_cl.1
    idle_positive_and_eligible := hidle_cl.2.1
    idle_deadlines_exact := hidle_cl.2.2
    rtt_min_floor := t4
    timers_wake_eq := by
      rcases h'wake with h | h
      · exact h
      · rw [h]; exact hNB.timers_wake_eq at_ c hslot
    owed_conn_replies := h_owed_conn_replies
    active_open_syn_due := fun hss => by rw [h'st] at hss; cases hss
    ack_deadline_armed := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react hreact
      (fun e he => List.mem_append.mpr (by
        rcases List.mem_append.mp he with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr List.mem_cons_self)) a1
    unacked_rto_armed := h_unacked_rto_armed
    zwp_armed := fun b hb hlen => ⟨h_zwp_persist b hb hlen, h_zwp_rto⟩
    fin_queued_progress := h_fin_queued_progress
    fin_queued_ready := h_fin_queued_ready
    unsent_progress := h_unsent_progress
    pending_reset_tracked := h_pending_reset_tracked
    pending_report_pullable := h_pending_report_pullable
    from_tw_clear := by
      rw [k_ro]
      cases hf : c.reopen.from_tw
      · rfl
      · have := (hRows.reopen_saved_sync at_ c inc hact hf).1
        rw [hest] at this; cases this }

#print axioms same_ack_procRowOk_react

/-! ## The host step with the reaction -/

theorem procInc_cons_split (inc : Inc Msg) (e : Entry Msg) (es : List (Entry Msg)) :
    procInc inc (e :: es) = Inc.appendOwn (procInc inc [e]) (es.map Ev.entry) := by
  simp [procInc, Inc.appendOwn, List.append_assoc]

/-- The fields `take_general_go_slice_react` carries over the reaction read only
groups `react_kept` keeps. -/
theorem reads_kept (f : Fld) (h1 : f ≠ .cong_sync) (h2 : f ≠ .ecn_sync) (h3 : f ≠ .karn_sync)
    (h4 : f ≠ .retrans_sync) (h5 : f ≠ .listen_sync) (h6 : f ≠ .syn_recv_listen_carried)
    (h7 : f ≠ .no_pending_obl) : ∀ o ∈ f.logReads, o ∈ reactKept := by
  cases f <;> first | contradiction | decide

open TcpLayerTopDataGeneralGoHost
open TcpLayerTopDataGeneralGoLog (procInc)

/-- `TcpLayerTopDataGeneralGoHost.take_general_go_slice` with quiet reaction
entries `rs` after the arrival: the record's new last log is
`procInc inc (.received x m :: rs)` and the host's events are `procEv` and
one `reactCall` per entry of `rs`. `hrs`, `hrt`: each entry is a congestion
record, `cwndReduced` or a loss detection at the call's clock; `hstep`: the
reaction is justified after the receive (`TcpLayerTopDataGeneralGoReact.ReactionStep`).
The fields of the processed row's match that `take_general_go_slice` proves
are proved here against this log (`go_slice_match_fields` for the arrival
alone, carried over the reaction by `react_frame` and `react_kept`);
`no_pending_obl` comes from `hstep`; the eight it names are named here in
`hfields` against this log. -/
theorem take_general_go_slice_react {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the reaction after the receive: quiet reaction entries at the call's clock, justified
    -- after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, QuietReact e) (hrt : ∀ e ∈ rs, e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: rs))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc') :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate)  := by
  obtain ⟨rows', htake, hcnt, hat, hother⟩ :=
    take_general_go_row mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hest hnow hquiet
      hfar hroute hrun
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  -- the processed row's cold mask is sound (`go_slice_cold_mask_sound`)
  have h_cold_mask_sound : ColdMaskSound c' := by
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -⟩ :=
      hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    exact go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hle (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hverd hbytes
  obtain ⟨hready, t_st, t_agr, t_reset, t_r1, t_r2, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_fin, t_len, t_un, t_nm, -, -, -, -, t_iss, t_una, -, -, t_rtt, -, -, -, -, -, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak
    hurg hce_back hbytes hdata samp hsamp
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hnow_t : c.now.val = (tcpHostForm config.receive_bytes key).clock l now := by
    rw [hclk_t]; exact hnow
  let s' : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now
    rows := rows'
    reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  -- the receive and its reaction (`goStep_slice_react`); no URG, so no urgent report
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk (inc.proto ++
      [.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp)]) :=
    fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hfits.1, hfits.2.1⟩
  have hactive : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hnd : discardsSyn arv = false := by
    cases h0 : discardsSyn arv
    · rfl
    · rw [h0] at hdisc; cases hdisc
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive (by rw [hest]; trivial) arv hnd
  obtain ⟨c5, c6, -, -, hearly, hout⟩ := TcpLayerTopDataGeneralGoReact.goStep_slice_react (s' := s')
    hrel hR hRows hslot hcs_nm hmatch0 env hnow_t hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hurgp hak hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch hfresh rs (fun e he => ⟨quietReact_reaction (hrs e he), hrt e he⟩) hstep
  have mask : (sg.flags &&& arrive.URG) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
      (by rw [← hseg.flags]; exact hurg)
  have hnone : TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = none := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport TcpLayerTopDataGeneralGoTextUrg.urgentNotify
    simp [mask]
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp := by
    rw [hx, hearly]
  rw [← hx6] at hout
  simp only [hnone, TcpLayerTopDataProcBurst.optEntry, List.nil_append] at hout
  obtain ⟨-, hnp2, himp⟩ := hout
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened := by
    rw [hinc']; exact hnp2
  -- the old log and the log with the arrival alone are established
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    rw [t_una, t_iss] at he
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 he with hs | hs | hs | hs <;>
      rw [hest] at hs <;> cases hs
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)
  have hest_old : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss.2.2.2.1, decide_eq_true oldSynAcked]
    rfl
  have hact : x.d.action = .process := by rw [hx]; rfl
  have haccept : x.d.verdict = .accept := by rw [hx]; exact hverd
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hest1 : established inc.agreed (inc.proto ++ [.received x]) = true := by
    rw [hx]; exact t_est
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hest]
  obtain ⟨-, -, -, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hmatch0.not_ended
  have hreact : ∀ e ∈ rs, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietReact_react (hrs e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj rs := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
      RowReadyOrDeferred c' := by
    intro hne
    apply hready
    apply hDue.owed_conn_replies at_ c inc hactive
    rwa [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hne
  -- the fields of the match: those `go_slice_match_fields` proves for the arrival alone,
  -- carried over the reaction (`react_frame`, `react_kept`), and the named ones
  have hfields1 := go_slice_match_fields (inc' := procInc inc [Entry.received x m])
    (l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]) hRows hdec hsg hslot hest hgo hrun
    hmatch0 env harv hdisc hce hrst hsyn hack hrfin hfin hverd hurg hak hce_back m samp hsamp hx
    rfl rfl
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    (rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))) rs hrs
    (by
      show established inc.agreed _ = true
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simpa [proj] using hest1)
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ rs
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hmatch_fields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    intro f hts hack_timer hsnd
    by_cases ho : f = .no_pending_obl
    · subst f
      exact hnp'
    by_cases hopen : f = .cong_sync ∨ f = .ecn_sync ∨ f = .owed_sync ∨ f = .alive_sync ∨
        f = .ack_allowance_sync ∨ f = .retrans_sync ∨ f = .karn_sync ∨
        f = .retrans_timer_ge_lastSend
    · rcases hopen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hfields <;> intro hcontra <;> cases hcontra)
    by_cases hls : f = .listen_sync
    · subst f
      intro state
      rw [t_st] at state
      cases state
    by_cases hlc : f = .syn_recv_listen_carried
    · subst f
      intro state
      rw [t_st] at state
      cases state
    simp only [not_or] at hopen
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopen
    rw [hsplit, hl1]
    exact react_frame f h6 (fun o hor => hkept o (reads_kept f h1 h2 h7 h6 hls hlc ho o hor))
      (hfields1 f hts hack_timer hsnd ho h1 h2 h3 h4 h5 h6 h7 h8)
  -- `gen_mono`: the arrival and the reaction are the record's own events
  have h_gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
      g.val ≤ c'.generation.val := by
    intro g hg
    rw [t_gen]
    rw [hl1, toHostLog_append, toHostLog_append, TcpLayerTopRecoverable.names_append,
      TcpLayerTopRecoverable.names_append, List.mem_append, List.mem_append] at hg
    have hown : tcpNameId { row := at_, generation := g } = slotRecordId at_ c →
        g.val ≤ c.generation.val := by
      intro heq
      have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
      simp only at hg'
      rw [hg']
    rcases hg with (hg | hg) | hg
    · exact hRows.gen_mono at_ c g hslot hg
    · exact hown (by simpa [procEv, toHostLog, names] using hg)
    · rw [TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls] at hg
      exact hown (TcpLayerTopDataGeneralGoAdvRow.names_react _ _ _ hg)
  -- the row clauses of `take_general_go_slice`
  have h_pre_sync_clean : (c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv.buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv.buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.recv.early.len = 0#usize) := by
    rw [t_st]
    exact ⟨(fun hh => by cases hh), (fun hh => by cases hh), (fun hh => by cases hh)⟩
  have h_receive_shift_sync : HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0) := by
    intro _
    have h0 := hRows.receive_shift_sync at_ c hslot hft
    rw [t_st, t_agr]
    rw [hest] at h0
    exact h0
  have hncl0 : c.state ≠ .Closed := by rw [hest]; intro hh; cases hh
  have hreset0 := hRows.live_no_reset at_ c hslot hncl0
  have h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None :=
    fun _ => t_reset.trans hreset0
  have h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true :=
    fun hne => absurd (t_reset.trans hreset0) hne
  have h_retrans_limits_wf : c'.retrans.r1_ms = 3000#u64 ∧ c'.retrans.r2_syn_ms = 180000#u64 ∧
      (c'.retrans.r2_ms = seq.FAR ∨ 3000 < c'.retrans.r2_ms.val) := by
    rw [t_r1, t_r2, t_r2s]; exact hRows.retrans_limits_wf at_ c hslot
  have h_ts_offset_sync : HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296 := by
    intro _
    rw [t_tso, t_ends]
    exact hRows.ts_offset_sync at_ c hslot hft
  have h_live_no_close_report : c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None :=
    fun _ => by rw [t_rep]; exact hRows.live_no_close_report at_ c hslot hncl0
  have h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv.buffer.storage).length =
      tcpShiftFor config.receive_bytes.val := by
    rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
  obtain ⟨-, -, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, oldRtoFloor, oldRtoCap, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have rtoRange := go_slice_rto_range (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes oldSynAcked (hNB.rtt_min_floor at_ c hslot).2 oldRtoFloor oldRtoCap
  obtain ⟨persist, persistWake, -, -, state, nowEq, configEq⟩ :=
    go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
      hest hrfin hfin hverd hbytes s.clock (hNB.persist_at_una at_ c inc hactive)
  have persistFloor : c'.timers.persist ≠ seq.FAR →
      ∃ t, t ≤ c'.now.val ∧ min (t + 1) seq.FAR.val ≤ c'.timers.persist.val := by
    intro finite
    have kept := persist.resolve_right finite
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc hactive oldFinite
    exact ⟨t, by rw [nowEq]; exact before, by rw [kept]; exact floor⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  have hok : ProcRowOk mem laws config key s' l' at_ c' inc' :=
    same_ack_procRowOk_react (s' := s') hR hRows hNB hDue hslot hcs_nm hmatch0 env hrecv0 hdec hsg
      rfl hrep0 hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak hce_back samp hsamp m
      hx hrs hinc' hl' hmatch_fields h_gen_mono h_cold_mask_sound h_live_no_reset
      h_live_no_close_report
      h_rx_shift_eq h_retrans_limits_wf h_ts_offset_sync h_receive_shift_sync h_pre_sync_clean
      rtoRange ⟨persistFloor, persistWake, (fun tw => by rw [state] at tw; cases tw),
        (by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot)⟩
      sendSpace h_slot_wf h_owed_conn_replies (by show s.clock.val ≤ c.now.val; omega)
      (by show c.now.val ≤ c.now.val; exact Nat.le_refl _) hready
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by rw [he]; omega))))
      (fun hq => Or.inl (Or.inl (t_fin (by rw [hq]; intro hh; cases hh))))
      (fun hq _ _ => Or.inl (t_fin (by rw [hq]; intro hh; cases hh)))
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by
        have e : c'.send.una.val = c'.send.max.val := by rw [he]
        omega))))
      h_pending_reset_tracked (fun h => False.elim (h hnp'))
  -- the RTO estimate: the arrival and its reaction leave it as it was
  have rtoEq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    have hsplit2 : entries inc.log ++ Entry.received x m :: rs =
        (entries inc.log ++ [Entry.received x m]) ++ rs := by simp
    have hestp : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
      rw [TcpLayerTopDataRfc.proj_append]; exact hest1
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
    show rtoAfter _ inc.agreed _ = _
    rw [hsplit2, (rto_append_quiet _ _ _ _ hestp hrs).1,
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest_old trivial]
  have hrtt : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    rw [t_rtt, rtoEq]; exact id
  subst hx6 hinc' hl'
  have hout := himp hok
  -- The row produced no new negative advice.
  have hadv : s'.advice_owed = s.advice_owed := by
    show (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed
    cases hs : s.advice_owed
    · rw [hrel.host_queue.advice_owed_sound hs at_ c hslot]; rfl
    · rfl
  obtain ⟨related, stamped, onTime⟩ :=
    arrive_process_step_rel_of_out (s' := s') hrel hR hRows hNB hDue hslot
      (by rw [hest]; trivial) hcs_nm hmatch0 hb hout (by show c.now.val = _; exact hnow)
      rfl rfl rfl rfl rfl rfl hadv rfl rfl hcnt hother hat
  exact ⟨rows', htake, hat, related, stamped, onTime, hrtt⟩

#print axioms take_general_go_slice_react

/-! ## The same-ACK host step with the reaction the run records -/

/-- A property of every field but the eight `take_general_go_slice_react`
names follows from those eight. -/
theorem open_fields {P : Fld → Prop} (h1 : P .cong_sync) (h2 : P .ecn_sync) (h3 : P .owed_sync)
    (h4 : P .alive_sync) (h5 : P .ack_allowance_sync) (h6 : P .retrans_sync) (h7 : P .karn_sync)
    (h8 : P .retrans_timer_ge_lastSend) :
    ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync →
      P f := by
  intro f
  cases f <;> intros <;> first | assumption | contradiction


open TcpLayerTopDataGeneralGoSameAck

theorem quietReaction_time {B E : Type} (c c' : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced, e.time = t := by
  intro e he
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at he
  split at he
  · cases he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · cases reduced
    · cases he
    · simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at he
      rw [he]; rfl

/-- `TcpLayerTopDataGeneralGoSameAck.take_general_go_same_ack` on a same-ACK
arrival that starts no fast retransmit (`hquietc`), against the record's log
with `quietReaction` after the receive (no entry when cwnd and ssthresh are
kept, else the congestion record of the row's values and `cwndReduced` when
`reduced`). Proved here: `cong_sync`
(`TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice`, with its
premise `hlatch`), `karn_sync` (`TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet`,
with `hstamps`: the run keeps the timestamp agreement),
`retrans_timer_ge_lastSend` and `ack_allowance_sync` (carried over the
reaction). Named: `hstep` (the reaction's endpoint rules; producer
`TcpLayerTopDataGeneralGoReactCong.same_ack_record_step`, or
`reactionStep_nil` when the reaction is empty), `hecn`, `howed`, `halive`,
`hretrans`, `hrtimer_armed`. -/
theorem take_general_go_same_ack_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the arrival starts no fast retransmit; its reaction is `quietReaction`
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    (reduced : Bool)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced))
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hlatch : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced ≠ [] →
      3 ≤ dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) →
      c.congestion.recovery = .Fast)
    -- the fields of the processed row not proved here, one by one
    (hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, sameUna, sameMax, -, -, -, -, -, -, -, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak
      hurg hce_back hbytes hdata samp hsamp
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes sameUna
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes
  -- `retrans_timer_ge_lastSend` and `ack_allowance_sync` against the arrival alone, carried
  -- over the reaction (`react_frame`, `react_kept`)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer hrtimer_armed
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_ack_allowance_sync (x := x) hmatch0 hft (by rw [hest]; intro h; cases h)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl (by rw [hx]; rfl)
      hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    simpa [proj, hx] using t_est
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced) (quietReaction_quiet c c' c.now.val reduced) hest1
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m])
      ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced).map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hbytes
      oldSynAcked rfl hak hquietc reduced hlatch
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hbytes hak hquietc
      ⟨sameUna, sameMax⟩ (by rw [t_agr])
      (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val reduced e he))
  exact take_general_go_slice_react hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hdisc hce hrst hsyn hack hrfin hfin hverd hurg
    hak hce_back hnet m hlocal hret samp hsamp hfits hfresh _ (quietReaction_quiet c c' c.now.val reduced) (fun e he => quietReaction_time c c' c.now.val reduced e he) hstep hx hinc' hl' hb
    (open_fields hcong hecn howed halive hallow hretrans hkarn hrtimer)

#print axioms take_general_go_same_ack_quiet

/-- `take_general_go_same_ack` on the duplicate ACK that starts fast
retransmit (`hthird`), against the record's log with `lossSuffix` after the
receive (the loss of SND.UNA, the congestion record, `cwndReduced` when
`reduced`). Proved here: the reaction's endpoint rules
(`TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step`), `cong_sync`
(`same_ack_cong_sync_slice_third`, with its premises `hbudget` and
`hfresh_ep`), `karn_sync` (`same_ack_karn_third`), `retrans_timer_ge_lastSend`
and `ack_allowance_sync`. Named: `hecn`, `howed`, `halive`, `hretrans`,
`hrtimer_armed`. -/
theorem take_general_go_same_ack_third {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the arrival is the duplicate ACK that starts fast retransmit; its reaction is `lossSuffix`
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)
    (reduced : Bool)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hfresh_ep : ∀ i ep, i ≤ (entries inc.log).length →
      (lossEpisode inc.agreed ((entries inc.log).take i)).1 = some ep →
      (lossEpisode inc.agreed ((entries inc.log ++ [Entry.received x m]) ++
        [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)])).1 ≠ some ep)
    -- the fields of the processed row not proved here, one by one
    (hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, sameUna, sameMax, -, -, -, -, -, -, -, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hak
      hurg hce_back hbytes hdata samp hsamp
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes sameUna
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hbytes
  -- `retrans_timer_ge_lastSend` and `ack_allowance_sync` against the arrival alone, carried
  -- over the reaction (`react_frame`, `react_kept`)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer hrtimer_armed
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_ack_allowance_sync (x := x) hmatch0 hft (by rw [hest]; intro h; cases h)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl (by rw [hx]; rfl)
      hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    simpa [proj, hx] using t_est
  -- the row after the ACK check carries the congestion values the run leaves
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc2 : TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced =
      TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced := by
    unfold TcpLayerTopDataGeneralGoReact.lossSuffix
    rw [view.2.2.2.2.1]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h3 := hnow
      omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced) := by
    intro q optUrg
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step config.receive_bytes key
      (TcpSegmentRfc.netOf netR) (bufLaw laws) (runsLaw laws) env hmatch0 hest oldSynAcked hrfin hgo
      hseg rfl hverd hack hsyn hfin hak hthird.1 hthird.2.1 hthird.2.2 htime reduced optUrg
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    ((TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced) (lossSuffix_quiet c c' c.now.val reduced) hest1
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m])
      ((TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced).map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hbytes
      oldSynAcked rfl hak hthird reduced hbudget hfresh_ep
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc', ← hc2]
    subst hx
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := none) (reduced := reduced) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hbytes hak
      hthird.1 hthird.2.1 hthird.2.2
  exact take_general_go_slice_react hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hdisc hce hrst hsyn hack hrfin hfin hverd hurg
    hak hce_back hnet m hlocal hret samp hsamp hfits hfresh _ (lossSuffix_quiet c c' c.now.val reduced) (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val reduced) e he).2) hstep hx hinc' hl' hb
    (open_fields hcong hecn howed halive hallow hretrans hkarn hrtimer)

#print axioms take_general_go_same_ack_third

end TcpLayerTopDataGeneralGoSameAckReact
