import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Data.General.Go.Take
import TcpLayer.Lemmas.Data.General.Go.Host.Take
import TcpLayer.Lemmas.Data.General.Go.Host.Match
/-! # The same-ACK slice with its reaction entries (`TcpLayerTopDataGeneralGoSameAckReact`)

The host step of `Tcp.take_general` on the same-ACK slice, against the
record's log with the arrival and the reaction the run records appended: a
third duplicate ACK starts fast retransmit (`lossSuffix`), and a duplicate
ACK that starts none can still change cwnd, ssthresh or the ECN reduction
window (`quietReaction`). The host steps that use it, with the fields of the
processed row proved, are in `TcpLayerTopDataGeneralGoSameAckFields`.

* `QuietReact`: a congestion record, `cwndReduced` or a loss detection (a
  reaction entry other than an RTT sample or a report). `quietReaction` and
  `lossSuffix` are lists of them.
* `react_kept`: appending such entries keeps every group of log observers
  except the congestion, ECN, Karn, stall and LISTEN ones.
* `Fld.react_frame`: a field other than `retrans_sync` holds after a log
  step that keeps every group it reads: `TcpLayerTopFrame.Fld.log_frame_to`,
  and `agreed_sync` as in `Fld.log_frame` (only `retrans_sync` reads the old match).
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

/-- A quiet reaction entry or an urgent report: what a same-ACK arrival that
starts no fast retransmit appends after its `.received` entry (the optional
urgent report of a segment with URG, then the quiet reaction). -/
def QuietEntry (e : Entry Msg) : Prop :=
  QuietReact e ∨ ∃ t n, e = .report t (.urgent n)

theorem quietEntry_react {e : Entry Msg} (h : QuietEntry e) :
    TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  rcases h with h | h
  · exact quietReact_react h
  · exact Or.inr (Or.inl h)

theorem quietEntry_burst {e : Entry Msg} (h : QuietEntry e) : BurstEntry e :=
  TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (quietEntry_react h)

/-- The optional urgent report and a quiet reaction after it are quiet entries. -/
theorem urgent_quiet_entries (t : Nat) (u : Option Nat) (rs : List (Entry Msg))
    (hrs : ∀ e ∈ rs, QuietReact e) :
    ∀ e ∈ TcpLayerTopDataProcBurst.optEntry u
        (fun n => Entry.report (Message := Msg) t (.urgent n)) ++ rs, QuietEntry e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · cases u with
    | none => rw [TcpLayerTopDataProcBurst.optEntry_none] at he; cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      exact Or.inr ⟨t, n, he⟩
  · exact Or.inl (hrs e he)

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

theorem urgentEndOffset_append_quiet (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietEntry e) :
    urgentEndOffset (tr ++ es) = urgentEndOffset tr :=
  TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react tr es (fun e he => quietEntry_react (hes e he))

theorem sendStream_append_quiet (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietEntry e) :
    sendStream (tr ++ es) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append, (List.filterMap_eq_nil_iff (l := es)).mpr ?_]
  · simp
  intro e he
  rcases hes e he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl

theorem written_append_quiet (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietEntry e) :
    written (tr ++ es) = written tr := by
  unfold written
  rw [sendStream_append_quiet tr es hes]

theorem sentNew_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, QuietEntry e) : sentNew a (tr ++ es) = sentNew a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    rw [← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ e
      (by
        rcases hes e (List.mem_append_right _ List.mem_cons_self) with
          (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> intro s m h <;> cases h)]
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

/-- The RTO observers do not move across quiet entries after an
established log: none is an RTT sample, a cleared sample, a timer expiry or
a send. -/
theorem rto_append_quiet (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hest : established a (proj tr) = true) (hes : ∀ e ∈ es, QuietEntry e) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr ∧
      ∀ y, lastSend p a (tr ++ es) y = lastSend p a tr y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    have hw : ∀ e' ∈ w, QuietEntry e' := fun e' he' => hes e' (List.mem_append_left _ he')
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih hw
    have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e' he' => quietEntry_react (hw e' he'))
    have hestw : established a (proj (tr ++ w)) = true := by
      rw [TcpLayerTopDataRfc.proj_append]
      unfold established
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
      exact hest
    rw [← List.append_assoc]
    refine ⟨?_, fun y => ?_⟩
    · rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hestw
        (by rcases he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial), ih1]
    · rw [TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ _
        (by rcases he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial)
        (by rcases he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial), ih2]

/-- The RTO observers do not move across quiet entries after a log that is not established: the
entries' events are `cwndReduced` alone, so the log stays unestablished and RFC 6298 section
5.7's re-initialisation does not fire. -/
theorem rto_append_quiet_unest (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hun : established a (proj tr) = false) (hes : ∀ e ∈ es, QuietEntry e) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr ∧
      ∀ y, lastSend p a (tr ++ es) y = lastSend p a tr y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    have hw : ∀ e' ∈ w, QuietEntry e' := fun e' he' => hes e' (List.mem_append_left _ he')
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih hw
    have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj
      (fun e' (he' : e' ∈ w ++ [e]) => quietEntry_react (hes e' he'))
    have hunwe : established a (proj ((tr ++ w) ++ [e])) = false := by
      rw [List.append_assoc, TcpLayerTopDataRfc.proj_append]
      unfold established
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
      exact hun
    rw [← List.append_assoc]
    refine ⟨?_, fun y => ?_⟩
    · have hstep : rtoAfter p a ((tr ++ w) ++ [e]) = rtoAfter p a (tr ++ w) := by
        unfold rtoAfter
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold rtoStep
        dsimp only
        rw [hunwe]
        simp only [Bool.and_false, Bool.false_and]
        rcases he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
      rw [hstep, ih1]
    · rw [TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ _
        (by rcases he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial)
        (by rcases he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial), ih2]

/-! ## The frame without the old match -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `TcpLayerTopFrame.Fld.log_frame` for a field other than `retrans_sync`,
without the old match: a field holds for the same row after a log step that
keeps every group of log observers it reads. Every field but `agreed_sync` is
`Fld.log_frame_to`; `agreed_sync` reads the Agreed, which `appendOwn` keeps. -/
theorem react_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (hf : f ≠ .retrans_sync)
    (hk : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx)
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
  cases hs : f.swapFrames
  case true =>
    exact f.log_frame_to (l := l) (inc := inc) (inc' := Inc.appendOwn inc sfx) hs rfl rfl
      (fun o ho => hk o ho) h
  case false =>
    cases f
    case retrans_sync => exact absurd rfl hf
    case agreed_sync =>
      simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, Obs.Kept, keptOf] at hk
      simpa only [Fld.holds, appendOwn_agreed, hk] using h
    case syn_ack_ts_offer =>
      have ks := hk .syns (by decide)
      simp only [Obs.Kept, keptOf] at ks
      obtain ⟨e1, e2, -⟩ := ks
      dsimp only [Fld.holds] at h ⊢
      intro hft hu hns hsyn syn hpi
      rw [appendOwn_start, appendOwn_agreed]
      rw [e1] at hsyn
      rw [TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq e2] at hpi
      obtain ⟨pre, e, hf, hv⟩ := h hft hu hns hsyn syn hpi
      exact ⟨pre, e, by rw [appendOwn_entries]; exact TcpLayerTopInv.synTaken_find_append hf, hv⟩
    case unacked_rx_le =>
      have kr := hk .rxProc (by decide)
      simp only [Obs.Kept, keptOf] at kr
      obtain ⟨e1, -⟩ := kr
      dsimp only [Fld.holds] at h ⊢
      exact TcpLayerTopInv.unackedRxLe_quiet h id id
        (fun _ => ⟨appendOwn_agreed inc sfx, Nat.le_refl _, Nat.le_refl _⟩)
        (proj (entries sfx)) (appendOwn_proto inc sfx)
        (TcpLayerTopInv.unacked_quiet_of_rxProc (appendOwn_proto inc sfx) e1)
    all_goals exact absurd hs (by decide)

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
    .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .pathRoom, .ackAllowance, .settingsRead, .ackSince, .probeLatch,
    .newest]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj sndState_cwnd txs_cwnd rxs_cwnd) in
open TcpLayerTopDataGeneralGoAdvRow in
open TcpLayerTopTimersTickRtoRmiQuiet in
/-- Quiet entries `es` (an optional urgent report and quiet reaction entries) after any log,
with any host events `rest`, keep every group in `reactKept`. -/
theorem react_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (rest : List (CallsEv Msg)) (es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietEntry e) :
    ∀ o ∈ reactKept, o.Kept nm l inc (l ++ rest) (es.map Ev.entry) := by
  have hreact : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietEntry_react (hes e he)
  have hburst : ∀ e ∈ es, BurstEntry e := fun e he => quietEntry_burst (hes e he)
  have hws : CwndOnly (proj es) := cwndOnly_proj hreact
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, TcpLayerTopDataGeneralGoLog.entries_map_entry]
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = inc.proto ++ proj es := by
    rw [appendOwn_proto, TcpLayerTopDataGeneralGoLog.entries_map_entry]
  have hnoOpen : ∀ e ∈ es.map Ev.entry, e.isOpen = false := by
    intro e he
    obtain ⟨entry, member, rfl⟩ := List.mem_map.1 he
    rcases hes entry member with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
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
  case settingsRead =>
    exact settingsReads_append_noSettings inc.agreed inc.agreed inc.start.isReopened
      inc.start.isReopened (entries inc.log) es
      (fun e he => by
        rcases hes e he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl)
  case live =>
    refine ⟨by rw [ended_cwnd _ _ hws]; exact id, by rw [awaitingRstClose_cwnd _ _ hws]; exact id,
      ?_, by rw [hcalls.2.1]; exact id,
      by rw [connectionLive_react _ _ _ _ hreact]; exact id⟩
    exact pendingAbort_append_cwnd _ _ _ hws
  case owed => exact owedReplies_cwnd _ _ _ hws
  case ackSince =>
    exact readSinceAck_append (fun e he => by
      rcases hes e he with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl)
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
  case probeLatch =>
    rw [cw_list (probeLatched inc.agreed) (fun t p => by
      show probeLatched inc.agreed (p ++ [.cwndReduced t]) = probeLatched inc.agreed p
      exact probeLatched_snoc_of _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h)) _ _ hws]
    exact id
  case alive =>
    exact ⟨cw_list (keepAlivesUnanswered inc.agreed)
        (fun t p => keepAlivesUnanswered_cw true t p inc.agreed) _ _ hws,
      cw_list (lastKeepAliveTime inc.agreed)
        (fun t p => lastKeepAliveTime_cw true t p inc.agreed) _ _ hws,
      cw_list (probesAnswered inc.agreed)
        (fun t p => probesAnswered_cw true t p inc.agreed) _ _ hws⟩
  case rto =>
    cases hE : established inc.agreed inc.proto
    · exact rto_append_quiet_unest _ _ _ _ hE hes
    · exact rto_append_quiet _ _ _ _ hE hes
  case pathRoom =>
    intro old e member time mtu kind
    rcases List.mem_append.mp member with previous | reduced
    · exact old e previous time mtu kind
    · obtain ⟨t, rfl⟩ := hws e reduced
      rcases kind with impossible | impossible <;> cases impossible
  case ackAllowance =>
    exact cw_list (ackAllowance inc.agreed) (fun t p => ackAllowance_cw true t p inc.agreed) _ _ hws
  case newest =>
    intro y newest
    rwa [TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _
      (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl)] at newest

#print axioms react_kept

/-! ## The processed row with the reaction -/

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- `ProcRowOk` of the processed row on the same-ACK slice for the record's log
with quiet reaction entries `es` after the arrival (`hes`), and their host
events after `procEv`, with every field of the match except three a named
premise. Those three are proved for the arrival alone and carried over the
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
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    {rest : List (CallsEv Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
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
    -- the record's new last log
    (hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
    (hes : ∀ e ∈ es, QuietEntry e)
    (hinc' : inc' = procInc inc (Entry.received x m :: es))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    -- the fields of the processed row's match other than `ts_sync`, `ack_timer_unacked`
    -- and `snd_sync`
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    -- at SND.UNA = ISS (the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left), `snd_sync` of the
    -- processed row against the log with the arrival alone
    (hsndIss : c.send.una = c.send.iss → Fld.snd_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]))
    -- the other clauses of `ProcRowOk`
    (h_gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
    g.val ≤ c'.generation.val)
    (h_cold_mask_sound : ColdMaskSound c')
    (h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None)
    (h_live_no_close_report : c'.state ≠ .Closed →
    c'.reports.close = conn.CloseReport.None)
    (h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (h_retrans_limits_wf : c'.retrans.r2_syn_ms = 180000#u64)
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
      c'.recv_buffer.len = 0#usize ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .SynSent →
      c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
      c'.send.max.val ≤ c'.send.iss.val + 1 ∧
      c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      c'.early.len = 0#usize))
    (h_rto_range : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000)
    (h_timers :
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s.clock c' ∧
      (c'.state = .TimeWait →
        c'.timers.time_wait.val =
          min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.incarnation.tw_at_far =
          decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
      (1000 ≤ c'.rtt_config.minimum.val ∧
        c'.rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64,
            minimum := 1000#u64, maximum := some 60000#u64 }))
    (h_send_max_le_buf : c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (h_slot_wf : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv_buffer ∧
      RingWf (bufLaw laws) c'.send_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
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
        (c'.send.max.val - c'.send.una.val + finRoom c'.send.fin ≤ 1073741826 ∧ sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val) ∧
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
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0))
    (h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
    RowReadyOrDeferred c')
    -- for `unacked_rto_armed`: the host clock does not go back, the row's clock is at
    -- most the host's, and a row ready to send or deferred stays so
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (priorHold : EcnHoldClock c s.clock)
    (keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hready : RowReadyOrDeferred c → RowReadyOrDeferred c')
    -- the persist half of `zwp_armed` (SND.UNA = SND.NXT)
    (h_zwp_persist : ∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
    0 < c'.send_buffer.len.val →
    c'.send.una = c'.send.next →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_fin_queued_progress : c'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred c' ∨
    c'.send.una.val < c'.send.max.val ∨
    TcpLayerTopInv.QueuedOutputTimer c' s'.clock)
    (h_fin_queued_ready : c'.send.fin = conn.Fin.Queued →
    c'.send.una = c'.send.max → c'.send_buffer.len = 0#usize →
    c'.ecn.timer_hold = false →
    RowReadyOrDeferred c')
    (h_unsent_progress : HasFourTuple c'.state →
    c'.state ≠ .SynSent →
    0 < c'.send_buffer.len.val →
    c'.send.una = c'.send.max →
    RowReadyOrDeferred c' ∨
    TcpLayerTopInv.QueuedOutputTimer c' s'.clock)
    (h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true)
    (h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened →
    c'.reports.pending = true ∧ s'.reports_owed = true) :
    ProcRowOk mem laws config key s' l' at_ c' inc' := by
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_us := (hwf.connected hft).una_since
  have o_os := (hwf.connected hft).outstanding_since
  have o_lh := (hwf.connected hft).last_heard
  have hroom := (hwf.connected hft).window_storage
  have o_ps := (hwf.connected hft).probe_since
  have o_kam := hwf.keep_alive_ms_ok
  have o_utm := hwf.user_timeout_ms_ok
  have o_iff := hwf.idle_off_iff
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  obtain ⟨t1, t2, t3, t4⟩ := h_timers
  have hts := go_slice_ts_sync (bufLaw laws) (runsLaw laws) (l' := l') (nm' := slotRecordId at_ c')
    (bts := bts)
    env hmatch0 hwf.recv_ring hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack
    hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp m
  obtain ⟨a1, a2⟩ := goStep_slice_ack_armed (s' := s') hRows hDue hslot hcs_nm hmatch0 env hrecv
    hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
    hfin hverd hce_back hbytes hdata samp hsamp m
  obtain ⟨-, -, k_una, k_next, k_now, h'st, h'tw, h'twf, h'wake, hsend, k_iss, k_max, k_buf, k_fin, k_rtt,
    k_ro, -, k_rt, k_us, k_ps, k_os, k_idle, k_kam, k_utm, k_off, k_on, _⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
      hgeometry hfin hverd hnoadv hbytes o_kam o_utm o_iff o_os
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) (by rw [hcs_nm]; simp) hmatch0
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
          c'.user_timeout_at.val = userTimeoutDeadline c') ∧
        KaOwedDue c') := by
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
          (fun hon => by rw [k_idle, hid] at hon; cases hon), KaOwedDue.of_no (e_kao.trans f_kao)⟩⟩
    | On =>
      obtain ⟨e_kao, -, -, hcl⟩ := k_on hid
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff => by rw [k_idle, hid] at hoff; cases hoff),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩, KaOwedDue.of_no e_kao⟩⟩
  have hfar60 : 60000 < seq.FAR.val := by unfold seq.FAR; decide
  have hreact : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietEntry_react (hes e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  subst hx
  -- `snd_sync` against the log with the arrival alone: `go_snd_sync` past our SYN, `hsndIss` at
  -- SND.UNA = ISS
  have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
      (slotRecordId at_ c') c' (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m]) := by
    by_cases hui : c.send.una = c.send.iss
    · exact hsndIss hui
    have hsa : c.send.iss.val < c.send.una.val := by
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      have := env.iss_le_una
      omega
    have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest)
      (by rw [hcs_nm]; simp) hmatch0 hsa env.una_le_max
    dsimp only [Fld.holds]
    exact TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (bufLaw laws) (runsLaw laws) env
      hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
  -- the log with the arrival alone (`inc1`, `l1`) and the reaction after it
  have hsplit : procInc inc (Entry.received
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m ::
        es) =
      Inc.appendOwn (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
        (es.map Ev.entry) := by
    simp [procInc, Inc.appendOwn, List.append_assoc]
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
    (procInc inc [Entry.received
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m])
    rest es hes
  have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m :: rest =
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp) m]) ++
      rest := by
    simp
  -- the earliest outstanding octet: the reaction adds only `cwndReduced` events
  have hEO : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
      TcpProtoSpec.earliestOutstanding inc.agreed inc.proto := by
    obtain ⟨heq, -⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
      (bufLaw laws) (runsLaw laws) hmatch0 hest hiss_max (fun four sent => by
        have h := hsnd1
        dsimp only [Fld.holds] at h
        exact ⟨(h four sent).1, (h four sent).2.1, (h four sent).2.2.1⟩)
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [← heq, hinc', hsplit, appendOwn_proto, TcpLayerTopDataGeneralGoLog.entries_map_entry,
      appendOwn_agreed]
    exact cw_list (TcpProtoSpec.earliestOutstanding _)
      (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.earliestOutstanding_cw true t p _) _ _ hws
  have h_hold_clock : EcnHoldClock c' s'.clock :=
    ack_hold_source_at_host
      (TcpLayerTopDataGeneralGoHost.go_slice_hold_source (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs
        hroom hle (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes)
      priorHold hft (by rcases hest with e | e | e <;> rw [e] <;> exact conn.State.noConfusion)
      o_rhi h_rto_range.2 hclk hnow' (by rw [k_now]; exact hnow')
  have h_unacked_rto_armed : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto =
        some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock c' s'.clock) := by
    intro t0 ht0
    rw [hEO] at ht0
    obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ c inc t0 hact ht0
    refine ⟨by rw [k_una, k_max]; exact hlt, ?_⟩
    rcases k_rt.1 with hk | hk
    · rcases hdisj with h | h | h
      · exact Or.inl (hready h)
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (h.of_frame (by rw [k_rtt]) keepHold hclk))
    · rcases rto_deadline_armed c with h | h
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (Or.inl (by rw [k_rtt]; omega)))
  -- `unacked_retransmit_armed`: SND.UNA and SND.MAX as they were; the timer kept or rearmed
  have h_unacked_retransmit_armed : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen := by
    intro hlt
    rw [k_una, k_max] at hlt
    rcases k_rt.1 with hk | hk
    · rcases hDue.unacked_retransmit_armed at_ c inc hact hlt with h | h | hl
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [k_rtt]) keepHold hclk))
      · rcases hest with e | e | e <;> rw [e] at hl <;> cases hl
    · rcases rto_deadline_armed c with h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [k_rtt]; omega)))
  -- the retransmission half of `zwp_armed`
  have h_zwp_rto : c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock c' s'.clock := by
    intro hlt
    have w_nm := (hwf.connected hft).next_le_max
    obtain ⟨-, hold⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
      (bufLaw laws) (runsLaw laws) hmatch0 hest hiss_max (fun four sent => by
        have h := hsnd1
        dsimp only [Fld.holds] at h
        exact ⟨(h four sent).1, (h four sent).2.1, (h four sent).2.2.1⟩)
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
            (fun o ho => hkept o (by
              simp only [Fld.logReads, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl <;> decide))
            hsnd1
        · exact hfields f hf1 hf2 hf3
  have h_est_recv_fin := (TcpLayerTopDataGeneralGoHost.go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0
    env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp hsamp l' inc').1
  subst hinc' hl'
  exact {
    gen_mono := h_gen_mono
    cold_mask_sound := h_cold_mask_sound
    live_no_reset := h_live_no_reset
    live_no_close_report := h_live_no_close_report
    est_fin_none := fun h' => by rw [k_fin]; exact hRows.est_fin_none at_ c hslot (h'st.symm.trans h')
    est_recv_fin := fun _ => h_est_recv_fin
    rx_shift_eq := h_rx_shift_eq
    retrans_limits_wf := h_retrans_limits_wf
    syn_una_iss_sync := fun _ => by
      refine ⟨(fun h => by
        rw [h'st] at h
        rcases h with h | h <;> rcases hest with e | e | e <;> rw [e] at h <;> cases h), fun h => ?_⟩
      rw [k_una, k_iss] at h
      rw [h'st]
      exact (hRows.syn_una_iss_sync at_ c hslot hft).2 h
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
      obtain ⟨a, b⟩ := hNB.time_wait_only at_ c hslot (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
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
    active_open_syn_due := fun hss => by
      rw [h'st] at hss; rcases hest with e | e | e <;> rw [e] at hss <;> cases hss
    ack_deadline_armed := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react hreact
      (fun e he => List.mem_append.mpr (by
        rcases List.mem_append.mp he with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr List.mem_cons_self)) a1
    ecn_hold_clock := h_hold_clock
    fresh_isn := FreshIsnClock.of_takes_text (by rw [h'st]; exact hest)
    unacked_rto_armed := h_unacked_rto_armed
    unacked_retransmit_armed := h_unacked_retransmit_armed
    zwp_armed := fun b hb hlen =>
      ⟨fun he => (h_zwp_persist b hb hlen he).imp id (fun h => h.imp id (fun near => Or.inr (Or.inl near))),
        h_zwp_rto⟩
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
        rcases hest with e | e | e <;> rw [e] at this <;> cases this }

#print axioms same_ack_procRowOk_react

/-! ## The host step with the reaction -/

theorem procInc_cons_split (inc : Inc Msg) (e : Entry Msg) (es : List (Entry Msg)) :
    procInc inc (e :: es) = Inc.appendOwn (procInc inc [e]) (es.map Ev.entry) := by
  simp [procInc, Inc.appendOwn, List.append_assoc]

/-- The fields `take_general_go_slice_react` carries over the reaction read only
groups `react_kept` keeps. -/
theorem reads_kept (f : Fld) (h1 : f ≠ .cong_sync) (h2 : f ≠ .ecn_sync) (h3 : f ≠ .karn_sync)
    (h4 : f ≠ .retrans_sync) (h5 : f ≠ .listen_sync) (h6 : f ≠ .syn_recv_listen_carried)
    (h7 : f ≠ .no_pending_obl) (hcubic : f ≠ .cubic_sync) (hsc : f ≠ .stream_closed) :
    ∀ o ∈ f.logReads, o ∈ reactKept := by
  cases f <;> first | contradiction | decide

open TcpLayerTopDataGeneralGoHost
open TcpLayerTopDataGeneralGoLog (procInc)

/-- The same-ACK slice of `GoStep` from the host's take call, with quiet reaction
entries `rs` after the arrival. The host `s` meets `TcpTopRel`;
`Tcp.take_general` runs on octets that decode to `sg` and select the
ESTABLISHED row `c` in slot `at_`, `arrive_open_with` reaches
`arrive_open_general_with` (`hroute`), and the segment carries <ACK> but no
RST, SYN, FIN or URG, is accepted, acknowledges SND.UNA, and
`arrive_ack_with` answered `Go`. Then the call answers `.Row at_`, and the
host with the processed row `c'` written back meets `TcpTopRel` against the
log with the step's events, on time: the record's new last log is
`procInc inc (.received x m :: rs)` and the host's events are `procEv` and
one `reactCall` per entry of `rs`. `hrs`, `hrt`: each entry is a congestion
record, `cwndReduced` or a loss detection at the call's clock; `hstep`: the
reaction is justified after the receive (`TcpLayerTopDataGeneralGoReact.ReactionStep`).
The fields of the processed row's match that follow from the run and the old
row are proved here against this log (`go_slice_match_fields` for the arrival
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
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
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
    (hingress : Lookup.discardsIngress arv = false)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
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
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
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
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: rs))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync → f ≠ .last_send_rto →
      f ≠ .kept_fin_backed → f ≠ .early_fin_below_edge → f ≠ .tw_retransmit_clear → f ≠ .settings_reads → f ≠ .crossing_offers →
      f ≠ .syn_recv_crossing_offer → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (contained : TcpLayerTopRowRecovery.RtoEst c inc)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y)) :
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
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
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
    have hle := (hwf.connected hft).next_le_edge
    have hedge := (hwf.connected hft).edge_lt_limit
    exact go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env hwf.recv_ring
      hwf.early_runs hle (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hverd) hbytes
  obtain ⟨hready, t_st, t_agr, t_reset, -, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_fin, t_len, t_un, t_nm, -, -, -, -, t_iss, t_una, -, -, t_rtt, -, -, -, -, -, t_est'⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) hfin (Or.inl hverd) hnoadv
    (fun h _ => hce_back h) hbytes hdata samp hsamp
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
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
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive (by rw [hest]; trivial) arv hingress
  obtain ⟨c5, c6, -, -, hearly, hkept, hout⟩ := TcpLayerTopDataGeneralGoReact.goStep_slice_react (s' := s')
    (hcompat := TcpLayerTopDataGeneralGo.crossingAckCompatible_of_textIss hRows hslot env hmatch0 (Or.inl hest) hkiss)
    (Secret := Unit) (cfgOf := fun _ => tcpLocalConfigOf config.receive_bytes key) (secret := ())
    (traceNet := TcpSegmentRfc.netOf netR) (tolPpm := 0)
    hrel hR hRows hslot hcs_nm hmatch0 env hnow_t hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (fun k => absurd k hnoKept) hfin (Or.inl hverd) hurgp hnoadv (fun h _ => hce_back h) hbytes
    hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch hfresh rs (fun e he => ⟨quietReact_reaction (hrs e he), hrt e he⟩) hstep
    hsettle hloss
  have noFinKept : keptPeerFin c6 = none := by
    rw [← hkept]
    exact TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin hfin0 (Or.inl hverd) hbytes hnoKept
  simp only [noFinKept, Option.toList, List.append_nil] at hout
  have mask : (sg.flags &&& arrive.URG) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
      (by rw [← hseg.flags]; exact hurg)
  have hnone : TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = none := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport TcpLayerTopDataGeneralGoTextUrg.urgentNotify
    simp [mask]
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp := by
    rw [hx, hearly]
  have hx6' : x = openRx c c.now.val (List.map (fun b => UInt8.ofNat b.val) bytes.val) arv
      .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp := hx6
  rw [← hx6'] at hout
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
  have hfields1 := go_slice_match_fields (hkiss := Or.inl hkiss) (inc' := procInc inc [Entry.received x m])
    (l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]) hRows hdec hsg hslot (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hgo hrun
    hmatch0 env harv hdisc hce hrst hsyn hack hrfin (Or.inl hnoKept)
    (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
    hfin (Or.inl hverd) hnoadv (fun h _ => hce_back h) m samp hsamp
    (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]; exact hx)
    rfl rfl
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    (rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))) rs
    (fun e he => Or.inl (hrs e he))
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
      rw [hest] at state; cases state
    by_cases hlc : f = .syn_recv_listen_carried
    · subst f
      intro state
      rw [t_st] at state
      rw [hest] at state; cases state
    simp only [not_or] at hopen
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopen
    by_cases hcubic : f = .cubic_sync
    · subst f
      apply hfields <;> intro impossible <;> cases impossible
    by_cases hsc : f = .stream_closed
    · subst f
      apply hfields <;> intro impossible <;> cases impossible
    rw [hsplit, hl1]
    exact react_frame f h6 (fun o hor => hkept o (reads_kept f h1 h2 h7 h6 hls hlc ho hcubic hsc o hor))
      (hfields1 f hts hack_timer hsnd ho h1 h2 h3 h4 h5 h6 h7 h8 hcubic hsc)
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
  -- the row clauses the run and the old row give
  have h_pre_sync_clean : (c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize) := by
    rw [t_st]
    exact ⟨(fun hh => by rw [hest] at hh; cases hh),
      (fun hh => by rw [hest] at hh; cases hh),
      (fun hh => by rw [hest] at hh; cases hh)⟩
  have h_receive_shift_sync : HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0) := by
    intro _
    have h0 := hRows.receive_shift_sync at_ c hslot hft
    rw [t_st, t_agr]
    exact h0
  have hncl0 : c.state ≠ .Closed := by rw [hest]; intro hh; cases hh
  have hreset0 := hRows.live_no_reset at_ c hslot hncl0
  have h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None :=
    fun _ => t_reset.trans hreset0
  have h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true :=
    fun hne => absurd (t_reset.trans hreset0) hne
  have h_retrans_limits_wf : c'.retrans.r2_syn_ms = 180000#u64 := by
    rw [t_r2s]; exact hRows.retrans_limits_wf at_ c hslot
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
    fun _ => by rw [t_rep.1]; exact hRows.live_no_close_report at_ c hslot hncl0
  have h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val := by
    rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
  obtain ⟨-, -, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) hfin (Or.inl hverd) (fun h _ => hce_back h) hbytes hdata
    samp hsamp l' inc'
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have oldRtoFloor := (timerWf.connected hft).rto_min
  have oldRtoCap := (timerWf.connected hft).rto_max
  have recvRoom := (timerWf.connected hft).window_storage
  have rtoRange := go_slice_rto_range (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes oldSynAcked (hNB.rtt_min_floor at_ c hslot).2 oldRtoFloor oldRtoCap
  obtain ⟨persist, persistWake, -, -, state, nowEq, configEq⟩ :=
    go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes s.clock (hNB.persist_at_una at_ c inc hactive)
  have persistFloor : c'.timers.persist ≠ seq.FAR →
      ∃ t, t ≤ c'.now.val ∧ min (t + 1) seq.FAR.val ≤ c'.timers.persist.val := by
    intro finite
    have kept := persist.resolve_right finite
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc hactive oldFinite
    exact ⟨t, by rw [nowEq]; exact before, by rw [kept]; exact floor⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have hok : ProcRowOk mem laws config key s' l' at_ c' inc' :=
    same_ack_procRowOk_react (s' := s') hR hRows hNB hDue hslot hcs_nm hmatch0 env hrecv0 hdec hsg
      rfl hrep0 hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
      (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) hnoadv (fun h _ => hce_back h) samp hsamp m
      (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]; exact hx) (fun e he => Or.inl (hrs e he)) hinc' hl' hmatch_fields
      (fun hui => by
        rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui with h | h | h | h <;>
          rw [hest] at h <;> cases h)
      h_gen_mono h_cold_mask_sound
      h_live_no_reset
      h_live_no_close_report
      h_rx_shift_eq h_retrans_limits_wf h_ts_offset_sync h_receive_shift_sync h_pre_sync_clean
      rtoRange ⟨persistFloor, persistWake, (fun tw => by
        rw [state, (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          (Or.inl hest) hgo).eq_of_ne (by rw [hest]; intro e; cases e), hest] at tw
        cases tw),
        (by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot)⟩
      sendSpace h_slot_wf h_owed_conn_replies (by show s.clock.val ≤ c.now.val; omega)
      (by show c.now.val ≤ c.now.val; exact Nat.le_refl _)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) keepHold hready
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by rw [he]; omega))))
      (fun hq => Or.inl (Or.inl (t_fin (by rw [hq]; intro hh; cases hh))))
      (fun hq _ _ _ => Or.inl (t_fin (by rw [hq]; intro hh; cases hh)))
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
    rw [hsplit2, (rto_append_quiet _ _ _ _ hestp (fun e he => Or.inl (hrs e he))).1,
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest_old trivial]
  have hrtt : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    rw [t_rtt, rtoEq]; exact id
  subst hx6 hinc' hl'
  have hout := himp hok (fun _ => hrtt (contained hft))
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

end TcpLayerTopDataGeneralGoSameAckReact
