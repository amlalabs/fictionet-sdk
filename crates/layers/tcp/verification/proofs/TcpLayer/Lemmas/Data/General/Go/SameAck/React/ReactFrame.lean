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
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesKept
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckReact

open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)

/-! # The same-ACK slice with its reaction entries (`TcpLayerTopDataGeneralGoSameAckReact`)

The host step of `TcpEffect.takeGeneral` on the same-ACK slice, against the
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

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## The frame without the old match -/

/-- `TcpLayerTopFrame.Fld.log_frame` for a field other than `retrans_sync`,
without the old match: a field holds for the same row after a log step that
keeps every group of log observers it reads. Every field but `agreed_sync` is
`Fld.log_frame_to`; `agreed_sync` reads the Agreed, which `appendOwn` keeps. -/
theorem react_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (hf : f ≠ .retrans_sync)
    (hk : ∀ o ∈ f.logReads, o.Kept deviceMtu nm l inc l' sfx)
    (h : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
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
  [.names, .live, .owed, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd, .streams,
    .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .pathRoom, .ackAllowance, .settingsRead, .ackSince, .windowProbes,
    .newest, .pfx, .invalidAckAt]

open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj sndState_cwnd txs_cwnd rxs_cwnd) in
open TcpLayerTopDataGeneralGoAdvRow in
open TcpLayerTopTimersTickRtoRmiQuiet in
/-- Quiet entries `es` (an optional urgent report and quiet reaction entries) after any log,
with any host events `rest`, keep every group in `reactKept`. -/
theorem react_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (rest : List (CallsEv Msg)) (es : List (Entry Msg)) (hes : ∀ e ∈ es, QuietEntry e) :
    ∀ o ∈ reactKept, o.Kept deviceMtu nm l inc (l ++ rest) (es.map Ev.entry) := by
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
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, hentries, TcpLayerTopDataGeneralGoLog.lastCall_append_burst _ _ hburst]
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
        (fun t p => ackedStreamOffset_cw true t p inc.agreed) _ _ hws,
      cw_list (maxOfferedEdge inc.agreed)
        (fun _ _ => TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => nomatch h)) _ _ hws⟩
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
    refine ⟨hrecv.1, fun n e _ accepted => by
      simpa only [SentAcksOk, hrecv.2.2.2.2.2.2.2.1] using accepted, fun window offered =>
      offered.quiet (fun e member => ?_) hrecv.1⟩
    obtain ⟨_, rfl⟩ := hws e member
    exact ⟨rfl, rfl⟩
  case ts =>
    rw [cw_list (tsState inc.agreed) (fun t p => tsState_cw true t p inc.agreed) _ _ hws]
    exact ⟨id, fun state stateEq => ⟨state, stateEq, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp only [rxs_cwnd _ _ hws, and_self]
  case pfx => exact ⟨es, rfl⟩
  case windowProbes =>
    have silent : ∀ e ∈ es, WindowSilent e := fun e member => by
      rcases hes e member with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        exact ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩
    exact windowProbes_keptTo_of_silent es rfl hentries silent
  case alive =>
    have silent : ∀ e ∈ es, TcpLayerTopLogKeepAlive.NoSegment e := fun e member => by
      rcases hes e member with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    exact ⟨TcpLayerTopLogKeepAlive.of_noSegment _
        (TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _) _ es silent,
      TcpLayerTopLogKeepAlive.of_noSegment _
        (TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _) _ es silent,
      cw_list (probesAnswered inc.agreed)
        (fun t p => probesAnswered_cw true t p inc.agreed) _ _ hws⟩
  case rto =>
    obtain ⟨kept, sends⟩ : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ es) =
          rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
        ∀ y, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log ++ es) y =
          lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y := by
      cases hE : established inc.agreed inc.proto
      · exact rto_append_quiet_unest _ _ _ _ hE hes
      · exact rto_append_quiet _ _ _ _ hE hes
    refine ⟨kept, TcpLayerRtoWhole.wholeRto_same kept fun e member => ?_, sends⟩
    rcases hes e member with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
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
  case invalidAckAt =>
    intro rb k
    exact TcpLayerTopInv.invalidAckAt_append_nonReceived (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto (proj es)
      (fun e he x hx => by obtain ⟨t, rfl⟩ := hws e he; cases hx)

#print axioms react_kept

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-! ## The host step with the reaction -/

theorem procInc_cons_split (inc : Inc Msg) (e : Entry Msg) (es : List (Entry Msg)) :
    procInc inc (e :: es) = Inc.appendOwn (procInc inc [e]) (es.map Ev.entry) := by
  simp [procInc, Inc.appendOwn, List.append_assoc]

/-- The fields `take_general_go_slice_react` carries over the reaction read only
groups `react_kept` keeps. -/
theorem reads_kept (f : Fld) (h1 : f ≠ .cong_sync) (h2 : f ≠ .ecn_sync) (h3 : f ≠ .karn_sync)
    (h4 : f ≠ .retrans_sync) (h5 : f ≠ .listen_sync) (h6 : f ≠ .syn_recv_listen_carried)
    (h7 : f ≠ .no_pending_obl) (hcubic : f ≠ .cubic_sync) (hsc : f ≠ .stream_closed)
    (h8 : f ≠ .passive_binding_sync) :
    ∀ o ∈ f.logReads, o ∈ reactKept := by
  cases f <;> first | contradiction | decide

end TcpLayerTopDataGeneralGoSameAckReact
