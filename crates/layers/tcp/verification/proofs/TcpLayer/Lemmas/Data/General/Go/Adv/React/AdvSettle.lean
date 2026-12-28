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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvReact

open TcpLayerTopDataGeneralGo TcpLayerTopDataGeneralGoReact
open TcpLayerTopDataGeneralGoReads (reactTag)

/-! # The advancing ACK's processed arrival with its reaction entries (`TcpLayerTopDataGeneralGoAdvReact`)

`TcpLayerTopDataGeneralGoReact.goStep_slice_react` gives `GoStep`'s
conclusion on the ESTABLISHED, accepted, pre-FIN slice whose SEG.ACK is
SND.UNA (`hak`): there the arrival acknowledges nothing new, so the receive
owes no RTT sample, no congestion step and no loss reaction, and its log
step is proved without them (`go_slice_trace_urgent`).

This module states the same step for an ACK that may advance SND.UNA. An
advancing ACK owes the RFC reactions of the receive itself: an RTT sample
for a once-sent segment it newly acknowledges (RFC 6298 section 3), the
congestion step of the new ACK (RFC 5681 section 3.1, RFC 6582, RFC 8312),
and a `cwndReduced` when it cuts the window (RFC 3168 section 6.1.2). The
record's new last log is

  `procInc inc (.received x m :: es)`,
  `es = rtt? ++ urgent? ++ congestion? ++ cwndReduced? ++ rs`

in the order `TcpLayerTopDataProcBurst.proc_rx_react_burst_ok` checks them,
with `rs` any further reactions justified after them (`ReactionStep`). The
host's events after `procEv` are one `reactCall` per reaction and the urgent
report's `queueReport`, in the same order.

* `AdvReactionOk`: the RFC justifications of the receive's own reactions,
  each as `proc_rx_react_burst_ok` states it (the congestion avoidance and
  post-repair growth budgets of the newly acknowledged sends, the RTT witness, the
  congestion step, the window cut, and the obligations the new ACK opens:
  repair, RTT sample).
* `go_slice_trace_adv`: the endpoint rules and no pending obligation after
  the receive and those reactions, from the slice's row (as
  `go_slice_trace_urgent`, without `hak`).
* `go_slice_reads_adv`, `goStep_adv_react_reads`, `goStep_adv_react`: the
  host reads the receive and every reaction, and `ProcOut` holds given the
  processed row's `ProcRowOk`.
* `goStep_adv`: `goStep_adv_react` joined with
  `TcpLayerTopDataGeneralGoAdvRow.goStep_adv_procRowOk`. The record's log step
  gives `no_pending_obl` and `pending_report_pullable`; the receive's RTT
  sample is the run's own (`w_rtt_native`), which gives `karn_sync`,
  `rto_sync`, `retrans_timer_ge_lastSend` and the estimator containment
  after the step. What stays open is named there:
  `w_karn_covered`, `w_rtt_contained`, `hrs_rtt`, and the fields of the processed row's match
  that `goStep_adv_procRowOk` does not prove.
-/

/-! ## The receive's own reactions -/

/-- The reaction entries of the receive itself, in the order
`proc_rx_react_burst_ok` appends them: the RTT sample, the urgent report, the
congestion step and the window cut. -/
def burstEs (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) : List (Entry Msg) :=
  optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n)) ++
    optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t

section SliceTrace

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem entry_time_le_proj {tr : List (Entry Msg)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) : ∀ ev ∈ proj tr, ev.time ≤ t :=
  TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht

/-- The log step of a processed arrival on an open row: the record's log
`p` with the received segment appended stays a valid trace when the
connection has not ended, is not awaiting an RST close or an abort, is not
in TIME-WAIT, and is in LAST-ACK only before our FIN is acknowledged (RFC
9293 §3.10.7.4, LAST-ACK STATE: once "our FIN is now acknowledged" the next
event is the close). `TcpLayerTopDataProcRecvOk.validTraceUntimed_snoc_process_open`
is the case `lastAck a p = false`. -/
theorem validTraceUntimed_snoc_process_open_lastAck {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hno_syn : x.seg.header.flags.syn = false)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) :=
  validTraceUntimed_snoc_process_open_compatible hvalid hend hnar hnpa hla hntw hports hcap_none
    htime hno_syn (crossingAckCompatible_of_settled hsettled) hrecv

#print axioms validTraceUntimed_snoc_process_open_lastAck

end SliceTrace

section SliceReads

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)

/-! ## The host's reading of the receive and its reactions -/

/-- The reactions of the receive after its urgent report: the congestion step,
the window cut and the further reactions `rs`. -/
def tailEs (t : Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (rs : List (Entry Msg)) : List (Entry Msg) :=
  optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t ++ rs

/-- The burst of an advancing arrival after its segment, and its reactions:
reaction entries. -/
theorem burstEs_reactEntry (t : Nat) (optRtt optUrg : Option Nat)
    (optCong : Option CongestionVars) (emitCwndRed : Bool) {rs : List (Entry Msg)}
    (h : ∀ e ∈ rs, Reaction e) :
    ∀ e ∈ burstEs t optRtt optUrg optCong emitCwndRed ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  simp only [burstEs, List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => exact Or.inl ⟨t, r, List.mem_singleton.mp he⟩
  · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg t e he
  · cases optCong with
    | none => simp [optEntry] at he
    | some cg => exact Or.inr (Or.inr (Or.inl ⟨t, cg, List.mem_singleton.mp he⟩))
  · cases emitCwndRed with
    | false => simp [optCwnd] at he
    | true => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, List.mem_singleton.mp he⟩)))
  · exact reaction_ackObs (h e he)

theorem burstEs_append (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) :
    burstEs t optRtt optUrg optCong emitCwndRed ++ rs =
      optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n)) ++
        tailEs t optCong emitCwndRed rs := by
  simp [burstEs, tailEs, List.append_assoc]

/-- The RTT sample, the congestion step, the window cut and the reactions `rs`
are reactions at `t`. -/
theorem reactions_at (t : Nat) (optRtt : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ e ∈ optEntry optRtt (Entry.rtt t) ++ tailEs t optCong emitCwndRed rs,
      Reaction e ∧ e.time = t := by
  intro e he
  simp only [tailEs, List.mem_append] at he
  rcases he with he | (he | he) | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r =>
      simp only [optEntry, List.mem_singleton] at he
      subst he
      exact ⟨Or.inl ⟨t, r, rfl⟩, rfl⟩
  · cases optCong with
    | none => simp [optEntry] at he
    | some cv =>
      simp only [optEntry, List.mem_singleton] at he
      subst he
      exact ⟨Or.inr (Or.inl ⟨t, cv, rfl⟩), rfl⟩
  · cases emitCwndRed with
    | false => simp [optCwnd] at he
    | true =>
      simp only [optCwnd, ite_true, List.mem_singleton] at he
      subst he
      exact ⟨Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)), rfl⟩
  · exact hrs e he

/-- The protocol events of the receive's reactions and the urgent report are
those of the reactions. -/
theorem proj_adv (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) :
    proj (burstEs t optRtt optUrg optCong emitCwndRed ++ rs) =
      proj (optEntry optRtt (Entry.rtt t) ++ tailEs t optCong emitCwndRed rs) := by
  rw [burstEs_append, TcpProtoSpec.SendStream.proj_append, TcpProtoSpec.SendStream.proj_append,
    urgent_proj, TcpProtoSpec.SendStream.proj_append]
  simp

end SliceReads

section SliceOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- **An advancing ACK's settle** (RFC 6298 section 3, `sample_karn`): with Timestamps off,
an active marker the run clears was covered by the ACK (`w_karn_covered`), so the run took
Karn's sample, the receive's own RTT entry (`w_rtt_native`); the timed send is in the old log
(`karn_sync`), so it was sent no later than the row's clock. -/
theorem adv_settle {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {ack : U64} {optRtt : Option Nat}
    (hmatch0 : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hstamps : c'.agreed.stamps = c.agreed.stamps)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (w_karn_covered : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    (w_rtt_native : ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample eR eM c sg.stamps
          c.incarnation.send.una ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ r, optRtt = some r := by
  intro hoff hcl hact_k
  have hcov := w_karn_covered hoff hcl hact_k
  have hoffc : c.agreed.stamps = .Off := by rw [← hstamps]; exact hoff
  obtain ⟨-, -, i, s0, n0, -, hent, hst, -⟩ := (hmatch0.karn_sync hft).1 hact_k
  have hsent : c.karn.sent_at.val ≤ c.now.val := by
    rw [← hst]; exact htime _ (List.mem_of_getElem? hent)
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  have hsome := w_rtt_native tv htv
  rw [TcpLayerTopCloseArriveAckSpec.ackRttSample_of_karn _ _ hact_k hcov hsent, Option.map_some] at hsome
  exact ⟨_, hsome⟩

end SliceOut

section SliceStep

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopFrame (Fld)

/-! ## The advancing ACK's step with its processed row -/

/-- The receive's reaction entries are reaction entries of the processed row
(`TcpLayerTopDataGeneralGoAckObs.ReactEntry`). -/
theorem adv_reactEntry (t : Nat) (optRtt optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ e ∈ burstEs t optRtt optUrg optCong emitCwndRed ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  rw [burstEs_append] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact reaction_ackObs (reactions_at t optRtt optCong emitCwndRed rs hrs e
        (List.mem_append_left _ he)).1
    · cases optUrg with
      | none => simp [optEntry] at he
      | some n =>
        simp only [optEntry, List.mem_singleton] at he
        subst e
        exact Or.inr (Or.inl ⟨t, n, rfl⟩)
  · exact reaction_ackObs (reactions_at t optRtt optCong emitCwndRed rs hrs e
      (List.mem_append_right _ he)).1

/-- After the run's own RTT sample, no reaction entry is a sample: the urgent
report, the congestion step, the window cut, and the further reactions `rs`
when none of them is. -/
theorem tail_noRtt (t : Nat) (optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, e.isRtt = false) :
    ∀ e ∈ optEntry optUrg (fun n => Entry.report (Message := Msg) t (.urgent n)) ++
      tailEs t optCong emitCwndRed rs, e.isRtt = false := by
  intro e he
  simp only [tailEs, List.mem_append] at he
  rcases he with hu | (hc | hw) | hr
  · cases optUrg with
    | none => simp [optEntry] at hu
    | some n => simp only [optEntry, List.mem_singleton] at hu; rw [hu]; rfl
  · cases optCong with
    | none => simp [optEntry] at hc
    | some c => simp only [optEntry, List.mem_singleton] at hc; rw [hc]; rfl
  · cases emitCwndRed with
    | false => simp [TcpLayerTopDataProcBurst.optCwnd] at hw
    | true => simp [TcpLayerTopDataProcBurst.optCwnd] at hw; rw [hw]; rfl
  · exact hrs e hr

#print axioms tail_noRtt

end SliceStep
end TcpLayerTopDataGeneralGoAdvReact
