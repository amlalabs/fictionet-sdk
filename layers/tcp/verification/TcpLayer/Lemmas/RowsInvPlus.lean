import TcpLayer.Lemmas.Row.Recovery
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Reads
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Start
import TcpLayer.Lemmas.Handshake.Conn.Rst.Rows
import TcpLayer.Lemmas.Arrive.Over
/-! # `RowsInv` with the row records carried next to `RowMatchesInc`

`RowsInvPlus` is `RowsInv` together with, for every live row and its
record's last log, the row records that are kept outside `RowMatchesInc`:
`RowRecovery` (NewReno recovery end, Limited Transmit, RTO origin) and
`RowReads` (keep-alive probes, ECN, TIME-WAIT handoff, challenge window).

`TcpTopInvPlus` is `TcpTopInv` with `RowsInvPlus` in its witness, for the
top composition to thread.

Every theorem that establishes or preserves `RowsInv` gets a `Plus`
corollary here: the start (`tcp_new_inv_plus`) and the one-slot step
(`rowsInvPlus_after`), with the row records of the changed row as the extra
input.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery
open TcpLayerTopArriveOver

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

/-- The row records kept outside `RowMatchesInc` for the row `row` against
its last log `inc`: the loss-recovery facts, the row reads, the learned path
and the SACK scoreboard (`lwE`: the law of the row's run storage). -/
def RowRecords {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  RowRecovery row inc ∧ TcpLayerTopRowReads.RowReads row inc ∧
    TcpLayerTopRowPath.RowPathCong row inc ∧ TcpLayerTopRowSack.RowSackCong lwE row inc

/-- The pre-reopen `RowRecords` clauses of a saved `TIME-WAIT` incarnation `sv`
against `prev.log.dropLast` (the clauses not already recorded in `SavedTw` or
`SavedEst`, which supply `sv.state = .TimeWait`, `sv.send.una = sv.send.max`,
`sv.karn.active = false`, and `RtoEst`). -/
structure SavedTwRecords (sv : conn.Incarnation) (prev : Inc Msg) (nowVal : Nat) : Prop where
  probes_zero : sv.probes_unanswered = 0#u8
  no_handoff : sv.retrans.first_handoff = .None
  deferred_none : deferredRtoOrigin prev.agreed (entries prev.log.dropLast) = none
  ecn_off_quiet : sv.agreed.ecn = .Off → sv.ecn.ece_owed = false
  ecn_may_mark : sv.agreed.ecn = .On →
    TcpProtoSpec.ecnMayMark (proj (entries prev.log.dropLast)) = true
  challenge_window : sv.challenge.window_ms.val ≤ nowVal
  challenge_count : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    sv.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf rb k) prev.agreed (entries prev.log.dropLast) sv.challenge.window_ms.val
  probe_seen : sv.retrans.probe_seen = true ↔
    ((withPrefix (proj (entries prev.log.dropLast))).any fun pe => match pe.2 with
      | .sent x => isEffProbe prev.agreed pe.1 x.seg | _ => false) = true
  probe_answered : sv.probe_answered = conn.Answered.Yes → sv.retrans.probe_seen = true
  newreno_sync : sv.send.iss.val < sv.send.max.val →
    (∀ e, newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) = some e →
      e = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.send.una.val ≤ sv.congestion.recover.val + 1 ∧
      (sv.congestion.recover.val + 1 ≤ sv.send.max.val ∨
        (sv.send.una.val = sv.send.max.val ∧ sv.congestion.recover.val = sv.send.una.val ∧
          sv.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) = none →
      sv.congestion.recover.val + 1 < sv.send.una.val)
  limited_sync : established prev.agreed (proj (entries prev.log.dropLast)) = true →
    (lossEpisode prev.agreed (entries prev.log.dropLast)).1 = none →
    dupAcks prev.agreed (entries prev.log.dropLast) < 3 →
    limitedSent prev.agreed (entries prev.log.dropLast) ≤ sv.send_cold.limited_sent.val
  rto_sync : sv.send.iss.val < sv.send.max.val →
    ∀ rp, rtoRecoveryPoint prev.agreed (entries prev.log.dropLast) = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.send.una.val ≤ sv.congestion.recover.val ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val
  last_send_sync : ∀ t0,
    TcpLayerTopRowRecovery.lastTextSendAt (entries prev.log.dropLast) = some t0 →
    t0 ≤ sv.last_send.val
  syn_prefix : ∀ pre, pre <+: entries prev.log.dropLast → ∀ o,
    deferredRtoOrigin prev.agreed pre = some o → o.syn = !(sndState prev.agreed (proj pre)).synAcked
  shift_off : sv.agreed.scaling = .Off → sv.agreed.send_shift.val = 0
  /-- The timer-resent record of the TIME-WAIT incarnation (`RowRecovery.resent_sync`, nothing
  outstanding): the frontier at or below SND.MAX and zero with no SYN sent, no timeout bit, no
  timeout recovery. -/
  resent : sv.send_cold.timer_resent_end.val ≤ sv.send.max.val ∧
    (sv.send.max = sv.send.iss → sv.send_cold.timer_resent_end.val = 0) ∧
    (timerResentPosition prev.agreed (entries prev.log.dropLast) 0).1 = false ∧
    sv.congestion.recovery ≠ .Timeout
  /-- The SACK history of the TIME-WAIT log is empty (SND.UNA = SND.MAX there). -/
  sack_nil : sackedBlocksSinceRto prev.agreed (entries prev.log.dropLast) = []
  /-- The TIME-WAIT incarnation's FIN lies past its ISS (`RowReads.fin_past_iss`). -/
  fin_past_iss : ∀ at' : U64, sv.send.fin = conn.Fin.Sent at' →
    sv.send.iss.val < at'.val ∧ at'.val < sv.send.max.val
  /-- In fast recovery SND.UNA is at most `recover` (`RowReads.fast_una_le`). -/
  fast_una_le : sv.congestion.recovery = .Fast → sv.send.una.val ≤ sv.congestion.recover.val
  /-- cwnd and ssthresh within the largest window (`RowReads.cwnd_le_largest`). -/
  cwnd_le_largest : sv.congestion.cwnd.val ≤ 1073725440 ∧ sv.congestion.ssthresh.val ≤ 1073725440
  /-- ssthresh at least SMSS, and cwnd too outside fast recovery (`RowReads.cwnd_floor`). -/
  cwnd_floor : sv.congestion.mss.val ≤ sv.congestion.ssthresh.val ∧
    (sv.congestion.recovery ≠ .Fast ∨ sv.retrans.probe_at = sv.send.una →
      sv.congestion.mss.val ≤ sv.congestion.cwnd.val) ∧
    (sv.retrans.probe_at = seq.FAR ∨
      sv.send.iss.val < sv.send.una.val ∧ sv.retrans.probe_at.val ≤ sv.send.una.val)
  /-- SMSS is positive (`RowReads.mss_pos`). -/
  mss_pos : 0 < sv.congestion.mss.val
  /-- In fast recovery with ECN on, `recover` is below `reduced_until`
  (`RowReads.fast_recover_lt_ru`). -/
  fast_recover_lt_ru : sv.agreed.ecn = conn.Ecn.On → sv.congestion.recovery = .Fast →
    sv.congestion.recover.val < sv.ecn.reduced_until.val
  /-- No duplicate ACK counted by the TIME-WAIT log (`RowRecovery.dup_idle`, nothing
  outstanding). -/
  dup_zero : dupAcks prev.agreed (entries prev.log.dropLast) = 0
  /-- Karn's clause of the TIME-WAIT row (`RowRecovery.karn_unsampled`) against its log. -/
  karn_unsampled : TcpLayerTopRowRecovery.KarnUnsampledAt prev.agreed (entries prev.log.dropLast)
    sv.agreed.stamps sv.karn.active sv.karn.seq.val sv.send.una.val sv.send.max.val
  /-- The fast-recovery budget gate's clauses outside fast recovery of the TIME-WAIT row
  (`RowRecovery.fast_gate`): SND.NXT below SND.MAX only with `recover` one below SND.MAX, and
  SACK agreed means repair by the scoreboard. -/
  fast_gate : (sv.send.next ≠ sv.send.max → sv.congestion.recover.val + 1 = sv.send.max.val) ∧
    (sv.agreed.sack = .On → sv.congestion.repair = .Sack) ∧
    (sv.send_cold.limited_credit ≠ 0#u8 → (sv.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0)
  /-- The R1 advice clause of the TIME-WAIT row (`R1Row.advice`, RFC 9293 section 3.8.3 (b))
  against its log. -/
  r1_advice : sv.send.next = sv.send.una →
    3 ≤ retransmissionTimeouts prev.agreed (entries prev.log.dropLast)
      (UInt32.ofNat sv.send.una.val) →
    probesAnswered prev.agreed (proj (entries prev.log.dropLast)) = false →
    TcpLayerTopRowRecovery.AdviceSince prev.agreed (entries prev.log.dropLast)
      (UInt32.ofNat sv.send.una.val)
  /-- The R1 report clause of the TIME-WAIT row (`R1Row.report`) against its log. -/
  r1_report : TcpLayerTopRowRecovery.ReportInStall prev.agreed (entries prev.log.dropLast)
    (UInt32.ofNat sv.send.una.val)
  /-- The probe clock clause of the TIME-WAIT row (`DeferredOriginRowInv.idle_probe_far`). -/
  idle_probe_far : sv.send.una = sv.send.max →
    ((sv.send.window = 0#u64 ∧ sv.retrans.first_handoff = .None) ∨ sv.send.una = sv.send.iss) →
    sv.retrans.probe_since = seq.FAR

theorem SavedTwRecords.mono {sv : conn.Incarnation} {prev : Inc Msg} {n n' : Nat}
    (h : SavedTwRecords sv prev n) (hle : n ≤ n') : SavedTwRecords sv prev n' :=
  { h with challenge_window := Nat.le_trans h.challenge_window hle }

/-- The TIME-WAIT incarnation a reopened SYN-RECEIVED row saved
(`RowsInv.reopen_saved_sync`): its RTT estimator contains the spec's estimate
after the TIME-WAIT log `prev` the reopen left behind, without that log's last
entry (the reopening SYN), as `ReopenBody` reads `prev` (RFC 6298 section 2),
and its pre-reopen `RowRecords` clauses hold (`SavedTwRecords`).
`L` is the row's record. The restored TIME-WAIT row carries this estimator
(`rtoEst_of_saved`). -/
def SavedEst {Bf Rn : Type} (row : conn.Conn Bf Rn) (L : List (Inc Msg)) : Prop :=
  row.state = .SynReceived → row.reopen.from_tw = true →
    ∀ sv pre prev inc, row.reopen.saved = some sv → L = pre ++ [prev, inc] →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp sv.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate ∧
      SavedTwRecords sv prev row.now.val

/-- The records of `row` against its record `L`: the row records against the
last log of `L`, if any (`last`), and the saved TIME-WAIT estimator against
the log before it (`saved`). -/
structure LastRecords {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (L : List (Inc Msg)) : Prop where
  last : ∀ inc, L.getLast? = some inc → RowRecords lwE row inc
  saved : SavedEst row L

/-- Every row in a slot has its records against its record. -/
def RecordsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → LastRecords (runsLaw laws) row (cs (slotRecordId i row))

/-- `RowsInv` with the row records of every live row. -/
def RowsInvPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  RowsInv mem laws config key s cs l ∧ RecordsInv laws s cs

/-- `TcpTopInv` whose witness carries `RowsInvPlus`. -/
structure TcpTopInvPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept       : Kept (tcpHostForm config.receive_bytes key) tcpReading l h
  clock_inv  : ClockInv mem laws config.receive_bytes key s l
  host_queue : HostQueueInv mem laws s l
  witness    : ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInvPlus mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧
    DueInv mem laws s cs l
  no_wire_close : NoWireClose (toHostLog l)
  no_rtt_cleared : NoRttClearLog (toHostLog l)
  open_first : OpenFirstLog (toHostLog l)

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

theorem RowsInvPlus.rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l) :
    RowsInv mem laws config key s cs l := h.1

theorem RowsInvPlus.recovery {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : RowRecovery row inc :=
  ((h.2 i row slot).last inc last).1

theorem RowsInvPlus.reads {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : TcpLayerTopRowReads.RowReads row inc :=
  ((h.2 i row slot).last inc last).2.1

theorem RowsInvPlus.path {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : TcpLayerTopRowPath.RowPathCong row inc :=
  ((h.2 i row slot).last inc last).2.2.1

theorem RowsInvPlus.sack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
  ((h.2 i row slot).last inc last).2.2.2

/-- The plain relation of the carried one. -/
theorem TcpTopInvPlus.toRel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) : TcpTopRel mem laws config key s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue, ⟨cs, reads, rows.1, notBefore, due⟩, H.no_wire_close, H.no_rtt_cleared, H.open_first⟩

/-- The carried relation from the plain one and the row records of its
witness. -/
theorem TcpTopInvPlus.ofRel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopRel mem laws config key s l h)
    (records : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → RecordsInv laws s cs) :
    TcpTopInvPlus mem laws config key s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue,
    ⟨cs, reads, ⟨rows, records cs reads rows⟩, notBefore, due⟩, H.no_wire_close, H.no_rtt_cleared, H.open_first⟩

/-- What a step that names its witness gives besides its obligation: a witness `cs'` of
the grown log `l'` with `RowsInv`, `NotBeforeInv` and `DueInv`, whose records follow from
the old witness `cs`'s. -/
def RecordsStep {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (s' : Tcp M Bf Rn Rw Ow)
    (l' : List (CallsEv Msg)) : Prop :=
  ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
    RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
    DueInv mem laws s' cs' l' ∧ (RecordsInv laws s cs → RecordsInv laws s' cs')

/-- The carried relation after a step that names its witness. -/
theorem TcpTopInvPlus.of_step {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (rel : TcpTopRel mem laws config key s' l' h') (step : RecordsStep mem laws config key s cs s' l')
    (hrec : RecordsInv laws s cs) : TcpTopInvPlus mem laws config key s' l' h' := by
  obtain ⟨cs', reads, rows, notBefore, due, records⟩ := step
  exact ⟨rel.kept, rel.clock_inv, rel.host_queue,
    ⟨cs', reads, ⟨rows, records hrec⟩, notBefore, due⟩, rel.no_wire_close, rel.no_rtt_cleared, rel.open_first⟩

/-- The witness of the carried relation, with its records. -/
theorem TcpTopInvPlus.witness_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key s l h) :
    ∃ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
      RecordsInv laws s cs := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨cs, reads, rows.1, notBefore, due, rows.2⟩

/-- `CallObl` at a named witness `cs`: the call's obligation, and the records step. -/
def CallOblRecords {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes key
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    RecordsStep mem laws config key s cs s' (l ++ es)

/-- `CallObl` from its form at a witness. -/
theorem CallOblRecords.toCallObl {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {q : HostQ}
    (H : CallOblRecords mem laws config key s cs l h now q) :
    TcpLayerTopAssembly.CallObl mem laws config key s l h now q := by
  obtain ⟨x, s', es, call, rel, at_, on, -⟩ := H
  exact ⟨x, s', es, call, rel, at_, on⟩

/-- The `call` obligation over the carried relation. -/
def CallOblPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes key
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    TcpTopInvPlus mem laws config key s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- **The carried call.** A call whose obligation holds at every witness with its
records step holds over the carried relation. -/
theorem callOblPlus_of_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {q : HostQ} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      CallOblRecords mem laws config key s cs l h now q) :
    CallOblPlus mem laws config key s l h now q := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  obtain ⟨x, s', es, call, rel, at_, on, recs⟩ := step cs reads rows notBefore due
  exact ⟨x, s', es, call, TcpTopInvPlus.of_step rel recs records, at_, on⟩

/-! ## Arrivals at a named witness

`ArriveObl` relates every state it reaches (the arrival's, the held unit's
release, the refusal from above, the untaken record's) by `TcpTopRel`.
`ArriveOblRecords` asks the same with each of them reached by a records step
from the witness `cs`, and `ArriveOblPlus` asks it over `TcpTopInvPlus`. -/

/-- `ArriveObl` at a named witness `cs`: every state the arrival relates is
reached by a records step from `s` and `cs`. -/
def ArriveOblRecords {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ArriveOblOver mem config key
    (fun s' l' h' => TcpTopRel mem laws config key s' l' h' ∧ RecordsStep mem laws config key s cs s' l')
    s l h now b

/-- `ArriveObl` from its form at a witness. -/
theorem ArriveOblRecords.toArriveObl {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblRecords mem laws config key s cs l h now b) :
    TcpLayerTopAssembly.ArriveObl mem laws config key s l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => hr.1) H

/-- The `arrive` obligation over the carried relation. -/
def ArriveOblPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ArriveOblOver mem config key (TcpTopInvPlus mem laws config key) s l h now b

/-- `ArriveObl` from its carried form. -/
theorem ArriveOblPlus.toArriveObl {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : ArriveOblPlus mem laws config key s l h now b) :
    TcpLayerTopAssembly.ArriveObl mem laws config key s l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => hr.toRel) H

/-- **The carried arrival.** An arrival whose obligation holds at every witness
with its records steps holds over the carried relation. -/
theorem arriveOblPlus_of_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ArriveOblRecords mem laws config key s cs l h now b) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact ArriveOblOver.mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 records)
    (step cs reads rows notBefore due)

/-- An arrival answered `Done` that took its record, with the step's relation
and records: its obligation at the witness. -/
theorem arriveOblRecords_of_done {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (arr : (tcpTakes mem).arrive s now b = ok (.Done, s'))
    (rel : TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]))
    (step : RecordsStep mem laws config key s cs s' (l ++ es))
    (at_ : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) es)
    (on : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  ⟨.Done, s', arr, trivial,
    Or.inl ⟨es, ⟨rel, step⟩, at_, on, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

/-- A row without a four-tuple (CLOSED, LISTEN) has its row records against any
log: every clause is about a connected row. -/
theorem rowRecovery_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecovery row inc :=
  TcpLayerTopRowRecovery.RowRecovery.ofFields fun f => f.of_not_four h

section
variable
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- A row without a four-tuple has its row records against any log. -/
theorem rowRecords_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecords lwE row inc :=
  ⟨rowRecovery_of_not_four h, TcpLayerTopRowReads.RowReads.of_not_four h,
      TcpLayerTopRowPath.RowPathCong.of_idle (fun f => (h f).elim),
      TcpLayerTopRowSack.RowSackCong.of_idle h⟩

/-- A row without a four-tuple is not SYN-RECEIVED. -/
theorem SavedEst.of_not_four {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : ¬ HasFourTuple row.state) : SavedEst row L :=
  fun st => absurd (by rw [st]; trivial) h

/-- A row outside SYN-RECEIVED has no saved estimator to keep. -/
theorem SavedEst.of_not_synReceived {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state ≠ .SynReceived) : SavedEst row L :=
  fun st => absurd st h

/-- A row not reopened from TIME-WAIT has no saved estimator to keep. -/
theorem SavedEst.of_not_from_tw {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.reopen.from_tw = false) : SavedEst row L :=
  fun _ ftw => by rw [h] at ftw; cases ftw

/-- The step keeps what `SavedEst` reads of the row: a SYN-RECEIVED row reopened
from TIME-WAIT after the step was one before it, with the same saved
incarnation and a non-decreasing row clock. -/
def ReopenKept {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop :=
  row'.state = .SynReceived → row'.reopen.from_tw = true →
    row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row'.reopen.saved = row.reopen.saved ∧
      row.now.val ≤ row'.now.val

theorem ReopenKept.of_same {row row' : conn.Conn Bf Rn}
    (state : row'.state = row.state) (reopen : row'.reopen = row.reopen)
    (now : row.now.val ≤ row'.now.val := by exact Nat.le_refl _) : ReopenKept row row' :=
  fun st ftw => ⟨state ▸ st, reopen ▸ ftw, by rw [reopen], now⟩

theorem ReopenKept.of_not_synReceived {row row' : conn.Conn Bf Rn}
    (h : row'.state ≠ .SynReceived) : ReopenKept row row' :=
  fun st => absurd st h

/-- The saved estimator over a step that replaces the record's last log and
keeps what `SavedEst` reads of the row. -/
theorem SavedEst.of_snoc {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (h : SavedEst row (init ++ [inc])) (kept : ReopenKept row row') :
    SavedEst row' (init ++ [inc']) := by
  intro st ftw sv pre prev inc0 hsv hL
  obtain ⟨st0, ftw0, hs, hnow⟩ := kept st ftw
  have hL' : init ++ [inc'] = (pre ++ [prev]) ++ [inc0] := by rw [hL]; simp
  have hinit : init = pre ++ [prev] := (List.append_inj' hL' rfl).1
  subst hinit
  have h0 := h st0 ftw0 sv pre prev inc (by rw [← hs]; exact hsv) (by simp)
  exact ⟨h0.1, h0.2.mono hnow⟩

/-- The saved estimator over a step that keeps the record and what
`SavedEst` reads of the row. -/
theorem SavedEst.of_kept {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : SavedEst row L) (kept : ReopenKept row row') : SavedEst row' L := by
  intro st ftw sv pre prev inc0 hsv hL
  obtain ⟨st0, ftw0, hs, hnow⟩ := kept st ftw
  have h0 := h st0 ftw0 sv pre prev inc0 (by rw [← hs]; exact hsv) hL
  exact ⟨h0.1, h0.2.mono hnow⟩

/-- The estimate a saved incarnation carries, read from `SavedEst`. -/
theorem SavedEst.estimate {row : conn.Conn Bf Rn} {L pre : List (Inc Msg)} {prev inc : Inc Msg}
    {sv : conn.Incarnation} (h : SavedEst row L) (st : row.state = .SynReceived)
    (ftw : row.reopen.from_tw = true) (hsv : row.reopen.saved = some sv)
    (hL : L = pre ++ [prev, inc]) :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp sv.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate :=
  (h st ftw sv pre prev inc hsv hL).1

/-- The pre-reopen `SavedTwRecords` a saved incarnation carries, read from `SavedEst`. -/
theorem SavedEst.twRecords {row : conn.Conn Bf Rn} {L pre : List (Inc Msg)} {prev inc : Inc Msg}
    {sv : conn.Incarnation} (h : SavedEst row L) (st : row.state = .SynReceived)
    (ftw : row.reopen.from_tw = true) (hsv : row.reopen.saved = some sv)
    (hL : L = pre ++ [prev, inc]) :
    SavedTwRecords sv prev row.now.val :=
  (h st ftw sv pre prev inc hsv hL).2

theorem LastRecords.of_not_four {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : ¬ HasFourTuple row.state) : LastRecords lwE row L :=
  ⟨fun _ _ => rowRecords_of_not_four h, SavedEst.of_not_four h⟩

theorem LastRecords.of_closed {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state = .Closed) : LastRecords lwE row L :=
  LastRecords.of_not_four (by rw [h]; exact id)

theorem LastRecords.of_listen {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state = .Listen) : LastRecords lwE row L :=
  LastRecords.of_not_four (by rw [h]; exact id)

/-- The row records against the last log of a record that ends with it. -/
theorem LastRecords.snoc_last {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (h : LastRecords lwE row (init ++ [inc])) : RowRecords lwE row inc :=
  h.last inc (by simp)

theorem LastRecords.snoc {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (h : RowRecords lwE row inc) (saved : SavedEst row (init ++ [inc])) :
    LastRecords lwE row (init ++ [inc]) := by
  refine ⟨fun inc0 last => ?_, saved⟩
  simp at last
  subst last
  exact h

theorem LastRecords.of_eq_snoc {row : conn.Conn Bf Rn} {L init : List (Inc Msg)} {inc : Inc Msg}
    (hL : L = init ++ [inc]) (h : RowRecords lwE row inc) (saved : SavedEst row L) :
    LastRecords lwE row L := by
  subst hL
  exact LastRecords.snoc h saved

/-- **The kit for a step that replaces the record's last log.** The row records
against the new last log come from the old ones (`hnew`); the saved estimator
carries over when the step keeps what it reads (`kept`). -/
theorem LastRecords.of_snoc {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} (h : LastRecords lwE row (init ++ [inc])) (kept : ReopenKept row row')
    (hnew : RowRecords lwE row inc → RowRecords lwE row' inc') :
    LastRecords lwE row' (init ++ [inc']) :=
  LastRecords.snoc (hnew h.snoc_last) (h.saved.of_snoc kept)

/-- **The kit for a step that keeps the record.** -/
theorem LastRecords.of_kept {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : LastRecords lwE row L) (kept : ReopenKept row row')
    (hnew : ∀ inc, L.getLast? = some inc → RowRecords lwE row inc → RowRecords lwE row' inc) :
    LastRecords lwE row' L :=
  ⟨fun inc last => hnew inc last (h.last inc last), h.saved.of_kept kept⟩

end

/-- Before any event no row has a four-tuple: a connected row's last log
names its record, and the empty log names nothing. -/
theorem recordsInv_of_empty {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key s cs []) : RecordsInv laws s cs := by
  intro i row slot
  by_cases four : HasFourTuple row.state
  · obtain ⟨inc0, _, matches0, _⟩ := (rows.connected slot four).matched
    have named := matches0.in_names
    simp [toHostLog, names] at named
  · exact LastRecords.of_not_four four

/-- **The start, carried.** -/
theorem tcp_new_inv_plus
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ [] [] :=
  TcpTopInvPlus.ofRel
    (TcpLayerTopStart.tcp_new_inv mem hBuf hRuns hRows hOwed config arenas key s₀ start)
    (fun _ _ rows => recordsInv_of_empty rows)

/-- A step that changes slot `at_` alone keeps every other row's records and
gives the changed row the records `hnew`. -/
theorem recordsInv_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hold : RecordsInv laws s cs) (hnew : RowRecords (runsLaw laws) row' inc2)
    (kept : ReopenKept row row') : RecordsInv laws s' cs' := by
  intro i r0 slot
  rcases TcpLayerTopFrameHost.slot_after H i r0 slot with ⟨rfl, rfl⟩ | ⟨hi, before⟩
  · have old := hold _ row H.slot
    rw [H.cs_nm] at old
    rw [TcpLayerTopFrameHost.recordId_eq H, H.cs'_nm]
    exact LastRecords.snoc hnew (old.saved.of_snoc kept)
  · rw [H.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold i r0 before

/-- **The one-slot step, carried** (`TcpLayerTopFrameHostRows.rowsInv_after`). -/
theorem rowsInvPlus_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs')
    (hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ evs))
    (C : TcpLayerTopFrameHostRows.ChangedRows mem laws config key s' cs' (l ++ evs) at_ row' inc2)
    (P : TcpLayerTopFrameHost.ChangedPairs mem s' at_ row')
    (hnew : RowRecords (runsLaw laws) row' inc2) (kept : ReopenKept row row') :
    RowsInvPlus mem laws config key s' cs' (l ++ evs) :=
  ⟨TcpLayerTopFrameHostRows.rowsInv_after H hR hRows.1 hR' hclk' C P,
    recordsInv_after H hRows.2 hnew kept⟩

/-- A step that keeps every slot's row and the logs of their records keeps
the records. -/
theorem recordsInv_of_same {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs)
    (slots : ∀ i row, SlotSome mem s' i row → SlotSome mem s i row)
    (logs : ∀ i row, SlotSome mem s' i row →
      cs' (slotRecordId i row) = cs (slotRecordId i row)) :
    RecordsInv laws s' cs' := by
  intro i row slot
  rw [logs i row slot]
  exact hold i row (slots i row slot)

/-- **One slot changed.** The rows of the other slots and the logs of their
records are kept, and slot `at_` (same generation) now holds `row'` whose
record's last log is `inc2`: the records carry over given `row'`'s. -/
theorem recordsInv_one_slot {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc2 : Inc Msg}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (generation : row'.generation = row.generation)
    (cs'_at : (cs' (slotRecordId at_ row)).getLast? = some inc2)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hnew : RowRecords (runsLaw laws) row' inc2)
    (saved : SavedEst row' (cs' (slotRecordId at_ row))) : RecordsInv laws s' cs' := by
  intro i r0 slot
  obtain ⟨n, hn, hlt, hr⟩ := slot
  by_cases hi : i = at_
  · subst hi
    rw [at_row] at hr
    obtain rfl : row' = r0 := Option.some.inj (TcpLayerArrive.ok_inj hr)
    have hid : slotRecordId i row' = slotRecordId i row := by
      unfold slotRecordId; rw [generation]
    rw [hid]
    refine ⟨fun inc0 last => ?_, saved⟩
    rw [cs'_at] at last
    cases last
    exact hnew
  · rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- **The connection reset reply step, carried**
(`TcpLayerTopHandshakeConnRstRows.rowsInv_after`). -/
theorem connRst_rowsInvPlus_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {tq : Nat} {at_ : Usize} {row : conn.Conn Bf Rn}
    {ow : Bool} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopHandshakeConnRstSlots.ConnRstStep mem laws s s' cs cs' l ev tq at_ row ow init
      inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs')
    (hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]))
    (hnew : RowRecords (runsLaw laws) { row with owes := ow } inc2) :
    RowsInvPlus mem laws config key s' cs' (l ++ [ev]) :=
  ⟨TcpLayerTopHandshakeConnRstRows.rowsInv_after H hR hRows.1 hR' hclk',
    recordsInv_one_slot (row := row) hRows.2 H.count H.other H.at_row rfl
      (by rw [H.cs'_nm]; simp) H.cs'_other hnew
      (by
        have old := (hRows.2 at_ row H.slot).saved
        rw [H.cs_nm] at old
        rw [H.cs'_nm]
        exact old.of_snoc (ReopenKept.of_same rfl rfl))⟩

/-! ## The generic frame

`LastRecords lwE row L`: the row records of `row` against the last log of `L`, if
any, and the saved TIME-WAIT estimator against the log before it. `RecordsInv`
is `LastRecords` for every slot's row and its record's logs.
`recordsInv_step` carries `RecordsInv` over any step that changes one slot and
no other record's logs; the changed row's records come from its old ones
(`hnew`). -/

theorem RecordsInv.last {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (h : RecordsInv laws s cs) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    LastRecords (runsLaw laws) row (cs (slotRecordId i row)) :=
  h i row slot

/-- The row a slot holds is the one its read gives. -/
theorem slotSome_eq_of_row {s : Tcp M Bf Rn Rw Ow} {i : Usize} {r row' : conn.Conn Bf Rn}
    (slot : SlotSome mem s i r)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row')) :
    r = row' := by
  obtain ⟨_, _, _, hr⟩ := slot
  rw [at_row] at hr
  exact (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm

/-- **The generic one-slot frame.** Slot `at_` changes from `row` to `row'`,
every other slot keeps its row, and every record other than `row`'s keeps its
logs: `RecordsInv` carries over once the changed row's records follow from its
old ones. -/
theorem recordsInv_step {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hnew : LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    RecordsInv laws s' cs' := by
  intro i r0 slot
  by_cases hi : i = at_
  · subst hi
    obtain rfl := slotSome_eq_of_row slot at_row
    exact hnew (hold.last hslot)
  · obtain ⟨n, hn, hlt, hr⟩ := slot
    rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- The same rows (count and every read) keep the records under the same logs. -/
theorem recordsInv_of_rows {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (rows : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    RecordsInv laws s' cs := by
  intro i r0 slot
  obtain ⟨n, hn, hlt, hr⟩ := slot
  rw [rows i] at hr
  exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- The same row table keeps the records under the same logs. -/
theorem recordsInv_of_rows_eq {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs) (hrows : s'.rows = s.rows) : RecordsInv laws s' cs :=
  recordsInv_of_rows hold (by rw [hrows]) (fun _ => by rw [hrows])

/-! ## Lifting a record tuple

The step theorems end with "some `cs'` reads the grown log, `RowsInv`,
`NotBeforeInv`, `DueInv`, and `cs'` agrees with `cs` off the changed record"
(optionally with a further fact `Q cs'`). These lift that tuple to
`RowsInvPlus` given `RecordsInv` of every such `cs'`. -/

theorem lift_tuple {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {nm : Nat}
    (hrec : ∀ cs', (∀ n, n ≠ nm → cs' n = cs n) → RecordsInv laws s' cs')
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ nm → cs' n = cs n) :
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInvPlus mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ nm → cs' n = cs n := by
  obtain ⟨cs', reads, rows, notBefore, due, off⟩ := H
  exact ⟨cs', reads, ⟨rows, hrec cs' off⟩, notBefore, due, off⟩

theorem lift_tuple_and {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {nm : Nat} {Q : (Nat → List (Inc Msg)) → Prop}
    (hrec : ∀ cs', (∀ n, n ≠ nm → cs' n = cs n) → Q cs' → RecordsInv laws s' cs')
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ (∀ n, n ≠ nm → cs' n = cs n) ∧ Q cs') :
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInvPlus mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ (∀ n, n ≠ nm → cs' n = cs n) ∧ Q cs' := by
  obtain ⟨cs', reads, rows, notBefore, due, off, q⟩ := H
  exact ⟨cs', reads, ⟨rows, hrec cs' off q⟩, notBefore, due, off, q⟩

/-- A step that leaves slot `at_` without a four-tuple (CLOSED or LISTEN) keeps
the records of any `cs'` that agrees with `cs` off the slot's old record. -/
theorem recordsInv_gone {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (gone : ¬ HasFourTuple row'.state)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_step hold count other cs'_other hslot at_row (fun _ => LastRecords.of_not_four gone)

/-! ## Records steps -/

/-- A step that keeps the row table and names the same witness: its records
are the old ones. -/
theorem recordsStep_of_rows_eq {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} (hrows : s'.rows = s.rows)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l') cs)
    (rows : RowsInv mem laws config key s' cs l') (notBefore : NotBeforeInv mem laws s' cs l')
    (due : DueInv mem laws s' cs l') : RecordsStep mem laws config key s cs s' l' :=
  ⟨cs, reads, rows, notBefore, due, fun hold => recordsInv_of_rows_eq hold hrows⟩

/-- An arrival whose every state keeps the rows and the witness: its obligation at
the witness. -/
theorem arriveOblRecords_of_rowsKept {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key (RowsKeptAt mem laws config key s cs) s l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr =>
    ⟨hr.1, recordsStep_of_rows_eq hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2⟩) H

/-- A records step from the witness tuple of the grown log, given the records
of every witness the tuple can name. -/
theorem recordsStep_of_tuple {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {Q : (Nat → List (Inc Msg)) → Prop}
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ Q cs')
    (records : ∀ cs', Q cs' → RecordsInv laws s cs → RecordsInv laws s' cs') :
    RecordsStep mem laws config key s cs s' l' := by
  obtain ⟨cs', reads, rows, notBefore, due, q⟩ := H
  exact ⟨cs', reads, rows, notBefore, due, records cs' q⟩

end

#print axioms tcp_new_inv_plus
#print axioms rowsInvPlus_after
#print axioms recordsInv_of_same
#print axioms recordsInv_one_slot
#print axioms connRst_rowsInvPlus_after
#print axioms TcpTopInvPlus.toRel
#print axioms TcpTopInvPlus.ofRel
#print axioms TcpTopInvPlus.of_step
#print axioms CallOblRecords.toCallObl
#print axioms callOblPlus_of_records
#print axioms ArriveOblRecords.toArriveObl
#print axioms ArriveOblPlus.toArriveObl
#print axioms arriveOblPlus_of_records
#print axioms arriveOblRecords_of_done
#print axioms recordsStep_of_rows_eq
#print axioms recordsStep_of_tuple
#print axioms arriveOblRecords_of_rowsKept
#print axioms recordsInv_step
#print axioms recordsInv_of_rows
#print axioms recordsInv_of_rows_eq
#print axioms recordsInv_gone
#print axioms lift_tuple
#print axioms lift_tuple_and

end TcpLayerTopRowsInvPlus
