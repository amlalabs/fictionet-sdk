import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowDefs.RowEnd
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Inv.TopInv.SynExpiry
import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery
open TcpLayerTopArriveOver
open TcpLayerPathRetry (RowRetry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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

/-- The row records kept outside `RowMatchesInc` for the row `row` against
its last log `inc`: the loss-recovery facts, the row reads, the learned path
and the SACK scoreboard (`lwE`: the law of the row's run storage). -/
def RowRecords (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  RowRecovery row inc ∧ TcpLayerTopRowReads.RowReads deviceMtu row inc ∧
    TcpLayerTopRowPath.RowPathCong deviceMtu row inc ∧ TcpLayerTopRowSack.RowSackCong lwE row inc

/-- A live silent SYN row reads its timer against the last incarnation. -/
abbrev LastExpiry {B E : Type} (row : conn.Conn B E) (L : List (Inc Msg)) : Prop :=
  ∀ inc, L.getLast? = some inc → TcpLayerSynExpiry.Row row inc

theorem LastExpiry.snoc {B E : Type} {row : conn.Conn B E} {L : List (Inc Msg)} {inc : Inc Msg}
    (expiry : TcpLayerSynExpiry.Row row inc) : LastExpiry row (L ++ [inc]) := by
  intro other last
  have same : inc = other := Option.some.inj (by simpa using last)
  exact same ▸ expiry

theorem LastExpiry.frame {B E : Type} {row next : conn.Conn B E} {L : List (Inc Msg)}
    (expiry : LastExpiry row L) (state : next.incarnation.state = row.incarnation.state)
    (timer : next.incarnation.timers.retransmit = row.incarnation.timers.retransmit) :
    LastExpiry next L :=
  fun inc last => (expiry inc last).frame rfl rfl state timer

theorem LastExpiry.of_not_four {B E : Type} {row : conn.Conn B E} {L : List (Inc Msg)}
    (gone : ¬ HasFourTuple row.state) : LastExpiry row L := by
  intro inc last
  unfold TcpLayerSynExpiry.Row
  intro _ closed listening
  exact (gone (by cases state : row.state <;> simp_all [HasFourTuple])).elim

/-- Without the peer's SYN, a live row is still in SYN-SENT. -/
theorem synSent_of_peer_missing {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    (four : HasFourTuple row.state) (phaseRead : phase inc.agreed inc.proto = rowPhase row)
    (peer : peerSyn inc.proto = none) : row.state = .SynSent := by
  have early : rowPhase row = .start ∨ rowPhase row = .synSent := by
    rw [← phaseRead]
    simp only [phase, established, peer, Option.isSome_none, Bool.false_and, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  cases st : row.state <;> simp [HasFourTuple, st, rowPhase] at four early ⊢

theorem synSent_of_silent {B E : Type} {row : conn.Conn B E} {inc : Inc Msg}
    (four : HasFourTuple row.state) (shape : ShapeOk (entries inc.log))
    (phaseRead : phase inc.agreed inc.proto = rowPhase row)
    (silent : TcpLayerSynExpiry.SilentDial inc) : row.state = .SynSent :=
  synSent_of_peer_missing four phaseRead (silent.peerSyn_none shape)

macro "expiry_frame_fact" : tactic =>
  `(tactic|
    first
    | rfl
    | assumption
    | solve_by_elim (maxDepth := 2)
    | exact TcpLayerTopFrame.appendOwn_entries _ _
    | (solve | simp [TcpLayerSynExpiry.Arm, TcpLayerTopFrame.appendOwn_entries, entries])
    | (solve | simp_all only [conn.Conn.state, conn.Conn.timers])
    | (solve | rw [TcpLayerTopCloseCall.rtoAfter_snoc_close])
    | (solve | rw [List.append_assoc] <;> assumption)
    | (solve | rw [TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral] <;>
        simp [Entry.event?])
    | (apply TcpLayerSynExpiry.activeOpen_frame
       · first | assumption | exact TcpLayerTopFrame.appendOwn_entries _ _
       · simp [lastCall, entries])
    | (rw [TcpLayerTopHandshakeStatusSet.rtoAfter_snoc_user]; first | assumption | decide))

elab "expiry_kept_frame" : tactic =>
  TcpLayerTopInv.FlightKept.fromHypotheses #[
    fun h => `(tactic| exact $h),
    fun h => `(tactic| exact ($h).expiry),
    fun h => `(tactic| exact LastExpiry.frame $h (by expiry_frame_fact) (by expiry_frame_fact)),
    fun h => `(tactic| exact LastExpiry.frame ($h).expiry (by expiry_frame_fact) (by expiry_frame_fact)),
    fun h => `(tactic| exact TcpLayerSynExpiry.Row.frame $h
      (by expiry_frame_fact) (by expiry_frame_fact) (by expiry_frame_fact) (by expiry_frame_fact)),
    fun h => `(tactic| exact ($h).expiry _ (by expiry_frame_fact)),
    fun h => `(tactic| exact TcpLayerSynExpiry.Row.frame (($h).expiry _ (by expiry_frame_fact))
      (by expiry_frame_fact) (by expiry_frame_fact) (by expiry_frame_fact) (by expiry_frame_fact)),
    fun h => `(tactic| apply TcpLayerSynExpiry.Row.frame_entries $h <;> expiry_frame_fact),
    fun h => `(tactic| apply TcpLayerSynExpiry.Row.frame_entries (($h).expiry _ (by simp))
      <;> expiry_frame_fact)]

macro "expiry_kept_goal" : tactic =>
  `(tactic|
    first
    | assumption
    | exact LastExpiry.of_not_four (by assumption)
    | exact TcpLayerSynExpiry.Row.of_not_silent (by assumption)
    | exact TcpLayerSynExpiry.Row.of_not_silent (TcpLayerSynExpiry.not_silent_of_received (by assumption))
    | exact TcpLayerSynExpiry.Row.of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive (by assumption))
    | (apply TcpLayerSynExpiry.Row.of_not_silent
       apply TcpLayerSynExpiry.not_silent_of_received
       first
       | assumption
       | (rw [TcpLayerTopFrame.appendOwn_entries]; exact List.mem_append_right _ (by simp [entries]))
       | (apply List.mem_append_right; simp [entries]))
    | expiry_kept_frame)

macro "expiry_kept_direct" : tactic =>
  `(tactic|
    first
    | expiry_kept_goal
    | (intro old; expiry_kept_goal)
    | (intro inc last; expiry_kept_goal)
    | (intro old inc last; expiry_kept_goal))

macro "expiry_kept" : tactic =>
  `(tactic| first | expiry_kept_direct | (subst_vars; expiry_kept_direct))

/-- The live row records and orphan deadline against the last log of `L`. -/
structure LastRecords (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (L : List (Inc Msg)) : Prop where
  last : ∀ inc, L.getLast? = some inc → RowRecords deviceMtu lwE row inc
  orphan_deadline : OrphanDeadlineRead L row
  /-- The path retry of the flight table against the last log. A step that
  keeps the table, SND.UNA, SND.MAX, the sent FIN, the MSS and the log leaves
  this clause to its default. -/
  retry : RowRetry lwE row L := by retry_kept
  expiry : LastExpiry row L := by expiry_kept

/-- What a step reads of a live row against its last log: the row records and the path retry. -/
structure LiveRecords (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  records : RowRecords deviceMtu lwE row inc
  retry : HasFourTuple row.state →
    TcpLayerPathRetry.RowPathRetry lwE row inc.agreed (entries inc.log)

theorem LastRecords.live {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)} {inc : Inc Msg}
    (held : LastRecords deviceMtu lwE row L) (last : L.getLast? = some inc) :
    LiveRecords deviceMtu lwE row inc :=
  ⟨held.last inc last, fun four => held.retry four inc last⟩

variable {M Bf Rn Rw Ow : Type}

/-- Every row in a slot has its records against its record, and a CLOSED row says how the
record's connection ended. -/
def RecordsInv (deviceMtu : Aeneas.Std.U32) {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row →
    LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId i row)) ∧
      RowEnd (bufLaw laws) row (cs (slotRecordId i row))

section

variable {deviceMtu : Aeneas.Std.U32} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}

theorem RecordsInv.of
    (records : ∀ i row, SlotSome mem s i row →
      LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId i row)))
    (ends : ∀ i row, SlotSome mem s i row → RowEnd (bufLaw laws) row (cs (slotRecordId i row))) :
    RecordsInv deviceMtu laws s cs :=
  fun i row slot => ⟨records i row slot, ends i row slot⟩

theorem RecordsInv.records (h : RecordsInv deviceMtu laws s cs) (i : Usize) (row : conn.Conn Bf Rn)
    (slot : SlotSome mem s i row) :
    LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId i row)) :=
  (h i row slot).1

theorem RecordsInv.ends (h : RecordsInv deviceMtu laws s cs) (i : Usize) (row : conn.Conn Bf Rn)
    (slot : SlotSome mem s i row) : RowEnd (bufLaw laws) row (cs (slotRecordId i row)) :=
  (h i row slot).2

end

/-- `RowsInv` with the row records of every live row. -/
def RowsInvPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  RowsInv mem laws config key cookieKey deviceMtu s cs l ∧ RecordsInv deviceMtu laws s cs

/-- `TcpTopInv` whose witness carries `RowsInvPlus`. -/
structure TcpTopInvPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept       : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h
  clock_inv  : ClockInv mem laws config key cookieKey deviceMtu s l
  host_queue : HostQueueInv mem laws s l
  witness    : ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l ∧
    NotBeforeInv deviceMtu mem laws s cs l ∧
    DueInv deviceMtu mem laws s cs l
  only_logged : OnlyLogged (toHostLog l)
  opened : OpenedLog (toHostLog l)

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

theorem RowsInvPlus.rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) :
    RowsInv mem laws config key cookieKey deviceMtu s cs l := h.1

theorem RowsInvPlus.recovery {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : RowRecovery row inc :=
  ((h.2.records i row slot).last inc last).1

theorem RowsInvPlus.reads {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : TcpLayerTopRowReads.RowReads deviceMtu row inc :=
  ((h.2.records i row slot).last inc last).2.1

theorem RowsInvPlus.path {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : TcpLayerTopRowPath.RowPathCong deviceMtu row inc :=
  ((h.2.records i row slot).last inc last).2.2.1

theorem RowsInvPlus.sack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
  ((h.2.records i row slot).last inc last).2.2.2

/-- The plain relation of the carried one. -/
theorem TcpTopInvPlus.toRel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) : TcpTopRel mem laws config key cookieKey deviceMtu s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue, ⟨cs, reads, rows.1, notBefore, due⟩, H.only_logged, H.opened⟩

/-- What a step that names its witness gives besides its obligation: a witness `cs'` of
the grown log `l'` with `RowsInv`, `NotBeforeInv` and `DueInv`, whose records follow from
the old witness `cs`'s. -/
def RecordsStep (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (s' : Tcp M Bf Rn Rw Ow)
    (l' : List (CallsEv Msg)) : Prop :=
  ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs' l' ∧ NotBeforeInv deviceMtu mem laws s' cs' l' ∧
    DueInv deviceMtu mem laws s' cs' l' ∧ (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws s' cs')

/-- The carried relation after a step that names its witness. -/
theorem TcpTopInvPlus.of_step {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h') (step : RecordsStep mem laws config key cookieKey deviceMtu s cs s' l')
    (hrec : RecordsInv deviceMtu laws s cs) : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' := by
  obtain ⟨cs', reads, rows, notBefore, due, records⟩ := step
  exact ⟨rel.kept, rel.clock_inv, rel.host_queue,
    ⟨cs', reads, ⟨rows, records hrec⟩, notBefore, due⟩, rel.only_logged, rel.opened⟩

/-- The witness of the carried relation, with its records. -/
theorem TcpTopInvPlus.witness_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s cs l ∧ NotBeforeInv deviceMtu mem laws s cs l ∧ DueInv deviceMtu mem laws s cs l ∧
      RecordsInv deviceMtu laws s cs := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨cs, reads, rows.1, notBefore, due, rows.2⟩

/-- `CallObl` at a named witness `cs`: the call's obligation, and the records step. -/
def CallOblRecords (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es)

/-- `CallObl` from its form at a witness. -/
theorem CallOblRecords.toCallObl {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {q : HostQ}
    (H : CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now q) :
    TcpLayerTopAssembly.CallObl mem laws config key cookieKey deviceMtu s l h now q := by
  obtain ⟨x, s', es, call, rel, at_, on, -⟩ := H
  exact ⟨x, s', es, call, rel, at_, on⟩

/-- The `call` obligation over the carried relation. -/
def CallOblPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- **The carried call.** A call whose obligation holds at every witness with its
records step holds over the carried relation. -/
theorem callOblPlus_of_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {q : HostQ} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now q) :
    CallOblPlus mem laws config key cookieKey deviceMtu s l h now q := by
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
def ArriveOblRecords (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ArriveOblOver mem config key cookieKey deviceMtu
    (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧ RecordsStep mem laws config key cookieKey deviceMtu s cs s' l')
    s l h now b

/-- `ArriveObl` from its form at a witness. -/
theorem ArriveOblRecords.toArriveObl {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b) :
    TcpLayerTopAssembly.ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => hr.1) H

/-- The `arrive` obligation over the carried relation. -/
def ArriveOblPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ArriveOblOver mem config key cookieKey deviceMtu (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h now b

/-- `ArriveObl` from its carried form. -/
theorem ArriveOblPlus.toArriveObl {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b) :
    TcpLayerTopAssembly.ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => hr.toRel) H

/-- **The carried arrival.** An arrival whose obligation holds at every witness
with its records steps holds over the carried relation. -/
theorem arriveOblPlus_of_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
      ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact ArriveOblOver.mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 records)
    (step cs reads rows notBefore due)

/-- An arrival answered `Done` that took its record, with the step's relation
and records: its obligation at the witness. -/
theorem arriveOblRecords_of_done {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (arr : Tcp.arrive_ready mem s now b = ok (.Done, s'))
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]))
    (step : RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es))
    (at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es)
    (on : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b :=
  ⟨.Done, s', arr, trivial,
    Or.inl ⟨es, ⟨rel, step⟩, at_, on, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

/-- A row without a four-tuple (CLOSED, LISTEN) has its row records against any
log: every clause is about a connected row. -/
theorem rowRecovery_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecovery row inc :=
  TcpLayerTopRowRecovery.RowRecovery.ofFields fun f => f.of_not_four h

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- A row without a four-tuple has its row records against any log. -/
theorem rowRecords_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecords deviceMtu lwE row inc :=
  ⟨rowRecovery_of_not_four h, TcpLayerTopRowReads.RowReads.of_not_four h,
      TcpLayerTopRowPath.RowPathCong.of_idle h,
      TcpLayerTopRowSack.RowSackCong.of_idle h⟩

theorem LastRecords.of_not_four {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : ¬ HasFourTuple row.state) : LastRecords deviceMtu lwE row L :=
  ⟨fun _ _ => rowRecords_of_not_four h,
    OrphanDeadlineRead.of_noClosingTimer (Or.inl (fun state => h (by rw [state]; trivial))),
    RowRetry.of_not_four h, LastExpiry.of_not_four h⟩

theorem LastRecords.of_closed {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state = .Closed) : LastRecords deviceMtu lwE row L :=
  LastRecords.of_not_four (by rw [h]; exact id)

theorem LastRecords.of_listen {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state = .Listen) : LastRecords deviceMtu lwE row L :=
  LastRecords.of_not_four (by rw [h]; exact id)

/-- The row records against the last log of a record that ends with it. -/
theorem LastRecords.snoc_last {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (h : LastRecords deviceMtu lwE row (init ++ [inc])) : RowRecords deviceMtu lwE row inc :=
  h.last inc (by simp)

theorem LastRecords.snoc {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (h : RowRecords deviceMtu lwE row inc)
    (arming : row.orphaned = true → row.state = .FinWait2 → OrphanDeadlineMatches row inc)
    (retry : RowRetry lwE row (init ++ [inc]) := by retry_kept)
    (expiry : TcpLayerSynExpiry.Row row inc := by expiry_kept) :
    LastRecords deviceMtu lwE row (init ++ [inc]) := by
  have same (inc0 : Inc Msg) (last : (init ++ [inc]).getLast? = some inc0) : inc = inc0 :=
    Option.some.inj (by simpa using last)
  exact ⟨fun inc0 last => same inc0 last ▸ h, fun inc0 last => same inc0 last ▸ arming, retry, LastExpiry.snoc expiry⟩

/-- Carry the row records and orphan deadline across a replacement of the last log. -/
theorem LastRecords.of_snoc {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} (h : LastRecords deviceMtu lwE row (init ++ [inc]))
    (hnew : RowRecords deviceMtu lwE row inc → RowRecords deviceMtu lwE row' inc')
    (arming : OrphanDeadlineStep row row' inc inc')
    (retry : RowRetry lwE row (init ++ [inc]) → RowRetry lwE row' (init ++ [inc']) := by retry_kept)
    (expiry : TcpLayerSynExpiry.Row row inc → TcpLayerSynExpiry.Row row' inc' := by expiry_kept) :
    LastRecords deviceMtu lwE row' (init ++ [inc']) :=
  LastRecords.snoc (hnew h.snoc_last) (arming (h.orphan_deadline inc (by simp))) (retry h.retry)
    (expiry (h.expiry inc (by simp)))

/-- **The kit for a step that keeps the record.** -/
theorem LastRecords.of_kept {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : LastRecords deviceMtu lwE row L)
    (hnew : ∀ inc, L.getLast? = some inc → RowRecords deviceMtu lwE row inc → RowRecords deviceMtu lwE row' inc)
    (arming : OrphanDeadlineRead L row → OrphanDeadlineRead L row' := by
      intro read
      exact read.of_frame rfl rfl rfl rfl)
    (retry : RowRetry lwE row L → RowRetry lwE row' L := by retry_kept)
    (expiry : LastExpiry row L → LastExpiry row' L := by expiry_kept) :
    LastRecords deviceMtu lwE row' L :=
  ⟨fun inc last => hnew inc last (h.last inc last), arming h.orphan_deadline, retry h.retry, expiry h.expiry⟩

end

/-- A step that changes slot `at_` alone keeps every other row's records and
gives the changed row the records `hnew`. -/
theorem recordsInv_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hold : RecordsInv deviceMtu laws s cs) (hnew : RowRecords deviceMtu (runsLaw laws) row' inc2)
    (arming : OrphanDeadlineStep row row' inc inc2)
    (retry : RowRetry (runsLaw laws) row (init ++ [inc]) →
      RowRetry (runsLaw laws) row' (init ++ [inc2]) := by retry_kept)
    (ends : RowEnd (bufLaw laws) row (init ++ [inc]) →
      RowEnd (bufLaw laws) row' (init ++ [inc2]) := by row_end_kept)
    (expiry : TcpLayerSynExpiry.Row row inc → TcpLayerSynExpiry.Row row' inc2 := by expiry_kept) :
    RecordsInv deviceMtu laws s' cs' := by
  refine .of ?_ ?_ <;> intro i r0 slot <;>
    rcases TcpLayerTopFrameHost.slot_after H i r0 slot with ⟨rfl, rfl⟩ | ⟨hi, before⟩
  · have old := hold.records _ row H.slot
    rw [H.cs_nm] at old
    rw [TcpLayerTopFrameHost.recordId_eq H, H.cs'_nm]
    exact old.of_snoc (fun _ => hnew) arming retry expiry
  · rw [H.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold.records i r0 before
  · have old := hold.ends _ row H.slot
    rw [H.cs_nm] at old
    rw [TcpLayerTopFrameHost.recordId_eq H, H.cs'_nm]
    exact ends old
  · rw [H.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold.ends i r0 before

/-- A step that keeps every slot's row and the logs of their records keeps
the records. -/
theorem recordsInv_of_same {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hold : RecordsInv deviceMtu laws s cs)
    (slots : ∀ i row, SlotSome mem s' i row → SlotSome mem s i row)
    (logs : ∀ i row, SlotSome mem s' i row →
      cs' (slotRecordId i row) = cs (slotRecordId i row)) :
    RecordsInv deviceMtu laws s' cs' := by
  refine .of ?_ ?_ <;> intro i row slot <;> rw [logs i row slot]
  · exact hold.records i row (slots i row slot)
  · exact hold.ends i row (slots i row slot)

/-! ## The generic frame

`LastRecords lwE row L` holds the live row records and orphan deadline against
the last log of `L`. `RecordsInv` supplies `LastRecords` for each occupied slot.
`recordsInv_step` carries `RecordsInv` over any step that changes one slot and
no other record's logs; the changed row's records come from its old ones
(`hnew`). -/

theorem RecordsInv.last {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (h : RecordsInv deviceMtu laws s cs) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId i row)) :=
  h.records i row slot

theorem RecordsInv.row_end {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (h : RecordsInv deviceMtu laws s cs) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    RowEnd (bufLaw laws) row (cs (slotRecordId i row)) :=
  h.ends i row slot

/-- The row a slot holds is the one its read gives. -/
theorem slotSome_eq_of_row {s : Tcp M Bf Rn Rw Ow} {i : Usize} {r row' : conn.Conn Bf Rn}
    (slot : SlotSome mem s i r)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row')) :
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
    (hold : RecordsInv deviceMtu laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hnew : LastRecords deviceMtu (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords deviceMtu (runsLaw laws) row' (cs' (slotRecordId at_ row')))
    (ends : RowEnd (bufLaw laws) row (cs (slotRecordId at_ row)) →
      RowEnd (bufLaw laws) row' (cs' (slotRecordId at_ row')) := by row_end_kept) :
    RecordsInv deviceMtu laws s' cs' := by
  refine .of ?_ ?_ <;> intro i r0 slot <;> by_cases hi : i = at_
  · subst hi
    obtain rfl := slotSome_eq_of_row slot at_row
    exact hnew (hold.last hslot)
  · obtain ⟨n, hn, hlt, hr⟩ := slot
    rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold.records i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩
  · subst hi
    obtain rfl := slotSome_eq_of_row slot at_row
    exact ends (hold.row_end hslot)
  · obtain ⟨n, hn, hlt, hr⟩ := slot
    rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold.ends i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- The same rows (count and every read) keep the records under the same logs. -/
theorem recordsInv_of_rows {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv deviceMtu laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (rows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    RecordsInv deviceMtu laws s' cs := by
  refine recordsInv_of_same hold (fun i r0 slot => ?_) (fun _ _ _ => rfl)
  obtain ⟨n, hn, hlt, hr⟩ := slot
  rw [rows i] at hr
  exact ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- The same row table keeps the records under the same logs. -/
theorem recordsInv_of_rows_eq {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv deviceMtu laws s cs) (hrows : s'.rows = s.rows) : RecordsInv deviceMtu laws s' cs :=
  recordsInv_of_rows hold (by rw [hrows]) (fun _ => by rw [hrows])

/-! ## Lifting a record tuple

The step theorems end with "some `cs'` reads the grown log, `RowsInv`,
`NotBeforeInv`, `DueInv`, and `cs'` agrees with `cs` off the changed record". `lift_tuple` takes it to
`RowsInvPlus` given `RecordsInv` of every such `cs'`. -/

theorem lift_tuple {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {nm : Nat}
    (hrec : ∀ cs', (∀ n, n ≠ nm → cs' n = cs n) → RecordsInv deviceMtu laws s' cs')
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' l' ∧ NotBeforeInv deviceMtu mem laws s' cs' l' ∧
      DueInv deviceMtu mem laws s' cs' l' ∧ ∀ n, n ≠ nm → cs' n = cs n) :
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' l' ∧ NotBeforeInv deviceMtu mem laws s' cs' l' ∧
      DueInv deviceMtu mem laws s' cs' l' ∧ ∀ n, n ≠ nm → cs' n = cs n := by
  obtain ⟨cs', reads, rows, notBefore, due, off⟩ := H
  exact ⟨cs', reads, ⟨rows, hrec cs' off⟩, notBefore, due, off⟩

/-- A step that leaves slot `at_` without a four-tuple (CLOSED or LISTEN) keeps
the records of any `cs'` that agrees with `cs` off the slot's old record. -/
theorem recordsInv_gone {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv deviceMtu laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (gone : ¬ HasFourTuple row'.state)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (ends : RowEnd (bufLaw laws) row (cs (slotRecordId at_ row)) →
      RowEnd (bufLaw laws) row' (cs' (slotRecordId at_ row')) := by row_end_kept) :
    RecordsInv deviceMtu laws s' cs' :=
  recordsInv_step hold count other cs'_other hslot at_row (fun _ => LastRecords.of_not_four gone)
    ends

/-! ## Records steps -/

/-- A step that keeps the row table and names the same witness: its records
are the old ones. -/
theorem recordsStep_of_rows_eq {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} (hrows : s'.rows = s.rows)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l') (notBefore : NotBeforeInv deviceMtu mem laws s' cs l')
    (due : DueInv deviceMtu mem laws s' cs l') : RecordsStep mem laws config key cookieKey deviceMtu s cs s' l' :=
  ⟨cs, reads, rows, notBefore, due, fun hold => recordsInv_of_rows_eq hold hrows⟩

/-- A state that keeps the rows and the witness is reached by a records step. -/
theorem _root_.TcpLayerTopArriveOver.RowsKeptAt.records {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (H : RowsKeptAt mem laws config key cookieKey deviceMtu s cs s' l' h') :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
      RecordsStep mem laws config key cookieKey deviceMtu s cs s' l' := by
  obtain ⟨rel, kept, reads, rows, notBefore, due⟩ := H
  exact ⟨rel, recordsStep_of_rows_eq kept reads rows notBefore due⟩

/-- An arrival whose every state keeps the rows and the witness: its obligation at
the witness. -/
theorem arriveOblRecords_of_rowsKept {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key cookieKey deviceMtu (RowsKeptAt mem laws config key cookieKey deviceMtu s cs) s l h now b) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ kept => kept.records) H

/-- A records step from the witness tuple of the grown log, given the records
of every witness the tuple can name. -/
theorem recordsStep_of_tuple {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {Q : (Nat → List (Inc Msg)) → Prop}
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' l' ∧ NotBeforeInv deviceMtu mem laws s' cs' l' ∧
      DueInv deviceMtu mem laws s' cs' l' ∧ Q cs')
    (records : ∀ cs', Q cs' → RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws s' cs') :
    RecordsStep mem laws config key cookieKey deviceMtu s cs s' l' := by
  obtain ⟨cs', reads, rows, notBefore, due, q⟩ := H
  exact ⟨cs', reads, rows, notBefore, due, records cs' q⟩

end

#print axioms recordsInv_of_same
#print axioms TcpTopInvPlus.toRel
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

end TcpLayerTopRowsInvPlus
