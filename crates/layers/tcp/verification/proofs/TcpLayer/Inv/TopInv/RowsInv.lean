import TcpLayer.Inv.TopInv.RowDefs.ActiveRow
import TcpLayer.Inv.TopInv.RowDefs.ColdMask
import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Inv.TopInv.RowDefs.TsOffset
import TcpLayer.Inv.TopInv.PawsUsed
import TcpLayer.Inv.TopInv.SendsCovered
import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Inv.TopInv.TimersKept
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Cookie.Tag

/-! # Group 1 of the invariant: the rows (`RowsInv`)

* `RowClauses`: the clauses that read one row and nothing else;
* `RowsBody`: the rows' clauses: `RowClauses` of every slot (`rows`) and the
  clauses that read several rows or the call log;
* `RowsInv`: `RowsBody` and the host's clause, names below the host's generation.

The frames: `RowsInv.keep` (`RowsInvKeep`) for a step that gives no name,
`RowClauses.of_reads` / `RowClauses.of_cold` (`Frame/Rows/Parts`) for a row
that keeps what the row clauses read, `rowsInv_same_slots` (`Frame/Rows/Same`)
for a step that keeps every slot.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickLogParts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopInv

/-- The terminal obligations of a record that no live row owns. The full
endpoint trace is read from `RecReads.incOk` using the actual host context. -/
def ClosedIncOk (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) : Prop :=
  ended inc.proto = true ∧
  (∃ net, network inc.pair = some net ∧
    owedReplies inc.agreed inc.proto = [] ∧
    pendingAbort inc.agreed inc.proto = false ∧
    (((lastAck inc.agreed inc.proto && ourFinAcked inc.agreed inc.proto) ||
      timeWait inc.agreed inc.proto) = true → ended inc.proto = true) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) ∧
    ((entries inc.log).any Entry.closeCall = true →
      (ourFinSeq inc.proto).isSome = true ∨ ended inc.proto = true) ∧
    ((entries inc.log).any Entry.abortCall = true → ended inc.proto = true) ∧
    RetransmittedOnExpiry inc.agreed (entries inc.log) ∧
    ActiveOpenSentOk net inc.agreed (entries inc.log)) ∧
  ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) →
    AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
    FinishedAckOkCalls l nm inc.agreed inc.proto)

/-- Every closed log's facts are built here: the ones that only ask for the end follow from `endedNow`. -/
theorem ClosedIncOk.of_ended {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {net : Network}
    (endedNow : ended inc.proto = true) (route : network inc.pair = some net)
    (replies : owedReplies inc.agreed inc.proto = [])
    (aborts : pendingAbort inc.agreed inc.proto = false)
    (done : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      (inc.own.any Ev.isRebuilt))
    (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) →
      AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧ FinishedAckOkCalls l nm inc.agreed inc.proto)
    (resends : RetransmittedOnExpiry inc.agreed (entries inc.log) := fun _ _ _ _ _ => Or.inr (Or.inr endedNow))
    (opened : ActiveOpenSentOk net inc.agreed (entries inc.log) := fun _ _ _ _ _ _ _ => Or.inr endedNow) :
    ClosedIncOk config key cookieKey deviceMtu l nm inc :=
  ⟨endedNow, ⟨net, route, replies, aborts, fun _ => endedNow, done,
    fun _ => Or.inr endedNow, fun _ => endedNow, resends, opened⟩, timed⟩

end TcpLayerTopTimersTickLogParts

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Every seated row has valid flight bounds. -/
def RowsFlightWf {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → RowFlightWf (runsLaw laws) row

/-- Every seated row has valid packet history, including before SYN seating. -/
def RowsPlanningFlightWf {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → PlanningFlightWf (runsLaw laws) row

theorem RowsPlanningFlightWf.bounds {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow}
    (wf : RowsPlanningFlightWf laws s) : RowsFlightWf laws s :=
  fun i row present => (wf i row present).bounds

/-- The clauses of `RowsBody` that read one row only, for row `row`: cold mask,
no reset or close report while live, FIN and shift bounds, `MUST-41`
retransmission limit, ISS / timestamp offset (`TsOffsetSync`) / window-shift links, the clean
pre-sync states and SND.MAX within the queued text. -/
structure RowClauses {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : RowPlaces) (key : Std.Array U8 32#usize)
    (row : conn.Conn Bf Rn) : Prop where
  cold_mask_sound : ColdMaskSound row
  live_no_reset : row.state ≠ .Closed → row.reset = conn.Reset.None
  live_no_close_report : row.state ≠ .Closed →
    row.reports.close = conn.CloseReport.None
  est_fin_none : row.state = .Established → row.send.fin = .None
  /-- An ESTABLISHED row has not taken the peer's FIN: `arrive_fin` (arrive.rs) is the
  only `recv.fin := true` and moves ESTABLISHED to CLOSE-WAIT in the same call. -/
  est_recv_fin : row.state = .Established → row.recv.fin = false
  /-- A CLOSED row holds no FIN: `close_row` (arrive.rs), the only step to CLOSED from
  another state, clears it. -/
  closed_fin_none : row.state = .Closed → row.send.fin = .None
  /-- ISS is numbered below two cycles: a row starts at `seq::CYCLE`, and an initial
  sequence number is `seq::CYCLE` plus 32 bits. -/
  iss_lt : row.send.iss.val < 2 * seq.CYCLE.val
  rx_shift_eq :
    tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : row.retrans.r2_syn_ms = conn.r2SynMs
  next_rtt_default : row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  syn_una_iss_sync : HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
  ts_offset_sync : TsOffsetSync key row
  receive_shift_sync : HasFourTuple row.state →
    row.agreed.receive_shift.val =
      (match row.state, row.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean :
    (row.state = .Closed →
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .Listen →
      row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
      row.recv_buffer.len = 0#usize ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .SynSent →
      row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
      row.send.max.val ≤ row.send.iss.val + 1 ∧
      row.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row.early.len = 0#usize)
  send_max_le_buf : HasFourTuple row.state →
    row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0)

/-- No connection of a place past the first `n` has memory. -/
def NoMemoryPast (config : TcpHostConfig) (n : Usize) : Prop :=
  ∀ i : Usize, n.val ≤ i.val → ∀ g : U64, config.places (tcpNameId ⟨i, g⟩) = ⟨0#usize, 0#usize, 0#usize, 0#usize⟩

/-- A name that no OPEN has given yet has the memory of the row in its place: an OPEN takes that memory. -/
def UngivenPlaces (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ g : U64, g = 0#u64 ∨ s.generation.val < g.val →
    config.places (tcpNameId ⟨i, g⟩) = config.places (slotRecordId i row)

/-- A step keeps it that leaves each place its generation, clears it, or gives it a new one. -/
theorem UngivenPlaces.of_slots {mem : memory.Memory M Bf Rn Rw Ow} {config : TcpHostConfig} {s s' : Tcp M Bf Rn Rw Ow}
    (before : UngivenPlaces mem config s)
    (slots : ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧
      (row.generation = old.generation ∨ row.generation = 0#u64 ∨ s.generation.val < row.generation.val))
    (gen : s.generation.val ≤ s'.generation.val := by
      first | exact le_refl _ | (apply Eq.ge; apply congrArg; assumption)) : UngivenPlaces mem config s' := by
  intro i row slot g ungiven
  obtain ⟨old, held, given⟩ := slots i row slot
  have ungivenBefore := before i old held
  refine (ungivenBefore g (ungiven.imp_right gen.trans_lt)).trans ?_
  rcases given with same | new
  · rw [slotRecordId, slotRecordId, same]
  · exact (ungivenBefore _ new).symm

/-- `UngivenPlaces.of_slots` for a step that writes one row. -/
theorem UngivenPlaces.of_slot {mem : memory.Memory M Bf Rn Rw Ow} {config : TcpHostConfig} {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old new : conn.Conn Bf Rn} (before : UngivenPlaces mem config s) (held : SlotSome mem s at_ old)
    (given : new.generation = old.generation ∨ new.generation = 0#u64 ∨ s.generation.val < new.generation.val)
    (back : ∀ i row, SlotSome mem s' i row → (at_ = i ∧ new = row) ∨ (i ≠ at_ ∧ SlotSome mem s i row))
    (gen : s.generation.val ≤ s'.generation.val := by
      first | exact le_refl _ | (apply Eq.ge; apply congrArg; assumption)) : UngivenPlaces mem config s' := by
  refine before.of_slots (fun i row slot => ?_) gen
  rcases back i row slot with ⟨rfl, rfl⟩ | ⟨-, other⟩
  · exact ⟨old, held, given⟩
  · exact ⟨row, other, .inl rfl⟩

/-- The rows' clauses of group 1: the row clauses of every slot (`rows`),
per-slot buffer/ring/run-table well-formedness, SACK scoreboard `RunsInv`
(`Apart` + `[una, max]`), sequence liftoff bounds (`CYCLE..LIMIT`), cached
`tx_base_sum`/`tx_max_len`, `TcpLayerSegmentFin` FIN offset, RTT / idle / shift
/ window bounds, 1-to-1 link to `HostReads` (`cs`), and 4-tuple uniqueness
(`MUST-41`). -/
structure RowsBody (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop where
  count_ok : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
    config.connections.val ≤ n.val ∧ NoMemoryPast config n
  rows : ∀ i row, SlotSome mem s i row → RowClauses laws (config.places (slotRecordId i row)) key row
  /-- A reopened SYN stays clean when preceded by carried settings. -/
  reopen_no_syn_data : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ∀ y m, (inc.start = .reopened ∧
      inc.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false
  listen_start_clean : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.nextStart inc.toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc.agreed inc.log)) = []
  all_syns_ws : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  slot_wf : ∀ i row, SlotSome mem s i row →
    RowSlotWf deviceMtu laws (config.places (slotRecordId i row)) (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row
  closed_inc_ended : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ¬ ActiveRowOwns deviceMtu mem laws s l nm inc →
      TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu l nm inc
  ungiven_places : UngivenPlaces mem config s
  unique_tcb : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    HasFourTuple r1.state → HasFourTuple r2.state → r1.ends ≠ r2.ends
  /-- The listener that took the SYN uses the old row's sequence floor
  when seating its first ISS. -/
  reopen_saved_sync : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧ row.opened = conn.Opened.Passive ∧ ReopenSeatIss row

/-! The row clauses of a slot, read one at a time. -/

section RowClauseReads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}

theorem RowsBody.cold_mask_sound (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → ColdMaskSound row :=
  fun i row hs => (h.rows i row hs).cold_mask_sound
theorem RowsBody.live_no_reset (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → row.reset = conn.Reset.None :=
  fun i row hs => (h.rows i row hs).live_no_reset
theorem RowsBody.live_no_close_report (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
      row.reports.close = conn.CloseReport.None :=
  fun i row hs => (h.rows i row hs).live_no_close_report
theorem RowsBody.est_fin_none (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.state = .Established → row.send.fin = .None :=
  fun i row hs => (h.rows i row hs).est_fin_none
theorem RowsBody.est_recv_fin (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.state = .Established → row.recv.fin = false :=
  fun i row hs => (h.rows i row hs).est_recv_fin
theorem RowsBody.closed_fin_none (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.state = .Closed → row.send.fin = .None :=
  fun i row hs => (h.rows i row hs).closed_fin_none
theorem RowsBody.iss_lt (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.send.iss.val < 2 * seq.CYCLE.val :=
  fun i row hs => (h.rows i row hs).iss_lt
theorem RowsBody.rx_shift_eq (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row →
      tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
        tcpShiftFor (config.receive_bytes (slotRecordId i row)).val :=
  fun i row hs => (h.rows i row hs).rx_shift_eq
theorem RowsBody.retrans_limits_wf (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.retrans.r2_syn_ms = conn.r2SynMs :=
  fun i row hs => (h.rows i row hs).retrans_limits_wf
theorem RowsBody.next_rtt_default (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT :=
  fun i row hs => (h.rows i row hs).next_rtt_default
theorem RowsBody.syn_una_iss_sync (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
      ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
      (row.send.una = row.send.iss →
        row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
          row.state = .Closing) :=
  fun i row hs => (h.rows i row hs).syn_una_iss_sync
theorem RowsBody.ts_offset_sync (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → TsOffsetSync key row :=
  fun i row hs => (h.rows i row hs).ts_offset_sync
theorem RowsBody.receive_shift_sync (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
      row.agreed.receive_shift.val =
        (match row.state, row.agreed.scaling with
         | .SynSent, _ => tcpShiftFor (config.receive_bytes (slotRecordId i row)).val
         | _, .On => tcpShiftFor (config.receive_bytes (slotRecordId i row)).val
         | _, .Off => 0) :=
  fun i row hs => (h.rows i row hs).receive_shift_sync
theorem RowsBody.pre_sync_clean (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row →
      (row.state = .Closed →
        row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
      (row.state = .Listen →
        row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
        row.recv_buffer.len = 0#usize ∧
        row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
      (row.state = .SynSent →
        row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
        row.send.max.val ≤ row.send.iss.val + 1 ∧
        row.agreed.receive_shift.val = tcpShiftFor (config.receive_bytes (slotRecordId i row)).val ∧
        row.early.len = 0#usize) :=
  fun i row hs => (h.rows i row hs).pre_sync_clean
theorem RowsBody.send_max_le_buf (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
      row.send.max.val ≤ textStart row + row.send_buffer.len.val +
        (match row.send.fin with
         | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0) :=
  fun i row hs => (h.rows i row hs).send_max_le_buf

end RowClauseReads

/-- `last` is the number just before the position `max`, and there is one. -/
def LastBefore (max : U64) (last : UInt32) : Prop :=
  1 ≤ max.val ∧ UInt32.ofNat ((max.val - 1) % 4294967296) = last

/-- Before the recipient sends its SYN, the sequence floor on its row
is the last sequence position sent by the TIME-WAIT donor at this host index. -/
def HandoffIsnFloorAt (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (i : Nat) : Prop :=
  ∀ twNm x t at_ row inc y,
    ActiveRowInc deviceMtu mem laws s cs l at_ row inc →
    (toHostLog l)[i]? = some (.conn twNm x) →
    x.ev = .entry (.wire (.closed t .handOff)) →
    i + 1 < (toHostLog l).length →
    (toHostLog l)[i + 1]? = some (.conn (slotRecordId at_ row) y) →
    incAt (cs (slotRecordId at_ row))
      (subLog (slotRecordId at_ row) ((toHostLog l).take (i + 1))).length = some inc →
    (sndState inc.agreed inc.proto).iss = none →
    ∃ twC twEvs,
      current (cs twNm) (subLog twNm ((toHostLog l).take i)).length = some (twC, twEvs) ∧
      row.reopen.from_tw = true ∧
      LastBefore row.reopen.prev_max ((sndState twC.agreed (proj (entries twEvs))).nxt - 1)

/-- The inherited ISS floor matches the donor at every completed handoff. -/
def HandoffIsnFloor (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  ∀ i, HandoffIsnFloorAt deviceMtu mem laws s cs l i

/-- Group 1 (`rows`): the rows' clauses (`RowsBody`) and the host's: names
below the host's generation. -/
structure RowsInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop extends RowsBody mem laws config key cookieKey deviceMtu s cs l where
  /-- Every name of the log is the number of some row index with a generation, which is
  not zero and at most the host's, the generation of the last name an OPEN gave: the next
  OPEN's name is new, whatever row is seated in its place. It does not say that the table
  has a row at the index. -/
  names_given : ∀ nm ∈ names (toHostLog l), ∃ who, nm = tcpNameId who ∧
    0 < who.generation.val ∧ who.generation.val ≤ s.generation.val
  /-- An OPEN gave a name with the host's generation, once it gave one. -/
  gen_given : s.generation ≠ 0#u64 →
    ∃ i, tcpNameId { row := i, generation := s.generation } ∈ names (toHostLog l)
  /-- A handoff close is followed immediately by its recipient event. -/
  handOffs_complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l)
  /-- The native floor is used only by the recipient incarnation selected
  by the completed pair in the host log. -/
  handoff_recipient : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    hostHandedOff (toHostLog l) cs (slotRecordId i row) inc = true
  handoff_isn_floor : HandoffIsnFloor deviceMtu mem laws s cs l
  /-- Every incarnation of every record runs PAWS (RFC 7323 Section 5). -/
  paws_used : PawsUsed cs l
  /-- Every segment sent, a reset apart, answers every ACK owed when it goes
  (RFC 9293 Section 3.10.7.4). -/
  sends_covered : SendsCovered cs l
  /-- Every incarnation has the first MSS and the first Window Scale of the peer's first SYN. -/
  first_values : FirstValues cs l
  /-- The retransmission timer runs while IP refuses a segment that the host keeps (RFC 9293 Section 3.8.3). -/
  timers_kept : TimerRunsWhileKept cs l

/-- The log is the one before, or has grown by events that keep no segment. -/
macro "timers_kept" : tactic =>
  `(tactic| first
    | assumption
    | exact TcpLayerTopInv.RowsInv.timers_kept (by assumption)
    | exact (TcpLayerTopInv.RowsInv.timers_kept (by assumption)).append)

/-- The generation of a name of the log is at most the host's. -/
theorem RowsInv.gen_mono {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsInv mem laws config key cookieKey deviceMtu s cs l) (i : Usize) (g : U64)
    (named : tcpNameId { row := i, generation := g } ∈ names (toHostLog l)) :
    0 < g.val ∧ g.val ≤ s.generation.val := by
  obtain ⟨_, same, bounds⟩ := h.names_given _ named
  obtain rfl := tcpNameId_inj same
  exact bounds

/-- Every seated row's flight table, from the slot clauses. -/
theorem RowsBody.planning_flight {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) : RowsPlanningFlightWf laws s :=
  fun i row slot => (h.slot_wf i row slot).planning

/-- Every seated row's flight bounds, from the slot clauses. -/
theorem RowsBody.flight_wf {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) : RowsFlightWf laws s :=
  h.planning_flight.bounds

end TcpLayerTopInv
