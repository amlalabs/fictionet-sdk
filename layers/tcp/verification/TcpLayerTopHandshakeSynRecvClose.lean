import TcpLayerTopHandshakeSynRecvCloseStep
import TcpLayerTopHandshakeSynRecvCloseBlocked
import TcpLayerTopHandshakeSynRecvEndNextListen
import TcpLayerTopHandshakeSynRecvEndNextArrive
import TcpLayerTopCloseSpec
import TcpLayerTopHandshakeSynRecvEndNextListenSlot
import TcpLayerTopHandshakeSynRecvEndNextRel
import TcpLayerTopTimersTickFrameRe

/-! # A passive SYN-RECEIVED row's `toListen` arrival when another row listens: the `TcpTopRel` step

RFC 9293 §3.10.7.4 (second and fourth checks): a passive SYN-RECEIVED row
that takes a reset or an in-window SYN returns to LISTEN
(`arrive.Conn.listen_again`, the row `listenRow`). `Tcp.settle_listen` then
finds another slot holding a LISTEN row on the same local port whose bound
overlaps (`ListenConflict`) and closes the returned row in place
(`arrive.Conn.close_row`, `settle_listen_close_spec`). No report, no reply.

The host reading (`RfcFormTcpHost`, v2.2): the record's log ends with the
arrival and its `nextStart` is `.listen`; `ToListenOk` with no next log needs
`blocked`, which the conflicting LISTEN row gives
(`TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict`).

`arrive_toListen_close_step_rel` concludes `TcpTopRel`, `At` and `OnTime`
after the arrival's host event, as `arrive_toListen_listen_step_rel` does for
the return to LISTEN. The ended log's facts are
`TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1`'s three conclusions.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClose


open TcpLayerTopTimersTickFrame (SlotUpdate) in
open TcpLayerTopTimersTickFrameRe (IncFacts) in
open TcpLayerTopTimersTickLogParts (ClosedIncOk) in
open TcpLayerTopTimersTickSlot (SlotInv) in
open TcpLayerTopTimersTickReads (tickTag) in
/-- A positive abandoned SEND report is carried through the actual settled
slot, for either disposition of the passive listener. -/
theorem passive_reset_report_step_rel {M B E W O : Type} {mem : memory.Memory M B E W O}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {slot : Usize}
    {row after : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (oldSlot : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (update : SlotUpdate mem { s with clock := s'.clock } s' slot after)
    (arrivalClock : s'.clock.val = max now.val s.clock.val) (stamp : x.t = s'.clock.val)
    (reportFlag : s'.reports_owed = (after.reports.pending || s.reports_owed))
    (adviceFlag : s.advice_owed = true → s'.advice_owed = true)
    (generation : after.generation = row.generation) (ends : after.ends = row.ends)
    (bound : after.bound = row.bound) (reset : after.reset = row.reset)
    (deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (settled : after.state = .Listen ∨ after.state = .Closed)
    (free : after.state = .Listen → ∀ j r, j ≠ slot → SlotSome mem s j r →
      r.state = .Listen → after.ends.local_port = r.ends.local_port →
      bounds_overlap after.bound r.bound = ok false ∧ bounds_overlap r.bound after.bound = ok false)
    (nonempty : 0 < row.send_buffer.len.val)
    (reports : after.reports = { row.reports with
      abandoned := core.num.U64.saturating_add row.reports.abandoned
        (UScalar.cast .U64 row.send_buffer.len), pending := true })
    (lower : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    {cs' : Nat → List (Inc Msg)} {endedInc nextInc : Inc Msg}
    (histories :
      let nm := slotRecordId slot row
      let report := Report.abandoned after.reports.abandoned.val
      let es := [endEv nm inc.pair x m, .queueReport nm x.t report]
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (∀ c ∈ cs' nm, c ∈ (cs nm).dropLast ∨ c = endedInc ∨ c = nextInc) ∧
      IncFacts endedInc ∧ IncFacts nextInc ∧
      SlotInv laws config key cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed slot after ∧
      ClosedIncOk config key (l ++ es) nm endedInc ∧
      (after.state ≠ .Closed → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm after nextInc) ∧
      (after.state = .Closed → ClosedIncOk config key (l ++ es) nm nextInc))
    (olderEnded :
      let es := [endEv (slotRecordId slot row) inc.pair x m,
        .queueReport (slotRecordId slot row) x.t (.abandoned after.reports.abandoned.val)]
      ∀ n c, ClosedIncOk config key l n c → n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
        Uniq.AllReopenClean (cs' n) → Uniq.AllListenStartClean (cs' n) → Uniq.SynsWsConsistent c.proto →
        (∀ e ∈ toHostLog (l ++ es), ∀ t, e.time = some t →
          t ≤ (tcpHostForm config.receive_bytes key).latest (l ++ es)) →
        ClosedIncOk config key (l ++ es) n c) :
    let nm := slotRecordId slot row
    let es := [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)]
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es := by
  intro nm es
  let tags : List (Tagged Msg) := [tickTag inc.pair (.received x m),
    tickTag inc.pair (.report x.t (.abandoned after.reports.abandoned.val))]
  let form := tcpHostForm config.receive_bytes key
  have clk : s.clock.val ≤ s'.clock.val := by rw [arrivalClock]; exact Nat.le_max_right _ _
  have time : ∀ e ∈ es, e.time = some s'.clock.val := by
    intro e present
    change e ∈ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] at present
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> exact congrArg some stamp
  have latest : form.latest (l ++ es) = s'.clock.val := by
    rw [Machines.Calls.latest_append, ← rel.clock_inv.clock_eq]
    change max s.clock.val (max x.t (max x.t 0)) = s'.clock.val
    rw [stamp, Nat.max_zero, Nat.max_self, Nat.max_eq_right clk]
  have reportPending : after.reports.pending = true := by rw [reports]
  have flag : s'.reports_owed = true := by rw [reportFlag, reportPending]; rfl
  have positive : 0 < after.reports.abandoned.val := by
    rw [reports]
    exact nonempty.trans_le (TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row)
  have reported : after.reports = { row.reports with abandoned := after.reports.abandoned, pending := true } := by
    rw [show after.reports.abandoned =
      core.num.U64.saturating_add row.reports.abandoned (UScalar.cast .U64 row.send_buffer.len) from
        congrArg conn.Reports.abandoned reports]
    exact reports
  have pend : after.reports.pending = true ↔ rowPendingReports after ≠ [] := by
    rw [reportPending]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have same : rowPendingReports after =
        rowPendingReports { row with
          reports := { row.reports with
            abandoned := after.reports.abandoned
            pending := true } } := by
      unfold rowPendingReports
      rw [reported]
    have member : .abandoned after.reports.abandoned.val ∈ rowPendingReports after := by
      rw [same, TcpLayerTopHandshakeSynRecvEndNextListenSlot.rowPendingReports_replace_abandoned row _ positive]
      exact Or.inl rfl
    intro empty
    rw [empty] at member
    cases member
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (l ++ es) := by
    apply unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1
    intro e present t feedback impossible
    change e ∈ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] at present
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> cases impossible
  have keep : form.Allowed (l ++ es) → Kept form tcpReading (l ++ es) (h ++ [.below b]) := by
    intro allowed
    exact TcpLayerTopDataKept.kept_snoc_arrive_burst
      (burst := [.queueReport nm x.t (.abandoned after.reports.abandoned.val)]) rel.kept b nm inc.pair x m
      lower rfl rfl rfl rfl allowed
  have out := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_arrival_clock
    (xs := tags) (es := es) (next := h ++ [.below b]) (cs' := cs') (ie := endedInc) (cn := nextInc) rel reads rows notBefore due oldSlot update clk latest
    (fun _ => flag) adviceFlag generation ends bound reset (by rw [state]; trivial)
    (settled.imp_right Or.inr) free (fun _ impossible => (impossible deferred).elim) rfl
    (by
      intro n tag t member
      change HostEv.conn n tag ∈ toHostLog es at member
      simp only [es, endEv, toHostLog, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        HostEv.conn.injEq] at member
      rcases member with h | h
      · rw [h.2]
        nofun
      · rw [h.2]
        nofun)
    (by intro tag h; change tag ∈ [_, _] at h; simp only [List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl)
    (by intro tag h; change tag ∈ [_, _] at h; simp only [List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact congrArg some stamp)
    time
    (by
      intro st e member
      change e ∈ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned after.reports.abandoned.val)] at member
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl)
    (by
      intro prs before nodup own
      obtain ⟨original, reader, _, _, membership⟩ := rel.host_queue.pending_reports_match
      rw [before] at reader
      obtain rfl := Option.some.inj reader
      exact TcpLayerTopHandshakeSynRecvEndNextListenSlot.pendingReports_passive_reset nm inc x m row after _
        positive reported prs before nodup (TcpLayerTopCloseReports.noDupSlot_of_pending_match nodup membership) own)
    pend histories olderEnded unmatched keep
  have atClock : form.clock l now = s'.clock.val := by
    change max now.val (form.latest l) = s'.clock.val
    rw [arrivalClock, ← rel.clock_inv.clock_eq]
  exact ⟨out.1, by rw [atClock]; exact TcpLayerTopTimersTickShared.at_of_time_list form time⟩


private theorem cold_mask_clear_deferred_bits (cm : U8) :
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (cm.val &&& conn.COLD_RX.val) := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv).toNat = 0
    rw [BitVec.and_assoc]
    have h0 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv = 0#8 := by
      simp only [conn.COLD_DEFERRED]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_TX]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_RX]; decide
    rw [h2]

private theorem cold_mask_clear_deferred_iw_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) =
      (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) =
      (cm.val &&& conn.COLD_RX.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    unfold conn.COLD_DEFERRED conn.COLD_IW; decide
  have hd : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have ht : conn.COLD_TX.val = 1 := by unfold conn.COLD_TX; decide
  have hr : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
  rw [UScalar.val_and, hn, hd, ht, hr, Nat.and_assoc, Nat.and_assoc, Nat.and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (243 : Nat) &&& 4 = 0 by decide, Nat.and_zero]
  · rw [show (243 : Nat) &&& 1 = 1 by decide]
  · rw [show (243 : Nat) &&& 2 = 2 by decide]

private theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨h1, _, _, _⟩ := h
  refine ⟨h1, by simp, fun hc => by simpa using hc, fun _ => ⟨by simp, by simp⟩⟩

/-- The row `close_row` makes of a LISTEN row `L` (`TcpLayerTopCloseSpec.close_row_spec`). -/
abbrev closeListenRow {Bf Rn : Type} (L : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  TcpLayerTopCloseSpec.closedRow L

/-- The row `close_row` makes of `listenRow row rs`. -/
def closedRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) : conn.Conn Bf Rn :=
  closeListenRow (listenRow row rs)

/-- Closing a LISTEN row keeps the cold-mask summary bits its fields need. -/
theorem closeListenRow_cold {Bf Rn : Type} (L : conn.Conn Bf Rn) (hL : L.state = .Listen)
    (h : ColdMaskSound L) : ColdMaskSound (closeListenRow L) := by
  obtain ⟨_, htx1, hrx1⟩ := cold_mask_clear_deferred_iw_bits L.cold_mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · show ((L.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) ≠ 0
    rw [htx1]
    apply h.1
    simp only [coldTx, closeListenRow, TcpLayerTopCloseSpec.closedRow, hL, Bool.or_eq_true, Bool.and_eq_true] at ht ⊢
    simp only [Bool.false_eq_true, false_and, or_false] at ht ⊢
    tauto
  · show ((L.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) ≠ 0
    rw [hrx1]
    apply h.2
    simp only [coldRx, closeListenRow, TcpLayerTopCloseSpec.closedRow, TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_eq_true,
      Bool.false_eq_true, false_or, or_false] at hr ⊢
    tauto

/-- The closed row keeps the cold-mask summary bits its fields need. -/
theorem closedRow_cold {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState)
    (hrs : rs.from_tw = false) (h : ColdMaskSound row) : ColdMaskSound (closedRow row rs) :=
  closeListenRow_cold _ rfl
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold row rs hrs h)

/-- A passive SYN-RECEIVED row's `toListen` arrival, when another slot holds a
LISTEN row on the same port with an overlapping bound: the row returns to
LISTEN and is closed in place, and the record's log ends with the arrival. -/
theorem arrive_toListen_close_step_rel_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
          { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } = ok row2) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  obtain ⟨hinc1_ok, hinc1_closed, hinc1_syns⟩ :=
    TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1 hR hRows hrel.clock_inv hslot hst
      (Or.inl hop) hcs_nm hm hact hxt hfits hretRoute hchallenge hrecv
  have hne_cl : row.state ≠ .Closed := by rw [hst]; intro h0; cases h0
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hrow2 : row2 = closeListenRow { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch } := by
    have h2 := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }
    rw [hclose] at h2
    exact TcpLayerArrive.ok_inj h2
  subst hrow2
  have hf := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hf
  obtain ⟨_, _, _, _, haw, _, _⟩ := hf
  have hwf := hRows.slot_wf at_ row hslot
  have H : CloseStep mem laws config key s s' cs l now at_ row
      (closeListenRow { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }) init inc x m :=
    { slot := hslot, syn_recv := hst, passive := hop, not_tw := htw, cs_nm := hcs_nm, match0 := hm,
      act := hact, xt := hxt, fits := hfits, dispatch := hdispatch,
      blocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict hR hRows hconflict haw,
      inc1_ok := hinc1_ok, inc1_closed := hinc1_closed, inc1_syns_ws := hinc1_syns,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
      closed := rfl, generation := rfl, reset := rfl,
      owes := by
        show TcpLayerTopCloseSpec.resetOwes row.reset =
          (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true)
        rw [hlive_rst]; rfl,
      reports := rfl, retrans := rfl, timers := rfl, user_timeout_at := rfl, keep_alive_at := rfl,
      keep_alive_owed := rfl, rtt_config := rfl, user_timeout_ms := rfl, keep_alive_ms := rfl,
      idle := rfl, ack_delay_ms := rfl, challenge_count := rfl, tw_at_far := rfl,
      recv_edge := rfl, recv_next := rfl,
      rx_wf := ringWf_clear _ _ hwf.1,
      tx_wf := ringWf_clear _ _ hwf.2.1,
      rx_storage := rfl, tx_storage := rfl, early_rows := rfl, early_len := rfl, sacked_rows := rfl,
      sack := hwf.2.2.2.2.2.2.1,
      deferred_zero := (cold_mask_clear_deferred_iw_bits _).1,
      cold := closeListenRow_cold _ rfl hcold,
      now_le := hn' }
  exact TcpLayerTopHandshakeSynRecvCloseStep.close_step_rel H hrel hR hRows hNB hDue hb

/-- `arrive_toListen_close_step_rel_cm` with the cold mask `listen_again` leaves. -/
theorem arrive_toListen_close_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    (hrs : rs.from_tw = false)
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (listenRow { row with now := n' } rs) = ok row2) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t :=
  arrive_toListen_close_step_rel_cm rs hrel hR hRows hNB hDue hslot hst hop htw hcs_nm hm hact hxt hb
    hfits hretRoute hdispatch hchallenge hrecv hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother hat
    n' hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold { row with now := n' } rs hrs
      (hRows.cold_mask_sound at_ row hslot)) hconflict hclose

#print axioms arrive_toListen_close_step_rel_cm
#print axioms arrive_toListen_close_step_rel

end TcpLayerTopHandshakeSynRecvClose

namespace TcpLayerTopHandshakeSynRecvEndNextCases

open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextRel
open TcpLayerTopHandshakeSynRecvEndNextArrive TcpLayerTopHandshakeSynRecvToListen TcpLayerTopDataRelOnTime

theorem listenNext_ack {l : List (CallsEv Msg)} {nm t : Nat} (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (hP : (listenNext inc x m).proto = []) :
    AckDeadlinesOkCalls l nm (listenNext inc x m).agreed (listenNext inc x m).proto ∧
    ∀ idx r, (listenNext inc x m).proto[idx]? = some (.received r) →
      needsAck (listenNext inc x m).agreed ((listenNext inc x m).proto.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (listenNext inc x m).proto.length ∧
        (listenNext inc x m).proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx (listenNext inc x m).agreed
          ((listenNext inc x m).proto.take idx) r tx = true) ∨
      AckDeferredBelow l nm r := by
  rw [hP]
  exact ⟨fun i _ _ _ hi => by simp at hi, fun idx _ hidx => by simp at hidx⟩

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN, with the
LISTEN row's cold mask `cm` and `changed` flag as the row's step left them. -/
theorem arrive_toListen_listen_step_rel_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool) (hcm : (cm.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  obtain ⟨h1, h2, h3⟩ := endNext_inc1 hR hRows hrel.clock_inv hslot hst (Or.inl hop) hcs_nm hm hact
    hxt hfits hretRoute hchallenge hrecv
  have H := endNextStep_listen_cm rs hR hRows hslot hst hop htw hcs_nm hm hact hxt hfits
    hdispatch h1 h2 h3 hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother n' hn hn' cm ch hcm hcold hat hrs
    hlisten
  exact endNext_step_rel H hrel hR hRows hNB hDue hb
    (fun _ => listenNext_ack inc x m (listenNext_proto hm hst hop htw x m))

/-- A passive SYN-RECEIVED row's `toListen` arrival returns it to LISTEN with the
cold mask `listen_again` leaves. -/
theorem arrive_toListen_listen_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (listenRow { row with now := n' } rs)))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t :=
  arrive_toListen_listen_step_rel_cm rs hrel hR hRows hNB hDue hslot hst hop htw hcs_nm hm hact hxt hb
    hfits hretRoute hdispatch hchallenge hrecv hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother
    n' hn hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (listenRow_deferred _ rs)
    (listenRow_cold { row with now := n' } rs hrs.1 (hRows.cold_mask_sound at_ row hslot)) hat hrs hlisten

#print axioms arrive_toListen_listen_step_rel_cm
#print axioms arrive_toListen_listen_step_rel

end TcpLayerTopHandshakeSynRecvEndNextCases
