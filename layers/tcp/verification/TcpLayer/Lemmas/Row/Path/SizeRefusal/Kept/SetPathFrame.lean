import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.Frames
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.ClockFrame

/-! A write to the path MSS or IPv6 wait marker of one row preserves the
host invariants. The path congestion facts must hold for the updated row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv)
open TcpLayerSentFrame (setPath SendFields)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The selected-row write preserves protocol state and deadlines.
Callers supply the report queue check for the row they write. -/
theorem sendFields_frame_with_queue {s : Tcp M Bf Rn Rw Ow} {t2 : Rw} {cs : Nat → List (Inc Msg)}
    {L : List (CallsEv Msg)} {at_ : Usize} {r : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc : Inc Msg} (fields : SendFields) (reportsOwed : Bool)
    (reportsOwedKept : s.reports_owed = true → reportsOwed = true)
    (reportShape : (fields.row r).reports = { r.reports with
      pending := (fields.row r).reports.pending, icmp := (fields.row r).reports.icmp })
    (slot : SlotSome mem s at_ r)
    (atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 at_ =
      ok (some (fields.row r)))
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t2 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (selected : cs (slotRecordId at_ r) = init ++ [inc])
    (four : HasFourTuple r.state)
    (pathCong : TcpLayerTopRowPath.RowPathCong deviceMtu (fields.row r) inc)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog L) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs L)
    (records : RecordsInv deviceMtu laws s cs)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs L) (due : DueInv deviceMtu mem laws s cs L)
    (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s L)
    (queue : HostQueueInv mem laws { s with rows := t2, reports_owed := reportsOwed } L) :
    let s2 : Tcp M Bf Rn Rw Ow := { s with rows := t2, reports_owed := reportsOwed }
    RowsInv mem laws config key cookieKey deviceMtu s2 cs L ∧ RecordsInv deviceMtu laws s2 cs ∧
      NotBeforeInv deviceMtu mem laws s2 cs L ∧ DueInv deviceMtu mem laws s2 cs L ∧
      ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s2 L ∧ HostQueueInv mem laws s2 L := by
  intro s2
  have last : (cs (slotRecordId at_ r)).getLast? = some inc := by rw [selected]; simp
  obtain ⟨inc0, last0, match0, _⟩ := ((rows.slot_wf at_ r slot).connected four).matched
  obtain rfl : inc = inc0 := Option.some.inj (last.symm.trans last0)
  have live : r.state ≠ .Closed := by
    intro closed; rw [closed] at four; exact four
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s2 cs cs L [] s.clock.val at_ r
      (fields.row r) init inc inc :=
    { slot := slot
      at_row := atRow
      count := count
      other := other
      generation_eq := rfl
      cs_nm := selected
      cs'_nm := selected
      cs'_other := fun _ _ => rfl
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := match0
      quiet := fun _ member => by simp [toHostLog] at member
      clk_le := le_refl _
      reports_owed := reportsOwedKept }
  have rowShape : fields.row r = { r with
      owes := r.owes,
      incarnation.agreed := { r.agreed with send_mss := r.agreed.send_mss },
      incarnation.send_cold := { r.send_cold with path_mss := fields.pathMss.getD r.send_cold.path_mss },
      incarnation.wait_v6 := fields.waitToken.getD r.incarnation.wait_v6,
      incarnation.soft_error := fields.softError.or r.incarnation.soft_error,
      changed := (fields.row r).changed,
      reports := { r.reports with pending := (fields.row r).reports.pending, icmp := (fields.row r).reports.icmp },
      incarnation.congestion := { r.congestion with cwnd := r.congestion.cwnd, mss := r.congestion.mss },
      flight := r.flight } := by
    unfold SendFields.row SendFields.incarnation
    rw [← reportShape]
  have oldActive := TcpLayerTopFrameHost.active_before step live
  have newSlot : SlotSome mem s2 at_ (fields.row r) := TcpLayerTopFrameHost.slot_at step
  -- the clock
  have clock2 : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s2 L := by
    refine clock.frame [.rows] ?_ ?_
    · clock_same
    · clock_rest
      case row_now_le =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact clock.row_now_le at_ r slot
        · exact clock.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact clock.row_ecn_hold_clock at_ r slot
        · exact clock.row_ecn_hold_clock j r0 hs_old
      case row_fresh_isn =>
        intro j r0 hs0
        rcases TcpLayerTopFrameHost.slot_after step j r0 hs0 with ⟨_, hr0⟩ | ⟨_, hs_old⟩
        · rw [hr0]; exact clock.row_fresh_isn at_ r slot
        · exact clock.row_fresh_isn j r0 hs_old
  have clock2' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s2 (L ++ []) := by
    rw [List.append_nil]; exact clock2
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ [])) cs (tcpCookieTags cookieKey) := by
    rw [List.append_nil]; exact hR
  -- the rows
  have connected := (rows.slot_wf at_ r slot).connected four
  have postMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (L ++ []) (slotRecordId at_ r)
      (fields.row r) inc := by
    rw [List.append_nil]; exact RowMatchesInc.sendFields match0 fields
  have rowChecks := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_row_checks step rows rowShape
    four live ⟨rfl, rfl, rfl⟩ connected.congestion_wf (rows.slot_wf at_ r slot).flight postMatch
  have pairs := TcpLayerTopFrameHost.changedPairs_of_same step rows rfl rfl
  have rows2 := TcpLayerTopFrameHostRows.rowsInv_after step hR rows hR' clock2' rowChecks pairs
    live (fun _ => rfl) (fun _ _ _ member => by simp [toHostLog] at member)
  -- the records
  have oldRecords := (records.records at_ r slot).last inc last
  have records2 : RecordsInv deviceMtu laws s2 cs :=
    TcpLayerTopRowsInvPlus.recordsInv_after step records
      ⟨RowRecovery.sendFields oldRecords.1 fields, RowReads.sendFields oldRecords.2.1 fields, pathCong,
        RowSackCong.sendFields oldRecords.2.2.2 fields⟩
      (orphanDeadlineStep_sendFields fields) (fun old => RowRetry.sendFields old fields)
      (fun _ => .of_open live)
  -- the deadlines
  have notBeforeChecks : TcpLayerTopFrameHostDue.ChangedNotBefore deviceMtu mem laws s2 cs (L ++ []) at_
      (fields.row r) inc :=
    { rto_floor := fun _ => notBefore.rto_floor at_ r inc oldActive
      persist_floor := fun _ => notBefore.persist_floor at_ r inc oldActive
      persist_at_una := fun _ => notBefore.persist_at_una at_ r inc oldActive
      time_wait_exact := fun _ => notBefore.time_wait_exact at_ r inc oldActive
      time_wait_only := notBefore.time_wait_only at_ r slot
      user_timeout_valid := notBefore.user_timeout_valid at_ r slot
      idle_positive_and_eligible := notBefore.idle_positive_and_eligible at_ r slot
      idle_deadlines_exact := notBefore.idle_deadlines_exact at_ r slot
      rtt_min_floor := notBefore.rtt_min_floor at_ r slot
      timers_wake_eq := notBefore.timers_wake_eq at_ r slot }
  have notBefore2 := TcpLayerTopFrameHostDue.notBefore_after step rows notBefore notBeforeChecks
  have dueChecks := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_due_checks (L' := L ++ []) step due oldActive
    slot rowShape id (fun less => absurd less (Nat.lt_irrefl _)) rfl rfl
    (fun _ _ received needs unanswered => ⟨received, needs, unanswered⟩) id
    (due.window_waits at_ r inc oldActive)
  have due2 := TcpLayerTopFrameHostDue.due_after step rows due dueChecks
  simp only [List.append_nil] at rows2 notBefore2 due2
  exact ⟨rows2, records2, notBefore2, due2, clock2, queue⟩

/-- The host invariants after updating the send fields in the selected slot. -/
theorem sendFields_frame {s : Tcp M Bf Rn Rw Ow} {t2 : Rw} {cs : Nat → List (Inc Msg)}
    {L : List (CallsEv Msg)} {at_ : Usize} {r : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc : Inc Msg} (pathMss waitToken : Option U64)
    (slot : SlotSome mem s at_ r)
    (atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 at_ =
      ok (some ((⟨pathMss, waitToken, none, none, false⟩ : SendFields).row r)))
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t2 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (selected : cs (slotRecordId at_ r) = init ++ [inc])
    (four : HasFourTuple r.state)
    (pathCong : TcpLayerTopRowPath.RowPathCong deviceMtu ((⟨pathMss, waitToken, none, none, false⟩ : SendFields).row r) inc)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog L) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs L)
    (records : RecordsInv deviceMtu laws s cs)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs L) (due : DueInv deviceMtu mem laws s cs L)
    (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s L)
    (queue : HostQueueInv mem laws s L) :
    let s2 : Tcp M Bf Rn Rw Ow := { s with rows := t2 }
    RowsInv mem laws config key cookieKey deviceMtu s2 cs L ∧ RecordsInv deviceMtu laws s2 cs ∧
      NotBeforeInv deviceMtu mem laws s2 cs L ∧ DueInv deviceMtu mem laws s2 cs L ∧
      ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s2 L ∧ HostQueueInv mem laws s2 L := by
  intro s2
  let fields : SendFields := { pathMss, waitToken }
  have last : (cs (slotRecordId at_ r)).getLast? = some inc := by rw [selected]; simp
  obtain ⟨inc0, last0, match0, _⟩ := ((rows.slot_wf at_ r slot).connected four).matched
  obtain rfl : inc = inc0 := Option.some.inj (last.symm.trans last0)
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s2 cs cs L [] s.clock.val at_ r
      (fields.row r) init inc inc :=
    { slot := slot
      at_row := atRow
      count := count
      other := other
      generation_eq := rfl
      cs_nm := selected
      cs'_nm := selected
      cs'_other := fun _ _ => rfl
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := match0
      quiet := fun _ member => by simp [toHostLog] at member
      clk_le := le_refl _
      reports_owed := id }
  have shape : fields.row r = { r with
      owes := r.owes,
      incarnation.agreed := { r.agreed with send_mss := r.agreed.send_mss },
      incarnation.send_cold := { r.send_cold with path_mss := fields.pathMss.getD r.send_cold.path_mss },
      incarnation.wait_v6 := fields.waitToken.getD r.incarnation.wait_v6,
      incarnation.congestion := { r.congestion with cwnd := r.congestion.cwnd, mss := r.congestion.mss },
      flight := r.flight } := rfl
  have queue2 := TcpLayerTopHandshakeArriveIcmpEnd.path_reduction_queue (calls := [])
    queue step slot (TcpLayerTopFrameHost.slot_at step) (fun _ _ => Iff.rfl)
    shape rfl rfl rfl rfl rfl rfl id (by rw [List.append_nil]) (by rw [List.append_nil])
  simp only [List.append_nil] at queue2
  exact sendFields_frame_with_queue fields s.reports_owed id rfl slot atRow count other selected
    four pathCong hR rows records notBefore due clock queue2

theorem setPath_frame {s : Tcp M Bf Rn Rw Ow} {t2 : Rw} {cs : Nat → List (Inc Msg)}
    {L : List (CallsEv Msg)} {at_ : Usize} {r : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc : Inc Msg} (pm : U64)
    (slot : SlotSome mem s at_ r)
    (atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 at_ =
      ok (some (setPath pm r)))
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t2 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (selected : cs (slotRecordId at_ r) = init ++ [inc])
    (four : HasFourTuple r.state)
    (pathCong : TcpLayerTopRowPath.RowPathCong deviceMtu (setPath pm r) inc)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog L) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs L)
    (records : RecordsInv deviceMtu laws s cs)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs L) (due : DueInv deviceMtu mem laws s cs L)
    (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s L)
    (queue : HostQueueInv mem laws s L) :
    let s2 : Tcp M Bf Rn Rw Ow := { s with rows := t2 }
    RowsInv mem laws config key cookieKey deviceMtu s2 cs L ∧ RecordsInv deviceMtu laws s2 cs ∧
      NotBeforeInv deviceMtu mem laws s2 cs L ∧ DueInv deviceMtu mem laws s2 cs L ∧
      ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s2 L ∧ HostQueueInv mem laws s2 L :=
  sendFields_frame (some pm) none slot atRow count other selected four pathCong hR
    rows records notBefore due clock queue

end TcpLayerSizeRefusal
