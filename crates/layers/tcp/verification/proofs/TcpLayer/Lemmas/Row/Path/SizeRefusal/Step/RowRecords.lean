import TcpLayer.Lemmas.Row.Path.SizeRefusal.Input.Records
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Records
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Note
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn

/-! # The row records after a lowering size refusal

The records kept outside the row match (`RowRecords`) and the orphan
deadline, for the row `limit_segment` leaves against the log with the
reduction and its congestion record: the cut follows `rowRecords_of_size_cut`
and the congestion record is a quiet note (`rowRecords_of_icmp_note`); the
reduction is no reaction and leaves FIN-WAIT-2 as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

theorem size_row_records {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row w : conn.Conn Bf Rn} {inc : Inc Msg}
    {t cap : Nat} {current : Option CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (old : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row inc)
    (rowShape : w = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with
        cwnd := congestionWindow, mss := congestionMss },
      flight := row.flight })
    (mssEq : row.agreed.send_mss = row.congestion.mss → sendMss = congestionMss)
    (pathAfter : TcpLayerTopRowPath.RowPathCong deviceMtu w (sizeNext inc t cap none))
    (cutWindow : row.state = .SynReceived ∨ row.send.una = row.send.iss →
      PathMtuWindow row congestionMss congestionWindow)
    (cutMssLe : congestionMss.val ≤ row.congestion.mss.val)
    (cutCwndLe : congestionWindow.val ≤ row.congestion.cwnd.val)
    (cutPos : congestionMss.val < row.congestion.mss.val → 0 < congestionMss.val)
    (cutFloor : row.congestion.mss.val ≤ row.congestion.cwnd.val →
      congestionMss.val ≤ congestionWindow.val)
    (cutOneSegment : row.send.una.val = row.send.iss.val + 1 →
      row.congestion.cwnd.val ≤ row.congestion.mss.val → congestionWindow.val ≤ congestionMss.val)
    (hpre : row.send.max = row.send.iss → row.send.una = row.send.iss)
    (synced : current.isSome = true → row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE w (sizeNext inc t cap current) := by
  let refused := TcpLayerTopRecoverable.extendLast inc (.entry (.sizeRefusal t cap))
  have refusedLog : entries refused.log = entries inc.log ++ [.sizeRefusal t cap] := by
    change entries (inc.carried ++ (inc.own ++ [.entry (.sizeRefusal t cap)])) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    rfl
  have refusedRebuilt : refused.own.any Ev.isRebuilt = inc.own.any Ev.isRebuilt := by
    simp [refused, TcpLayerTopRecoverable.extendLast, List.any_append, Ev.isRebuilt]
  have before : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE row refused :=
    rowRecords_of_size_input t cap old rfl refusedLog refusedRebuilt.symm
  have cut : TcpLayerTopRowsInvPlus.RowRecords deviceMtu lwE w (sizeNext inc t cap none) :=
    rowRecords_of_size_cut (t := t) (n := cap) before rowShape mssEq rfl
      (by rw [sizeNext_entries, refusedLog]; simp [sizeSuffix, sizeTagEntries, sizeCongestionTail])
      pathAfter cutWindow cutMssLe cutCwndLe cutPos cutFloor
      cutOneSegment hpre (by rw [sizeNext_rebuilt, refusedRebuilt])
  cases current with
  | none => exact cut
  | some vars =>
    have stateRead : w.state = row.state := by rw [rowShape]
    exact TcpLayerTopHandshakeArriveIcmp.rowRecords_of_icmp_note w.changed w.soft_error w.reports cut rfl
      (Or.inr (Or.inr (Or.inl ⟨t, vars, rfl⟩))) rfl
      (by rw [sizeNext_entries, sizeNext_entries]; simp [sizeSuffix, sizeTagEntries, sizeCongestionTail])
      (fun _ _ _ => by rw [stateRead]; exact synced rfl)
      (by rw [sizeNext_rebuilt, sizeNext_rebuilt])

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

theorem size_orphan_step {l : List (CallsEv Msg)} {nm : Nat} {row w : conn.Conn Bf Rn}
    {inc : Inc Msg} {t cap : Nat} {current : Option CongestionVars}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (timer : w.timers.time_wait = row.timers.time_wait) (marker : w.tw_at_far = row.tw_at_far)
    (orphaned : w.orphaned = row.orphaned) (state : w.state = row.state) :
    OrphanDeadlineStep row w inc (sizeNext inc t cap current) := by
  intro before released waiting
  have prior := before (by rwa [orphaned] at released) (by rwa [state] at waiting)
  have oldWaiting := (TcpLayerTopDataGeneralGoTakesText.finWait2_record matched
    (by rwa [state] at waiting)).1
  have logEq : entries (sizeNext inc t cap current).log =
      entries inc.log ++ .sizeRefusal t cap :: .wire (.pathMtuReduced t cap) ::
        sizeCongestionTail t current :=
    sizeNext_entries inc t cap current
  have live : ended (sizeNext inc t cap current).proto = false := by
    rw [sizeNext_ended]
    exact matched.not_ended
  refine TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_input_live prior logEq rfl rfl
    ?_ live timer marker
  intro count later _
  rw [logEq, sizeNext_agreed, List.take_append, List.take_of_length_le (Nat.le_of_lt later),
    TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
  have positive : 0 < count - (entries inc.log).length := by omega
  cases size : count - (entries inc.log).length with
  | zero => rw [size] at positive; exact (Nat.lt_irrefl 0 positive).elim
  | succ n =>
    cases n with
    | zero =>
      change finWait2 inc.agreed (inc.proto ++ proj [.sizeRefusal t cap]) = true
      have quiet : proj ([.sizeRefusal t cap] : List (Entry Msg)) = [] := rfl
      rw [quiet, List.append_nil]
      exact oldWaiting
    | succ n =>
      have quietTail : proj ((sizeCongestionTail t current).take n) = [] :=
        TcpLayerTopHandshakeListenSynTrace.proj_take_nil (tr := sizeCongestionTail t current)
          (sizeCongestionTail_neutral t current) n
      change finWait2 inc.agreed
        (inc.proto ++ .pathMtuReduced t cap :: proj ((sizeCongestionTail t current).take n)) = true
      rw [quietTail]
      have pathQuiet : TcpProtoSpec.Progress.Quiet (.pathMtuReduced t cap) := ⟨rfl, rfl⟩
      simpa only [finWait2, TcpProtoSpec.Progress.activeClose_quiet pathQuiet,
        TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet,
        TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet] using oldWaiting

end TcpLayerSizeRefusal
