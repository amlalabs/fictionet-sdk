import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Cong
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Cubic
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec

/-! # The congestion fields of the row after a lowering size refusal

`cong_sync`, `cubic_sync` and `stream_closed` of the row `limit_segment`
leaves against the log with IP's refusal, the reduction and its congestion
record: the
record carries the native window, threshold and SMSS; an established row
with a CUBIC epoch keeps its window (`PathMtuWindow.kept`); and the record
closes the reduction's `pmtu` trigger without cutting the window in
segments (`PathMtuWindow.scaled_le_of_sent`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem size_cong_fields (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row w : conn.Conn B E} {inc : Inc Msg}
    {t L : Nat} {current : Option CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (rowShape : w = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with
        cwnd := congestionWindow, mss := congestionMss },
      flight := row.flight })
    (cmssLe : congestionMss.val ≤ row.congestion.mss.val)
    (fitsLe : row.agreed.send_mss.val ≤ row.congestion.mss.val → sendMss.val ≤ congestionMss.val)
    (window : PathMtuWindow row congestionMss congestionWindow)
    (notSynRecv : established inc.agreed inc.proto = true → row.state ≠ .SynReceived)
    (sent : established inc.agreed inc.proto = true → row.send.iss.val < row.send.max.val)
    (observedNow : congestionNow (entries (sizeNext inc t L current).log) = current)
    (establishedTail : established inc.agreed inc.proto = true ↔ current.isSome = true)
    (nativeRecord : ∀ record, current = some record →
      record.cwnd = congestionWindow.val ∧ record.ssthresh = row.congestion.ssthresh.val ∧
        record.smss = congestionMss.val) :
    TcpLayerTopFrame.Fld.cong_sync.holds deviceMtu lwB lwE l' nm w (sizeNext inc t L current) ∧
    TcpLayerTopFrame.Fld.cubic_sync.holds deviceMtu lwB lwE l' nm w (sizeNext inc t L current) ∧
    TcpLayerTopFrame.Fld.stream_closed.holds deviceMtu lwB lwE l' nm w (sizeNext inc t L current) := by
  let next := sizeNext inc t L current
  let pathEvent : Event := .pathMtuReduced t L
  have pathQuiet : TcpProtoSpec.Progress.Quiet pathEvent := ⟨rfl, rfl⟩
  have entriesRead : entries next.log = entries inc.log ++ sizeSuffix t L current :=
    sizeNext_entries inc t L current
  have agreementRead : next.agreed = inc.agreed := rfl
  have establishedRead := sizeNext_established inc t L current
  have nativeWindow : w.congestion.cwnd = congestionWindow := by rw [rowShape]
  have nativeMss : w.congestion.mss = congestionMss := by rw [rowShape]
  have nativeThreshold : w.congestion.ssthresh = row.congestion.ssthresh := by rw [rowShape]
  have windowLe : congestionWindow.val ≤ row.congestion.cwnd.val := window.cwnd_le
  have recordLog (record : CongestionVars) (selected : current = some record) :
      entries next.log = entries inc.log ++
        [.sizeRefusal t L, .wire (.pathMtuReduced t L), .congestion t record] := by
    rw [entriesRead, selected]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · -- `cong_sync`: the record carries the native congestion state
    change HasFourTuple w.state → established next.agreed next.proto = true → _
    intro four establishedNow
    have establishedOld : established inc.agreed inc.proto = true :=
      establishedRead.symm.trans establishedNow
    obtain ⟨record, selectedRecord⟩ : ∃ record, current = some record := by
      cases selected : current with
      | none =>
        have impossible := establishedTail.mp establishedOld
        simp [selected] at impossible
      | some record => exact ⟨record, rfl⟩
    obtain ⟨recordWindow, recordThreshold, recordMss⟩ := nativeRecord record selectedRecord
    have keeps := size_reduction_cong_sync lwB lwE (l' := l') matched rowShape
      (recordLog record selectedRecord) agreementRead
      ⟨by rw [nativeWindow]; exact recordWindow, by rw [nativeThreshold]; exact recordThreshold,
        by rw [nativeMss]; exact recordMss⟩
      (by rw [nativeWindow]; exact windowLe) (by rw [nativeMss]; exact cmssLe)
      (fun fits => by
        rw [rowShape]
        exact fitsLe fits)
    exact keeps four establishedNow
  · -- `cubic_sync`: an established row with a CUBIC epoch keeps its window
    intro _ notTimeWait active
    have oldEpoch : row.cc.cubic.epoch_active = true := by
      rw [rowShape] at active
      exact active
    have old := matched.cubic_sync hft
      (fun tw => notTimeWait (by rw [rowShape]; exact tw)) oldEpoch
    have issued := old.2.2.2.1
    have cwndKept : congestionWindow = row.congestion.cwnd :=
      window.kept (fun ⟨_, state⟩ => by
        rcases state with (syn | una) | acked
        · exact notSynRecv old.1 syn
        · rw [una] at issued
          exact (Nat.not_lt_of_ge (Nat.le_succ _)) issued
        · have una := congrArg UScalar.val acked
          rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far] at una
          have bound := Nat.min_le_left (row.send.iss.val + (1#u64).val) seq.FAR.val
          have one : (1#u64 : U64).val = 1 := rfl
          rw [one] at una bound
          exact (Nat.not_lt_of_ge (una.le.trans bound)) issued)
    obtain ⟨⟨previous, prevRecord, prevCwnd, _, _⟩, _⟩ := matched.cong_sync hft old.1
    obtain ⟨record, selectedRecord⟩ : ∃ record, current = some record := by
      cases chosen : current
      · have present := establishedTail.mp old.1
        rw [chosen] at present
        cases present
      · exact ⟨_, rfl⟩
    have recordCwnd : record.cwnd = previous.cwnd :=
      ((nativeRecord record selectedRecord).1.trans (congrArg UScalar.val cwndKept)).trans
        prevCwnd.symm
    have appended : entries next.log =
        ((entries inc.log ++ [.sizeRefusal t L]) ++ [.wire pathEvent]) ++
          [.congestion t record] := by
      rw [recordLog record selectedRecord]
      simp [pathEvent]
    have bounds : cubicCaBounds next.agreed (entries next.log) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [agreementRead, appended,
        cubic_bounds_after_size_report inc.agreed
          (entries inc.log ++ ([Entry.sizeRefusal t L] : List (Entry Msg))) t
          pathEvent previous record (by rw [congestionNow_snoc_input]; exact prevRecord)
          recordCwnd]
      exact cubicCaBounds_snoc_quiet inc.agreed (entries inc.log) (.sizeRefusal t L)
        (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)
    rw [establishedRead, bounds, rowShape]
    simp only [cwndKept]
    exact old
  · -- `stream_closed`: the record closes the reduction's `pmtu` trigger
    show StreamClosed deviceMtu (network next.pair) next.agreed (entries next.log)
    have noRx : ∀ entry ∈ sizeSuffix t L current, ∀ r, entry.event? = some (.received r) →
        r.d.action ≠ .process := by
      intro entry member r hr
      rcases sizeSuffix_cases member with rfl | rfl | ⟨_, rfl⟩ <;> simp [Entry.event?] at hr
    rw [entriesRead]
    refine matched.stream_closed.append_ok ?_
      (TcpLayerTopStreamClosed.twLive_append _ _ _ noRx)
    intro j entry hj
    rw [TcpLayerTopStreamClosed.take_len_add]
    cases hcur : current with
    | none =>
      simp only [sizeSuffix, sizeTagEntries, sizeCongestionTail, hcur, Option.toList_none,
        List.map_nil] at hj
      have hnow := observedNow
      rw [sizeNext_entries_snoc, hcur] at hnow
      simp only [sizeCongestionTail, Option.toList_none, List.map_nil, List.append_nil] at hnow
      rw [TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ (by intro _ _ h; cases h)
        (by intro _ _ h; cases h), congestionNow_snoc_input] at hnow
      rcases j with _ | _ | j <;> simp at hj
      · subst hj; right; left; trivial
      · subst hj
        left
        refine ⟨?_, fun _ h => by cases h⟩
        simpa [sizeSuffix, sizeTagEntries, congestionNow_snoc_input] using hnow
    | some record =>
      simp only [sizeSuffix, sizeTagEntries, sizeCongestionTail, hcur, Option.toList_some,
        List.map_cons, List.map_nil] at hj
      rcases j with _ | _ | _ | j <;> simp at hj
      · subst hj; right; left; trivial
      · subst hj; right; right; right; right; left
        refine ⟨t, _, rfl, fun _ _ _ _ _ _ _ => ⟨2, t, record, by omega, ?_⟩⟩
        simp [sizeSuffix, sizeTagEntries, sizeCongestionTail]
      · -- the record keeps the window in segments: lowered before data it follows
        -- the SMSS, after the SYN it keeps its segments, past data it is kept
        subst hj; right; right; left
        refine ⟨t, record, rfl, fun pc hpc hcut _ _ => ?_⟩
        exfalso
        have establishedOld : established inc.agreed inc.proto = true :=
          establishedTail.mpr (by rw [hcur]; rfl)
        obtain ⟨⟨previous, seen, oldWindow, _, oldMss⟩, _⟩ :=
          matched.cong_sync hft establishedOld
        rw [TcpLayerTopStreamClosed.take_len_add,
          show (0 + 1 + 1 : Nat) = 2 from rfl] at hpc
        have h1 : (sizeSuffix t L (some record)).take 2 =
            [.sizeRefusal t L] ++ [.wire pathEvent] := rfl
        rw [h1, ← List.append_assoc,
          TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ (by intro _ _ h; cases h)
            (by intro _ _ h; cases h), congestionNow_snoc_input, seen] at hpc
        obtain rfl := Option.some.inj hpc
        obtain ⟨rc, _, rm⟩ := nativeRecord record hcur
        have hseg := hcut.2
        rw [rc, rm, oldWindow, oldMss] at hseg
        have hunaIss : row.send.iss.val < row.send.una.val := by
          have acked := (matched.snd_sync hft (sent establishedOld)).2.2.2.1
          have h := establishedOld
          unfold established at h
          rw [acked] at h
          simp at h
          exact h.2
        have notPre : ¬ PathPreData row := by
          rintro (h | h)
          · exact notSynRecv establishedOld h
          · have := congrArg UScalar.val h; omega
        have scaled := window.scaled_le_of_sent cmssLe notPre
        omega

end TcpLayerSizeRefusal
