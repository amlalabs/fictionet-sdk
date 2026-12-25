import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveIcmpEnd: OnTime, kept, frame, lifecycle, queue and the due, row and not-before checks after the path reduction -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- A path reduction adds a timed protocol event without introducing an ACK
obligation or changing which incarnation is live. -/
theorem onTime_path_reduction
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h finalHistory : List LayerEv} {cs : Nat → List (Inc Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {last next : Inc Msg}
    {init : List (Inc Msg)} {t limit : Nat}
    (old : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row last)
    (selected : cs (slotRecordId slot row) = init ++ [last])
    (projected : next.proto = last.proto ++ [.pathMtuReduced t limit])
    (agreed : next.agreed = last.agreed)
    (oldClock : s.clock.val ≤ t) (newClock : after.clock.val ≤ t)
    (retainedNames : ∀ n ∈ names (toHostLog (l ++ es)), n ∈ names (toHostLog l))
    (post : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) finalHistory)
    (nextReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) (Function.update cs (slotRecordId slot row) (init ++ [next])) (tcpCookieTags cookieKey))
    (nextRows : RowsInv mem laws config key cookieKey deviceMtu after
      (Function.update cs (slotRecordId slot row) (init ++ [next])) (l ++ es)) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t := by
  intro recoverable
  let nm := slotRecordId slot row
  have lastName : nm ∈ names (toHostLog l) := active.2.2.2.in_names
  have lastMember : last ∈ cs nm := List.mem_of_getLast? active.2.2.1
  have nextLive : ended next.proto = false := by
    rw [projected, TcpProtoSpec.ResetProgress.ended_append, active.2.2.2.not_ended]
    rfl
  obtain ⟨deadlines, _, live⟩ :=
    ackDeadlines_and_live_of_rel_recoverable old.clock_inv reads rows oldClock recoverable
  have oldLive := live slot row last active
  have nextDeadlines : AckDeadlinesOkCalls (l ++ es) nm next.agreed next.proto := by
    rw [agreed, projected]
    exact TcpLayerTopCloseHelpers.ackDeadlines_snoc_nonrx_at_t
      (deadlines nm lastName last lastMember) oldLive
      (by intro event member rx equal
          rw [List.mem_singleton] at member
          subst event
          cases equal)
      (by intro event member
          rw [List.mem_singleton] at member
          subst event
          rfl)
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step
    recoverable old.clock_inv reads rows post.clock_inv post.host_queue nextReads nextRows
    (fun event member => List.mem_append_left _ member) ?_ ?_ ?_ ?_
    post.kept.allowed.2.2.2.2.1
    post.kept.allowed.2.2.2.2.2.2
  · rw [← old.clock_inv.clock_eq]
    exact oldClock
  · rw [← post.clock_inv.clock_eq]
    exact newClock
  · intro i row' inc' active'
    by_cases same : slotRecordId i row' = slotRecordId slot row
    · have lastEq := active'.2.2.1
      rw [same, Function.update_self,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at lastEq
      have incEq := Option.some.inj lastEq
      subst inc'
      right
      rw [same]
      refine ⟨nextDeadlines, ?_⟩
      rw [agreed, projected]
      intro idx rx found requires due
      have before : idx < last.proto.length := by
        by_contra outside
        rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at found
        have member := List.mem_of_getElem? found
        simp at member
      rw [List.getElem?_append_left before] at found
      rw [List.take_append_of_le_length (Nat.le_of_lt before)] at requires ⊢
      rcases oldLive idx rx found requires with ⟨k, tx, ordered, read, timely, ack⟩ | early | deferred
      · rcases timely with timely | deferred
        · have within := (List.getElem?_eq_some_iff.mp read).1
          exact Or.inl ⟨k, tx, ordered, by simp; omega,
            by rwa [List.getElem?_append_left within], timely, ack⟩
        · exact Or.inr (ackDeferredBelow_append_right deferred)
      · exact (Nat.not_lt_of_ge due early).elim
      · exact Or.inr (ackDeferredBelow_append_right deferred)
    · exact Or.inl ⟨Function.update_of_ne same _ _, retainedNames _ active'.2.2.2.in_names⟩
  · intro n named inc member unowned
    have closed := (nextRows.closed_inc_ended n named inc member unowned).1
    have oldMember : inc ∈ cs n := by
      by_cases same : n = slotRecordId slot row
      · subst n
        rw [Function.update_self, List.mem_append, List.mem_singleton] at member
        rcases member with prior | rfl
        · rw [selected]
          exact List.mem_append_left _ prior
        · rw [nextLive] at closed
          cases closed
      · rwa [Function.update_of_ne same] at member
    left
    refine ⟨retainedNames n named, oldMember, ?_⟩
    rintro ⟨_, _, _, _, _, matched⟩
    rw [matched.not_ended] at closed
    cases closed

#print axioms onTime_path_reduction

theorem state_at_end_of_live_record {M : Type}
    (init : List (Inc M)) (last : Inc M) (aw : Option (Lookup.Awaits Address))
    (live : ended last.proto = false) (started : phase last.agreed last.proto ≠ .start) :
    stateOf (init ++ [last]) (totalOwn init + last.own.length) aw = ⟨[last.pair], []⟩ := by
  unfold stateOf
  rw [current_append_right init [last] (by simp) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have logLive : ended (proj (entries (last.carried ++ last.own))) = false := live
  have logStarted : phase last.agreed (proj (entries (last.carried ++ last.own))) ≠ .start := started
  simp [current, logLive, logStarted]

theorem emptyOptionNotSome {α : Type} {value : α}
    (impossible : (none : Option α) = some value) : False := by
  cases impossible

theorem kept_after_path_reduction {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (old : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (p : U8) (error : fictionet_interface_datagrams.Errored (Slice U8))
    (recordId time limit : Nat) (pair : Lookup.Pair Address) (current : Option CongestionVars) :
    let tags : List (Tagged Msg) :=
      [⟨some pair, none, .entry (.icmp time (tcpErroredOf error))⟩,
        ⟨none, none, .entry (.wire (.pathMtuReduced time limit))⟩] ++
        (current.toList.map (Entry.congestion time)).map (fun entry => ⟨none, none, .entry entry⟩)
    let batch : List (CallsEv Msg) := .clockTick time :: tags.map (fun tag => .host (.conn recordId tag))
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ batch) →
      Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ batch) (h ++ [.below (.Upward (.Error p error))]) := by
  intro tags batch allowed
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, old.below, tookBelow_append, List.nil_append]
    cases current <;> simp [batch, tags, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below,
      Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
  · rw [List.flatMap_append, old.above, tookAbove_append, List.nil_append]
    cases current <;> simp [batch, tags, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above,
      Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
  · change List.Forall₂ tcpReading.up (ups (h ++ [.below (.Upward (.Error p error))]))
      ((l ++ batch).flatMap CallsEv.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append old.up (by
      cases current <;> simp [batch, tags, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
        TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
  · change List.Forall₂ tcpReading.down (downs (h ++ [.below (.Upward (.Error p error))]))
      ((l ++ batch).flatMap CallsEv.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append old.down (by
      cases current <;> simp [batch, tags, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down,
        Tagged.down, TcpProtoSpec.Ev.down])

theorem path_reduction_uncapped_frame
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (eff : U64) (at_ : Usize)
    (row actual reduced : conn.Conn Bf Rn)
    (put : Option (conn.Conn Bf Rn) → Rw) (tb : Option fictionet_interface_datagrams.TooBig)
    (actualRead : actual = reduced)
    (frame :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (put (some actual)) =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (put (some actual)) j =
        if j = at_ then ok (some actual)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    let clocked : Tcp M Bf Rn Rw Ow := { s with clock := eff }
    let final : Tcp M Bf Rn Rw Ow :=
      if row.reports.pending then { clocked with rows := put (some actual), reports_owed := true, too_big := tb }
      else { clocked with rows := put (some actual), too_big := tb }
    final.owed = s.owed ∧ final.owed_start = s.owed_start ∧ final.owed_len = s.owed_len ∧
      final.key = s.key ∧ final.turn = s.turn ∧ final.prepared = s.prepared ∧ final.built = s.built ∧
      (final.reports_owed = true ∨ final.reports_owed = s.reports_owed) ∧
      final.advice_owed = s.advice_owed ∧
      final.deferred_mask = s.deferred_mask ∧ final.deferred_at = s.deferred_at ∧ final.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  intro clocked final
  have addressed j :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (put (some actual)) j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    rw [← actualRead]
    exact frame.2 j
  cases h : row.reports.pending
  · have finalRead : final = { clocked with rows := put (some actual), too_big := tb } := by
      simp only [final, h, Bool.false_eq_true, ↓reduceIte]
    rw [finalRead]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, frame.1, addressed⟩
  · have finalRead : final = { clocked with rows := put (some actual), reports_owed := true, too_big := tb } := by
      simp only [final, h, ↓reduceIte]
    rw [finalRead]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, frame.1, addressed⟩

theorem path_reduction_keeps_lifecycle (error : IcmpError Msg)
    (recordId time limit : Nat) (pair : Lookup.Pair Address) (current : Option CongestionVars) :
    let tags : List (Tagged Msg) :=
      [⟨some pair, none, .entry (.icmp time error)⟩,
        ⟨none, none, .entry (.wire (.pathMtuReduced time limit))⟩] ++
        (current.toList.map (Entry.congestion time)).map (fun entry => ⟨none, none, .entry entry⟩)
    let log := tags.map (HostEv.conn recordId)
    OnlyLogged log ∧ NoOpenOrTimer log := by
  intro tags log
  constructor
  · apply OnlyLogged.taggedList
    intro tag member entry same
    cases current <;> simp [tags] at member
    · rcases member with rfl | rfl <;> cases same <;> rfl
    · rcases member with rfl | rfl | rfl <;> cases same <;> rfl
  · refine NoOpenOrTimer.taggedList ?_ (by cases current <;> rfl)
    intro tag member t address bound peer impossible
    cases current <;> simp [tags] at member
    · rcases member with rfl | rfl <;> cases impossible
    · rcases member with rfl | rfl | rfl <;> cases impossible

theorem path_reduction_queue_to
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {l clockLog batch L' : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow waitToken : U64} {owes : Bool} {stored : flight.Flight Rn}
    (oldQueue : HostQueueInv mem laws s l)
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (hslot : SlotSome mem s at_ row) (newSlot : SlotSome mem final at_ row1)
    (clockSlot : ∀ j c, SlotSome mem sClock j c ↔ SlotSome mem s j c)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.wait_v6 := waitToken,
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (owedRead : final.owed = s.owed) (owedLen : final.owed_len = s.owed_len)
    (owedStart : final.owed_start = s.owed_start)
    (deferredMask : final.deferred_mask = s.deferred_mask)
    (deferredAt : final.deferred_at = s.deferred_at)
    (finalAdvice : final.advice_owed = s.advice_owed)
    (finalReportsOff : final.reports_owed = false → s.reports_owed = false)
    (owedLog : owedState L' = owedState l)
    (reportLog : pendingReports L' = pendingReports l)
    (deferredLog : ∀ time n, CallsEv.deferred time n ∈ l → CallsEv.deferred time n ∈ L') :
    HostQueueInv mem laws final L' := by
  have recordRead := TcpLayerTopFrameHost.recordId_eq step
  refine
    { owed_match := ?_
      deferred_rows_sync := ?_
      deferred_row_logged := ?_, deferred_timers := ?_
      deferred_owed_imp := by rw [deferredMask, owedLen]; exact oldQueue.deferred_owed_imp
      deferred_mask_bits := by rw [deferredMask]; exact oldQueue.deferred_mask_bits
      deferred_at_far := by rw [deferredMask, deferredAt]; exact oldQueue.deferred_at_far
      reports_owed_sound := ?_
      advice_owed_sound := ?_
      pending_reports_match := ?_ }
  · obtain ⟨pending, logRead, lengthRead, ringRead, distinct, aborts, resetBack⟩ :=
      oldQueue.owed_match
    refine ⟨pending, owedLog.trans logRead, by rw [owedLen]; exact lengthRead,
      ?_, distinct, ?_, ?_⟩
    · rw [owedRead, owedLen, owedStart]
      exact ringRead
    · intro id entry inQueue
      obtain ⟨j, c, ends, sequence, tos, hop, stamp, value, echo, slot, idRead,
        resetRead, itemMatch⟩ := aborts id entry inQueue
      rcases TcpLayerTopFrameHost.slot_before step j c ((clockSlot j c).mpr slot) with
        ⟨jRead, cRead⟩ | ⟨_, other⟩
      · subst j
        rw [cRead] at idRead resetRead
        exact ⟨at_, row1, ends, sequence, tos, hop, stamp, value, echo, newSlot,
          recordRead.trans idRead, by rw [rowShape]; exact resetRead, itemMatch⟩
      · exact ⟨j, c, ends, sequence, tos, hop, stamp, value, echo, other,
          idRead, resetRead, itemMatch⟩
    · intro j c ends sequence tos hop stamp value echo slot resetRead
      rcases TcpLayerTopFrameHost.slot_after step j c slot with
        ⟨jRead, cRead⟩ | ⟨_, old⟩
      · subst j
        rw [cRead, recordRead]
        rw [cRead, rowShape] at resetRead
        exact resetBack at_ row ends sequence tos hop stamp value echo hslot resetRead
      · exact resetBack j c ends sequence tos hop stamp value echo
          ((clockSlot j c).mp old) resetRead
  · rintro ⟨j, c, slot, live, deferred⟩
    rw [deferredMask]
    apply oldQueue.deferred_rows_sync
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape] at live deferred
      exact ⟨at_, row, hslot, live, deferred⟩
    · exact ⟨j, c, (clockSlot j c).mp old, live, deferred⟩
  · intro j c slot live deferred
    rw [deferredAt]
    apply deferredLog
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨jRead, cRead⟩ | ⟨_, old⟩
    · subst j
      rw [cRead, rowShape] at live deferred
      rw [cRead, recordRead]
      exact oldQueue.deferred_row_logged at_ row hslot live deferred
    · exact oldQueue.deferred_row_logged j c ((clockSlot j c).mp old) live deferred
  · intro j c slot live deferred
    rw [deferredAt]
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape] at live deferred ⊢
      exact (oldQueue.deferred_timers at_ row hslot live deferred).frame rfl rfl rfl
    · exact oldQueue.deferred_timers j c ((clockSlot j c).mp old) live deferred
  · intro off j c slot
    have older := oldQueue.reports_owed_sound (finalReportsOff off)
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape]
      exact older at_ row hslot
    · exact older j c ((clockSlot j c).mp old)
  · intro off j c slot
    rw [finalAdvice] at off
    have older := oldQueue.advice_owed_sound off
    rcases TcpLayerTopFrameHost.slot_after step j c slot with
      ⟨_, cRead⟩ | ⟨_, old⟩
    · rw [cRead, rowShape]
      exact older at_ row hslot
    · exact older j c ((clockSlot j c).mp old)
  · obtain ⟨pending, logRead, distinct, sound, lookup⟩ :=
      oldQueue.pending_reports_match
    refine ⟨pending, reportLog.trans logRead, distinct, ?_, ?_⟩
    · intro j c slot
      rcases TcpLayerTopFrameHost.slot_after step j c slot with
        ⟨_, cRead⟩ | ⟨_, old⟩
      · rw [cRead, rowShape]
        exact sound at_ row hslot
      · exact sound j c ((clockSlot j c).mp old)
    · intro id report
      rw [lookup]
      constructor
      · rintro ⟨j, c, slot, idRead, member⟩
        rcases TcpLayerTopFrameHost.slot_before step j c ((clockSlot j c).mpr slot) with
          ⟨jRead, cRead⟩ | ⟨_, other⟩
        · subst j
          rw [cRead] at idRead member
          exact ⟨at_, row1, newSlot, recordRead.trans idRead,
            by rw [rowShape]; exact member⟩
        · exact ⟨j, c, other, idRead, member⟩
      · rintro ⟨j, c, slot, idRead, member⟩
        rcases TcpLayerTopFrameHost.slot_after step j c slot with
          ⟨jRead, cRead⟩ | ⟨_, old⟩
        · subst j
          rw [cRead, recordRead] at idRead
          rw [cRead, rowShape] at member
          exact ⟨at_, row, hslot, idRead, member⟩
        · exact ⟨j, c, (clockSlot j c).mp old, idRead, member⟩

/-- `path_reduction_queue_to` with the calls appended to the log. -/
theorem path_reduction_queue
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {l clockLog batch calls : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow waitToken : U64} {owes : Bool} {stored : flight.Flight Rn}
    (oldQueue : HostQueueInv mem laws s l)
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (hslot : SlotSome mem s at_ row) (newSlot : SlotSome mem final at_ row1)
    (clockSlot : ∀ j c, SlotSome mem sClock j c ↔ SlotSome mem s j c)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.wait_v6 := waitToken,
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (owedRead : final.owed = s.owed) (owedLen : final.owed_len = s.owed_len)
    (owedStart : final.owed_start = s.owed_start)
    (deferredMask : final.deferred_mask = s.deferred_mask)
    (deferredAt : final.deferred_at = s.deferred_at)
    (finalAdvice : final.advice_owed = s.advice_owed)
    (finalReportsOff : final.reports_owed = false → s.reports_owed = false)
    (owedLog : owedState (l ++ calls) = owedState l)
    (reportLog : pendingReports (l ++ calls) = pendingReports l) :
    HostQueueInv mem laws final (l ++ calls) :=
  path_reduction_queue_to oldQueue step hslot newSlot clockSlot rowShape owedRead owedLen owedStart
    deferredMask deferredAt finalAdvice finalReportsOff owedLog reportLog
    (fun _ _ found => List.mem_append_left _ found)

theorem no_new_ack_after_path_reduction {inc next : Inc Msg} {time mtu : Nat}
    (protocol : next.proto = inc.proto ++ [.pathMtuReduced time mtu])
    (agreement : next.agreed = inc.agreed) : TcpLayerTopFrameHostDue.NoNewAck inc next := by
  intro idx rx received needs unanswered
  rw [protocol] at received
  rw [protocol, agreement] at needs unanswered
  by_cases before : idx < inc.proto.length
  · rw [List.getElem?_append_left before] at received
    rw [List.take_append_of_le_length (Nat.le_of_lt before)] at needs unanswered
    refine ⟨received, needs, fun k tx after sent => unanswered k tx after ?_⟩
    have bound := (List.getElem?_eq_some_iff.mp sent).1
    rwa [List.getElem?_append_left bound]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt before)] at received
    cases offset : idx - inc.proto.length <;> simp [offset] at received

theorem path_reduction_due_checks
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow waitToken : U64} {owes changed reportPending : Bool}
    {softError : Option fictionet_interface_datagrams.IcmpMessage}
    {icmp : conn.IcmpReport} {stored : flight.Flight Rn}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathDue : DueInv deviceMtu mem laws sClock cs clockLog)
    (oldActive : ActiveRowInc deviceMtu mem laws sClock cs clockLog at_ row incPath)
    (selectedPath : SlotSome mem sClock at_ row)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.wait_v6 := waitToken,
      incarnation.soft_error := softError,
      changed := changed,
      reports := { row.reports with pending := reportPending, icmp := icmp },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (keepsOwes : row.owes = true → row1.owes = true)
    (lowered : sendMss.val < row.agreed.send_mss.val → owes = true)
    (repliesRead : owedReplies next.agreed next.proto = owedReplies incPath.agreed incPath.proto)
    (sndRead : sndState next.agreed next.proto = sndState incPath.agreed incPath.proto)
    (dueAck : TcpLayerTopFrameHostDue.NoNewAck incPath next)
    (answered : RetransmittedOnExpiry incPath.agreed (entries incPath.log) →
      RetransmittedOnExpiry next.agreed (entries next.log))
    (L' : List (CallsEv Msg) := clockLog ++ batch)
    (deferredLog : ∀ time n, CallsEv.deferred time n ∈ clockLog → CallsEv.deferred time n ∈ L' := by
      exact fun _ _ found => List.mem_append_left _ found) :
    TcpLayerTopFrameHostDue.ChangedDue deviceMtu mem laws final csNext L' at_ row1 next := by
  have recordRead := TcpLayerTopFrameHost.recordId_eq step
  have readyAfter (ready : RowReadyOrDeferred row) : RowReadyOrDeferred row1 := by
    rcases ready with owed | deferred
    · exact Or.inl (keepsOwes owed)
    · exact Or.inr (by rw [rowShape]; exact deferred)
  have clockFloor (before : seq.FAR.val ≤ sClock.clock.val + max 1000 row.rtt.rto.val) :
      seq.FAR.val ≤ final.clock.val + max 1000 row1.rtt.rto.val := by
    rw [rowShape]
    exact Nat.le_trans before (Nat.add_le_add_right step.clk_le _)
  have clockProgress (before : RtoProgressClock row sClock.clock) :
      RtoProgressClock row1 final.clock := by
    rw [rowShape]
    exact before.clock_mono step.clk_le
  have dueProgress {armed : Prop}
      (before : RowReadyOrDeferred row ∨ armed ∨ RtoProgressClock row sClock.clock) :
      RowReadyOrDeferred row1 ∨ armed ∨ RtoProgressClock row1 final.clock := by
    exact before.imp readyAfter (fun rest => rest.imp_right clockProgress)
  have timerRead : row1.timers = row.timers := by rw [rowShape]
  have sendRead : row1.send = row.send := by rw [rowShape]
  refine
    { owed_conn_replies := fun _ pending => ?_
      active_open_syn_due := fun _ state unsent => ?_
      ack_deadline_armed := fun idx rx _ seen needs unanswered => ?_
      unacked_rto_armed := fun time _ onFlight => ?_
      unacked_retransmit_armed := fun _ outstanding => ?_
      zwp_armed := fun window _ read hasData => ?_
      fin_queued_progress := fun _ queued => ?_
      fin_queued_ready := fun _ queued matched hasData free => ?_
      text_kept := fun _ => ?_
      resend_kept := fun _ => ?_
      unsent_progress := fun _ four notSyn hasData matched => ?_
      pending_reset_tracked := fun pending => ?_ }
  · rw [repliesRead] at pending
    have held := pathDue.owed_conn_replies at_ row incPath oldActive pending
    subst rowShape
    exact owedHeld_frame held readyAfter step.clk_le repliesRead rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [rowShape] at state unsent
    rw [sendRead, timerRead]
    rcases pathDue.active_open_syn_due at_ row incPath oldActive state unsent with
      ready | ⟨flight, armed | saturated⟩
    · exact Or.inl (readyAfter ready)
    · exact Or.inr ⟨flight, Or.inl armed⟩
    · exact Or.inr ⟨flight, Or.inr (clockFloor saturated)⟩
  · obtain ⟨seenOld, needsOld, unansweredOld⟩ := dueAck idx rx seen needs unanswered
    obtain ⟨notClosed, notListen, notSyn, deadline⟩ :=
      pathDue.ack_deadline_armed at_ row incPath idx rx oldActive
        seenOld needsOld unansweredOld
    refine ⟨by rw [rowShape]; exact notClosed, by rw [rowShape]; exact notListen,
      by rw [rowShape]; exact notSyn, ?_⟩
    rcases deadline with ⟨ack, owed⟩ | ⟨ack, deferred, reason⟩ | timer
    · exact Or.inl ⟨by rw [rowShape]; exact ack, keepsOwes owed⟩
    · refine Or.inr (Or.inl ⟨by rw [rowShape]; exact ack,
        by rw [rowShape]; exact deferred, ?_⟩)
      rcases reason with logged | passed
      · exact Or.inl (by rw [recordRead]; exact
          (by
            obtain ⟨time, found, early, late⟩ := logged
            exact ⟨time, deferredLog _ _ found, early, late⟩))
      · exact Or.inr (Nat.le_trans passed step.clk_le)
    · exact Or.inr (Or.inr (by rw [rowShape]; exact timer))
  · rw [TcpLayerTopFrameHostDue.earliestOutstanding_congr sndRead] at onFlight
    obtain ⟨less, armed⟩ := pathDue.unacked_rto_armed at_ row incPath time oldActive onFlight
    refine ⟨by rw [rowShape]; exact less, ?_⟩
    rcases armed with ready | armed | far
    · exact Or.inl (readyAfter ready)
    · exact Or.inr (Or.inl (by rw [rowShape]; exact armed))
    · exact Or.inr (Or.inr (clockProgress far))
  · rw [sendRead] at outstanding
    rcases pathDue.unacked_retransmit_armed at_ row incPath oldActive outstanding with
      armed | far | listen
    · exact Or.inl (by rw [timerRead]; exact armed)
    · exact Or.inr (Or.inl (clockProgress far))
    · exact Or.inr (Or.inr (by rw [rowShape]; exact listen))
  · rw [TcpLayerTopFrameHostDue.peerAckWindow_congr sndRead] at read
    rw [rowShape] at hasData
    obtain ⟨persist, retransmit⟩ :=
      pathDue.zwp_armed at_ row incPath window oldActive read hasData
    constructor
    · intro same
      rw [sendRead] at same
      rw [sendRead, timerRead]
      rcases persist same with ready | timer | armed | far
      · exact Or.inl (readyAfter ready)
      · exact Or.inr (Or.inl timer)
      · exact Or.inr (Or.inr (Or.inl armed))
      · exact Or.inr (Or.inr (Or.inr (clockProgress far)))
    · intro ahead
      rw [rowShape] at ahead
      rw [timerRead]
      exact dueProgress (retransmit ahead)
  · rw [rowShape] at queued
    rcases pathDue.fin_queued_progress at_ row incPath oldActive queued with
      ready | flight | timer | saturated
    · exact Or.inl (readyAfter ready)
    · exact Or.inr (Or.inl (by rw [rowShape]; exact flight))
    · exact Or.inr (Or.inr (Or.inl (by rw [rowShape]; exact timer)))
    · exact Or.inr (Or.inr (Or.inr (clockFloor saturated)))
  · rw [rowShape] at queued matched hasData free
    exact (pathDue.fin_queued_ready at_ row incPath oldActive queued matched hasData free).imp
      readyAfter (fun shut => by rw [sendRead]; exact shut)
  · have before := pathDue.text_kept at_ row incPath oldActive
    by_cases less : sendMss.val < row.agreed.send_mss.val
    · exact .of_ready (Or.inl (by rw [rowShape]; exact lowered less))
    · subst rowShape
      exact before.of_frame readyAfter (mss := Nat.le_of_not_lt less)
  · have before := pathDue.resend_kept at_ row incPath oldActive
    subst rowShape
    exact before.of_frame readyAfter step.clk_le (answered := answered)
  · rw [rowShape] at four notSyn hasData matched
    rcases pathDue.unsent_progress at_ row incPath oldActive four notSyn hasData matched with
      ready | timer | saturated
    · exact Or.inl (readyAfter ready)
    · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs timer (by rw [timerRead])
        (by rw [rowShape])))
    · exact Or.inr (Or.inr (clockFloor saturated))
  · apply keepsOwes
    rw [rowShape] at pending
    exact pathDue.pending_reset_tracked at_ row selectedPath pending

theorem path_reduction_row_checks
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch L' : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow waitToken : U64} {owes changed reportPending : Bool}
    {softError : Option fictionet_interface_datagrams.IcmpMessage}
    {icmp : conn.IcmpReport} {stored : flight.Flight Rn}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathRows : RowsInv mem laws config key cookieKey deviceMtu sClock cs clockLog)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.wait_v6 := waitToken,
      incarnation.soft_error := softError,
      changed := changed,
      reports := { row.reports with pending := reportPending, icmp := icmp },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (hft : HasFourTuple row.state) (selectedLive : row.state ≠ .Closed)
    (nextSyns : ourSyns next.proto = ourSyns incPath.proto ∧
      peerSyns next.proto = peerSyns incPath.proto ∧ crossingSyns next.proto = crossingSyns incPath.proto)
    (congestionWellFormed : CongestionWf row1.congestion row1.cc.cubic)
    (flightWf : FlightSlotWf (runsLaw laws) stored row.send.iss row.send.una row.send.max
      row.send_buffer.len)
    (postMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      L' (slotRecordId at_ row) row1 next) :
    TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu final csNext
      L' at_ row1 next := by
  have selectedPath := step.slot
  have matchedPath := step.match0
  have newLive : row1.state ≠ .Closed := by rw [rowShape]; exact selectedLive
  refine
    { cold_mask_sound := ?_
      live_no_reset := ?_
      live_no_close_report := ?_
      est_fin_none := ?_
      est_recv_fin := ?_
      closed_fin_none := ?_
      iss_lt := ?_
      rx_shift_eq := ?_
      retrans_limits_wf := ?_
      next_rtt_default := ?_
      syn_una_iss_sync := ?_
      ts_offset_sync := ?_
      receive_shift_sync := ?_
      pre_sync_clean := ?_
      send_max_le_buf := ?_
      reopen_no_syn_data := ?_
      listen_start_clean := fun starts =>
        (TcpLayerTopFrameHostRows.nextStart_ne_listen _ postMatch.not_ended starts).elim
      all_syns_ws := ?_
      slot_wf := ?_
      closed_inc_ended := ?_
      reopen_saved_sync := ?_ }
  · rw [rowShape]; exact pathRows.cold_mask_sound at_ row selectedPath
  · rw [rowShape]; exact pathRows.live_no_reset at_ row selectedPath
  · rw [rowShape]; exact pathRows.live_no_close_report at_ row selectedPath
  · rw [rowShape]; exact pathRows.est_fin_none at_ row selectedPath
  · rw [rowShape]; exact pathRows.est_recv_fin at_ row selectedPath
  · rw [rowShape]; exact pathRows.closed_fin_none at_ row selectedPath
  · rw [rowShape]; exact pathRows.iss_lt at_ row selectedPath
  · rw [rowShape]; exact pathRows.rx_shift_eq at_ row selectedPath
  · rw [rowShape]; exact pathRows.retrans_limits_wf at_ row selectedPath
  · rw [rowShape]; exact pathRows.next_rtt_default at_ row selectedPath
  · rw [rowShape]; exact pathRows.syn_una_iss_sync at_ row selectedPath
  · rw [rowShape]; exact pathRows.ts_offset_sync at_ row selectedPath
  · rw [rowShape]; exact pathRows.receive_shift_sync at_ row selectedPath
  · rw [rowShape]; exact pathRows.pre_sync_clean at_ row selectedPath
  · rw [rowShape]; exact pathRows.send_max_le_buf at_ row selectedPath
  · intro segment metadata carriedRead
    exact pathRows.reopen_no_syn_data _ matchedPath.in_names incPath
      (TcpLayerTopFrameHost.inc_mem step) segment metadata
      (by rw [← step.start_eq, ← step.carried_eq]; exact carriedRead)
  · rw [nextSyns.1, nextSyns.2.2]
    exact pathRows.all_syns_ws _ matchedPath.in_names incPath
      (TcpLayerTopFrameHost.inc_mem step)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      _, _, nativeFour⟩ := pathRows.slot_wf at_ row selectedPath
    have nextLast := TcpLayerTopFrameHost.getLast_at step
    have idRead := TcpLayerTopFrameHost.recordId_eq step
    have shapeCong := congestionWellFormed
    rw [rowShape] at shapeCong ⊢
    refine { (pathRows.slot_wf at_ row selectedPath) with
        closed := fun closed => (selectedLive closed).elim
        listener := ?_
        connected := ?_
        flight := flightWf }
    · intro listen
      have impossible := hft
      rw [listen] at impossible
      exact impossible.elim
    · intro four
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
        f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, _,
        f27, f28, f29, _, _, _, gen⟩ :=
        (pathRows.slot_wf at_ row selectedPath).connected four
      rw [rowShape] at nextLast idRead postMatch
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
        f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, shapeCong,
        f27, f28, f29, next, nextLast, by rw [idRead]; exact postMatch, gen⟩
  · intro unowned
    exact (unowned ⟨at_, row1, TcpLayerTopFrameHost.slot_at step, newLive,
      rfl, TcpLayerTopFrameHost.recordId_eq step ▸ postMatch⟩).elim
  · intro _ reopened
    have wasReopened : row.reopen.from_tw = true := by
      rw [rowShape] at reopened
      exact reopened
    obtain ⟨state, start, seat⟩ :=
      pathRows.reopen_saved_sync at_ row incPath
        (TcpLayerTopFrameHost.active_before step selectedLive) wasReopened
    exact ⟨by rw [rowShape]; exact state,
      by rw [rowShape]; exact start, by rw [rowShape]; exact seat⟩


theorem path_reduction_not_before_checks
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {sClock final : Tcp M Bf Rn Rw Ow} {cs csNext : Nat → List (Inc Msg)}
    {clockLog batch : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {incPath next : Inc Msg}
    {pathMss sendMss congestionMss congestionWindow waitToken : U64} {owes : Bool} {stored : flight.Flight Rn}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      clockLog batch t at_ row row1 init incPath next)
    (pathNotBefore : NotBeforeInv deviceMtu mem laws sClock cs clockLog)
    (oldActive : ActiveRowInc deviceMtu mem laws sClock cs clockLog at_ row incPath)
    (livePath : row.state ≠ .TimeWait)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.wait_v6 := waitToken,
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (keepsOwes : row.owes = true → row1.owes = true)
    (L' : List (CallsEv Msg) := clockLog ++ batch) :
    TcpLayerTopFrameHostDue.ChangedNotBefore deviceMtu mem laws final csNext
      L' at_ row1 next := by
  have selectedPath := step.slot
  refine
    { rto_floor := fun _ => ?_
      persist_floor := fun _ => ?_
      persist_at_una := fun _ => ?_
      time_wait_exact := fun _ => ?_
      time_wait_only := ?_
      user_timeout_valid := ?_
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := ?_
      timers_wake_eq := ?_ }
  · rw [rowShape]; exact pathNotBefore.rto_floor at_ row incPath oldActive
  · rw [rowShape]; exact pathNotBefore.persist_floor at_ row incPath oldActive
  · rw [rowShape]
    exact (pathNotBefore.persist_at_una at_ row incPath oldActive).clock_mono step.clk_le
  · intro waited
    rw [rowShape] at waited
    exact (livePath waited).elim
  · rw [rowShape]; exact pathNotBefore.time_wait_only at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.user_timeout_valid at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.idle_positive_and_eligible at_ row selectedPath
  · have mask : row1.cold_mask = row.cold_mask := by rw [rowShape]
    have old := pathNotBefore.idle_deadlines_exact at_ row selectedPath
    refine ⟨by rw [rowShape]; exact old.1, by rw [rowShape]; exact old.2.1,
      by rw [rowShape]; exact old.2.2.1, by rw [rowShape]; exact old.2.2.2.1, ?_⟩
    exact old.2.2.2.2.frame (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape])
      (fun ready eligible => (ready (by rw [rowShape] at eligible; exact eligible)).imp keepsOwes
        (fun put => by rw [mask]; exact put))
  · rw [rowShape]; exact pathNotBefore.rtt_min_floor at_ row selectedPath
  · rw [rowShape]; exact pathNotBefore.timers_wake_eq at_ row selectedPath

end TcpLayerTopHandshakeArriveIcmpEnd
