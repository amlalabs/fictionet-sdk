import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Timers.Tick.Rfc
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Data.Rfc.React.Trace
import TcpLayer.Lemmas.Timers.Tick.Return.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Recoverable.EndpointFinish
import TcpLayer.Lemmas.Recoverable.Tags
/-! # A passive SYN-RECEIVED back to LISTEN: the step's facts

`endNextStep_listen` builds `EndNextStep` (`TcpLayerTopHandshakeSynRecvEndNextDefs`)
for the return to LISTEN: the row after is `listenRow` (the row
`arrive.Conn.listen_again` makes, `listen_again_spec`) and the next log is
`listenNext`. It reads the SYN-RECEIVED row's slot as the invariant holds it
before the arrival; the arrival's own facts (the ended log's trace, the host
state after) come with the call.

Also here, for both cases of the step:

* `incReopens_end_next`: the record's logs with the ended log and a next
  log that is not reopened keep `IncReopens`, given the ended log was not a
  resumed one and, when it was reopened, its `ReopenOkUntimed` against the
  log before it.
* `cold_mask_clear_deferred_bits`: clearing `COLD_DEFERRED` keeps the
  `COLD_TX` and `COLD_RX` bits.

Three facts come in as hypotheses until `TcpLayerTopInv` keeps them (board,
Worker 2, 18:05 and 19:05): the returned LISTEN row's `unique_listen`
(`hlisten`), the record's latest passive OPEN awaiting the row's bound and
port (`hawait`), and that a SYN-RECEIVED log is not a resumed one (`hnres`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListenSlot


open TcpLayerTopRecoverable (current_last total) in
open TcpLayerTopTimersTickReads (extendMany extendMany_log extendMany_own_length) in
/-- The record holds no TCB between taking the reset and queuing its report. -/
theorem passive_reset_prefix_tcbs {M : Type} (pre : List (Inc M)) (inc : Inc M)
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) (x : Rx) (m : RecvMore)
    (action : x.d.action = .toListen) :
    ∀ j, j ≤ ([Entry.received x m] : List (Entry M)).length → ∀ p,
      p ∈ (stateOf (pre ++ [extendMany inc
        ((([Entry.received x m] : List (Entry M)).take j).map Ev.entry)])
        (total pre + inc.own.length + j) aw).tcbs →
      p ∈ (stateOf (pre ++ [inc]) (total pre + inc.own.length) aw).tcbs := by
  intro j bound p held
  have atMostOne : j ≤ 1 := bound
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa [extendMany] using held
  · let after := extendMany inc [.entry (.received x m)]
    have length : after.own.length = inc.own.length + 1 := by
      rw [extendMany_own_length, List.length_singleton]
    change p ∈ (stateOf (pre ++ [after]) (total pre + inc.own.length + 1) aw).tcbs at held
    rw [Nat.add_assoc, ← length] at held
    unfold stateOf at held
    rw [current_last after pre] at held
    have projected : after.proto = inc.proto ++ [.received x] := by
      change proj (entries after.log) = _
      rw [extendMany_log, TcpLayerTopDataRfc.entries_snoc_entry,
        TcpLayerTopDataRfc.proj_append, show proj [Entry.received x m] = [.received x] from rfl]
      rfl
    have ends : ended after.proto = true := by
      rw [projected]
      exact ended_snoc_toListen _ _ action
    simp [show proj (entries (after.carried ++ after.own)) = after.proto from rfl, ends] at held

open TcpLayerTopRecoverable (current_last extendLast total) in
open TcpLayerTopTimersTickReads (tickTag tagOk_tickTag extendMany extendMany_log extendMany_own_length) in
open TcpLayerTopTimersTickReturnReads (csEnd endIncWith) in
/-- A passive reset and its abandoned SEND report end the old host record
before its listener resumes. -/
theorem hostReads_passive_reset_listen {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn B E} {inc : Inc Msg} {init : List (Inc Msg)}
    {x : Rx} {m : RecvMore} (octets : Nat)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (oldRecord : cs nm = init ++ [inc])
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (state : row.state = .SynReceived) (passive : row.opened = .Passive)
    (notReopened : row.reopen.from_tw = false)
    (action : x.d.action = .toListen)
    (fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (time : ∀ ev ∈ toHostLog l, ∀ t, ev.time = some t → t ≤ x.t)
    (free : ∀ aw, awaitsAt nm (toHostLog l) = some aw → ¬ otherListenerAt cs (toHostLog l) nm aw)
    (endOk : (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).Ok
      (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (nextOk : (listenNext inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (reopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      (init ++ [endIncWith inc [.received x m] (.report x.t (.abandoned octets)), listenNext inc x m])) :
    let report : Entry Msg := .report x.t (.abandoned octets)
    let after := endIncWith inc [.received x m] report
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned octets)]))
      (csEnd cs nm init after [listenNext inc x m]) := by
  intro report after
  let next := listenNext inc x m
  let final := csEnd cs nm init after [next]
  have before := reads.1 nm matched.in_names
  rw [oldRecord] at before
  have index : (subLog nm (toHostLog l)).length = total init + inc.own.length := by
    have count := congrArg List.length before.2.2.2.2.2.1
    simpa [total] using count
  have records (n : Nat) : recordAt final (toHostLog l) n = recordAt cs (toHostLog l) n :=
    TcpLayerTopTimersTickReturnReads.recordAt_endIncWith_before
      (next := next) oldRecord (Nat.le_of_eq index) [.received x m] report n
  have heldBefore : held final (toHostLog l) = held cs (toHostLog l) := by
    unfold held
    simp only [records]
  have priorPhase : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]
    simp [rowPhase, state]
  have holds : (recordAt cs (toHostLog l) nm).tcbs = [inc.pair] := by
    unfold recordAt stateOf
    rw [oldRecord, index, current_last]
    simp [show proj (entries (inc.carried ++ inc.own)) = inc.proto from rfl, matched.not_ended,
      priorPhase]
  have pair : pairOf inc.pair x = inc.pair := by
    unfold pairOf
    rw [fits.1, fits.2.1]
  have endedLog : after.log = (endInc inc x m).log ++ [.entry report] := by
    change (endIncWith inc [.received x m] report).log = _
    rw [TcpLayerTopTimersTickReturnReads.endIncWith, extendMany_log]
    simp [endInc, Conn.log, List.append_assoc]
  have oldProto : (endInc inc x m).proto = inc.proto ++ [.received x] := by
    change proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry,
      TcpLayerTopDataRfc.proj_append, show proj [Entry.received x m] = [.received x] from rfl]
    rfl
  have sameProto : after.proto = (endInc inc x m).proto := by
    change proj (entries after.log) = proj (entries (endInc inc x m).log)
    rw [endedLog, TcpLayerTopDataRfc.entries_snoc_entry, TcpLayerTopDataRfc.proj_append,
      show proj [report] = [] from rfl, List.append_nil]
  have starts : nextStart after.toConn (init.getLast?.map Inc.toConn) =
      nextStart (endInc inc x m).toConn (init.getLast?.map Inc.toConn) := by
    unfold nextStart
    rw [show after.toConn.proto = (endInc inc x m).toConn.proto from sameProto,
      show after.toConn.start = (endInc inc x m).toConn.start from rfl]
  have follows : Follows (init.getLast?.map Inc.toConn) after.toConn next.toConn := by
    have old := follows_listenNext (init.getLast?.map Inc.toConn) matched state passive notReopened x m action
    refine ⟨by rw [show after.toConn.proto = (endInc inc x m).toConn.proto from sameProto]; exact old.1,
      by rw [starts]; exact old.2.1, ?_⟩
    change next.carried = listenCarried inc.agreed after.log
    rw [endedLog, TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart]
    · exact old.2.2
    · change phase inc.agreed (endInc inc x m).proto ≠ .start
      rw [oldProto]
      exact phase_ne_start_of_synReceived _ _ _ priorPhase
    · intro t c impossible
      change (.report x.t (.abandoned octets) : Entry Msg) = .user t c at impossible
      cases impossible
    · intro ev impossible
      change (none : Option Event) = some ev at impossible
      cases impossible
  have tailCurrent : current (init ++ [after, next])
      (total init + inc.own.length + 1 + 1) = some (next, next.carried) := by
    have new := TcpLayerTopTimersTickShared.current_reincarnate_new
      (extendMany inc [.entry (.received x m)]) next (.entry report) init
    have afterEq : extendLast (extendMany inc [.entry (.received x m)]) (.entry report) = after := by
      simp [after, endIncWith, extendMany, extendLast, List.append_assoc]
    rw [extendMany_own_length, List.length_singleton, afterEq] at new
    simpa only [Nat.add_assoc] using new
  obtain ⟨_, listens, _, _, waits, _, _⟩ := matched.syn_recv_listen_carried state passive notReopened
  have nextListen : TcpProtoSpec.HostForm.listens next.carried = true := by
    rw [show next.carried = _ from listenNext_carried matched state x m]
    exact listens
  have nextProto : proj (entries next.carried) = [] := by
    have same := listenNext_proto matched state passive notReopened x m
    change proj (entries (next.carried ++ [])) = [] at same
    simpa only [List.append_nil] using same
  have built := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate_entries_of_mid_tcbs
    (c_new := next) reads matched.in_names oldRecord rfl [.received x m] report time
    (by intro e he; simp only [List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he;
        rcases he with rfl | rfl <;> rfl)
    (by
      intro e he
      simp only [List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · unfold TagOk Fits tickTag
        refine ⟨fun q hq => (Option.some.inj hq).symm, fun _ => rfl, ?_, trivial⟩
        intro lp rp la fields
        simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at fields
        obtain ⟨rfl, rfl, rfl⟩ := fields
        exact fits
      · exact tagOk_tickTag (by trivial))
    (by intro e he; simp only [List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he;
        rcases he with rfl | rfl <;> rfl)
    (passive_reset_prefix_tcbs init inc (awaitsAt nm (toHostLog l)) x m action)
    rfl rfl (listenNext_not_ended matched state passive notReopened x m) follows
    (by
      intro _
      have absent : ¬ ∃ aw, awaitsAt nm (toHostLog l) = some aw ∧ otherListenerAt cs (toHostLog l) nm aw := by
        rintro ⟨aw, wait, overlap⟩
        exact free aw wait overlap
      refine ⟨⟨?_, fun h => (absent h).elim⟩, ⟨fun _ => absent, fun _ => rfl⟩⟩
      intro impossible
      change Start.listen = Start.fresh at impossible
      cases impossible)
    (by
      intro j tag atTag
      cases j with
      | zero =>
        simp only [List.singleton_append, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at atTag
        subst tag
        simp only [List.take_zero, List.map_nil, List.append_nil]
        change EvOk final (toHostLog l) (.conn nm (tickTag inc.pair (.received x m)))
        simp only [EvOk, tickTag]
        rw [heldBefore, pair]
        refine ⟨.tcb inc.pair, dispatch, ?_, fun _ impossible => by cases impossible⟩
        change (recordAt final (toHostLog l) nm).tcbs = [inc.pair]
        rw [records, holds]
      | succ j =>
        cases j with
        | zero =>
          simp [List.singleton_append] at atTag
          subst tag
          trivial
        | succ j => simp [List.singleton_append] at atTag)
    (by
      intro aw member
      exact free aw (TcpLayerTopTimersTickShared.stateOf_listening_eq member))
    (by
      intro p member
      have hm : p ∈ (stateOf (init ++ [after, next])
          (total init + inc.own.length + 1 + 1) (awaitsAt nm (toHostLog l))).tcbs := member
      unfold stateOf at hm
      rw [tailCurrent] at hm
      simp [nextProto, nextListen, waits, show ended ([] : List Event) = false from rfl,
        show phase next.agreed [] = .start from rfl] at hm)
    endOk nextOk reopens
  rw [toHostLog_append]
  exact built

open TcpLayerTopRecoverable (current_last stateOf_congr total) in
open TcpLayerTopTimersTickReads (tickTag tagOk_tickTag extendMany extendMany_log extendMany_own_length
  current_key_extendMany csAppend hostReads_append_entries_checked) in
open TcpLayerTopTimersTickReturnReads (csEnd endIncWith) in
/-- A conflicting listener keeps the abandoned SEND report on the ended
incarnation and starts no new one. -/
theorem hostReads_passive_reset_closed {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn B E} {inc : Inc Msg} {init : List (Inc Msg)}
    {x : Rx} {m : RecvMore} (octets : Nat)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (oldRecord : cs nm = init ++ [inc])
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (state : row.state = .SynReceived) (notReopened : inc.start ≠ .reopened)
    (action : x.d.action = .toListen)
    (fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address)
    (dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (time : ∀ ev ∈ toHostLog l, ∀ t, ev.time = some t → t ≤ x.t)
    (blocked : ∃ aw, awaitsAt nm (toHostLog l) = some aw ∧ otherListenerAt cs (toHostLog l) nm aw)
    (endOk : (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).Ok
      (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (reopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      (init ++ [endIncWith inc [.received x m] (.report x.t (.abandoned octets))])) :
    let report : Entry Msg := .report x.t (.abandoned octets)
    let after := endIncWith inc [.received x m] report
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned octets)]))
      (csEnd cs nm init after []) := by
  intro report after
  let takeTag : Tagged Msg := tickTag inc.pair (.received x m)
  let reportTag : Tagged Msg := tickTag inc.pair report
  let tags := [takeTag, reportTag]
  let tagsEv := tags.map (·.ev)
  let grown := csAppend cs nm init inc tagsEv
  have afterEq : extendMany inc tagsEv = after := rfl
  have grownEq : grown = csEnd cs nm init after [] := by
    funext n
    by_cases selected : n = nm
    · simp [grown, csAppend, csEnd, selected, afterEq]
    · simp [grown, csAppend, csEnd, selected]
  have before := reads.1 nm matched.in_names
  rw [oldRecord] at before
  have index : (subLog nm (toHostLog l)).length = total init + inc.own.length := by
    have count := congrArg List.length before.2.2.2.2.2.1
    simpa [total] using count
  have records (n : Nat) : recordAt grown (toHostLog l) n = recordAt cs (toHostLog l) n := by
    unfold recordAt
    by_cases selected : n = nm
    · subst n
      rw [show grown nm = init ++ [extendMany inc tagsEv] by simp [grown, csAppend], oldRecord, index]
      exact stateOf_congr _ (current_key_extendMany inc tagsEv init _ (Nat.le_refl _))
    · rw [show grown n = cs n by simp [grown, csAppend, selected]]
  have heldBefore : held grown (toHostLog l) = held cs (toHostLog l) := by
    unfold held
    simp only [records]
  have priorPhase : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]
    simp [rowPhase, state]
  have holds : (recordAt cs (toHostLog l) nm).tcbs = [inc.pair] := by
    unfold recordAt stateOf
    rw [oldRecord, index, current_last]
    simp [show proj (entries (inc.carried ++ inc.own)) = inc.proto from rfl, matched.not_ended, priorPhase]
  have pair : pairOf inc.pair x = inc.pair := by
    unfold pairOf
    rw [fits.1, fits.2.1]
  have afterProto : after.proto = inc.proto ++ [.received x] := by
    change proj (entries (endIncWith inc [.received x m] report).log) = _
    have suffix : proj (entries (([Entry.received x m] ++ [report]).map Ev.entry)) = [.received x] := rfl
    rw [endIncWith, extendMany_log, TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append, suffix]
    rfl
  have ended : TcpProtoSpec.ended after.proto = true := by
    rw [afterProto]
    exact ended_snoc_toListen _ _ action
  have terminal : nextStart after.toConn = .listen := by
    unfold nextStart
    rw [show after.toConn.proto = _ from afterProto, List.getLast?_concat]
    simp [action, show after.toConn.start = inc.start from rfl, notReopened]
  have read := hostReads_append_entries_checked reads matched.in_names oldRecord tags time
    (by
      intro tag member
      simp only [tags, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl)
    (by
      intro tag member
      simp only [tags, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · unfold takeTag TagOk Fits tickTag
        refine ⟨fun q hq => (Option.some.inj hq).symm, fun _ => rfl, ?_, trivial⟩
        intro lp rp la fields
        simp only [Ev.ends, Option.some.injEq, Prod.mk.injEq] at fields
        obtain ⟨rfl, rfl, rfl⟩ := fields
        exact fits
      · exact tagOk_tickTag (by trivial))
    (by
      intro tag member
      simp only [tags, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl)
    (by
      intro j tag atTag
      cases j with
      | zero =>
        simp only [tags, List.getElem?_cons_zero, Option.some.injEq] at atTag
        subst tag
        simp only [List.take_zero, List.map_nil, List.append_nil]
        change EvOk grown (toHostLog l) (.conn nm takeTag)
        simp only [takeTag, EvOk, tickTag]
        rw [heldBefore, pair]
        refine ⟨.tcb inc.pair, dispatch, ?_, fun _ impossible => by cases impossible⟩
        change (recordAt grown (toHostLog l) nm).tcbs = [inc.pair]
        rw [records, holds]
      | succ j =>
        cases j with
        | zero =>
          simp [tags] at atTag
          subst tag
          trivial
        | succ j => simp [tags] at atTag)
    (fun _ => Or.inr ⟨terminal, by simp [tags], blocked⟩)
    (by
      intro prefixTags sub nonempty p member
      have len := sub.length_le
      have low : 0 < prefixTags.length := List.length_pos_iff.mpr nonempty
      have two : tags.length = 2 := rfl
      have prefixEq := List.prefix_iff_eq_take.mp sub
      rcases (show prefixTags.length = 1 ∨ prefixTags.length = 2 by omega) with one | all
      · rw [one] at prefixEq
        have ht : tags.take 1 = [takeTag] := rfl
        rw [ht] at prefixEq
        subst prefixTags
        exact passive_reset_prefix_tcbs init inc (awaitsAt nm (toHostLog l)) x m action 1
          (Nat.le_refl _) p member
      · rw [all, ← two, List.take_length] at prefixEq
        subst prefixTags
        have length : after.own.length = inc.own.length + tags.length := by
          rw [← afterEq, extendMany_own_length, List.length_map]
        change p ∈ (stateOf (init ++ [after]) (total init + inc.own.length + tags.length)
          (awaitsAt nm (toHostLog l))).tcbs at member
        rw [Nat.add_assoc, ← length] at member
        unfold stateOf at member
        rw [current_last] at member
        simp [show proj (entries (after.carried ++ after.own)) = after.proto from rfl, ended] at member)
    endOk reopens
  rw [toHostLog_append]
  exact grownEq ▸ read

/-- All bytes still in the send ring are queued while SYN-RECEIVED has sent
at most its SYN,ACK. -/
theorem queued_of_synRecvMax {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc) (state : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1) :
    queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have maxText : row.send.max.val ≤ textStart row :=
    Nat.le_trans sendMax (Nat.le_max_right _ _)
  rw [queued, matched.written_eq four, Nat.max_eq_right maxText]
  omega

/-- The native saturating report still covers all SEND bytes dropped by this reset. -/
theorem abandoned_total_covers_queue {B E : Type} (row : conn.Conn B E) :
    row.send_buffer.len.val ≤
      (core.num.U64.saturating_add row.reports.abandoned
        (UScalar.cast .U64 row.send_buffer.len)).val := by
  rw [core.num.U64.saturating_add_val_eq, TcpLayerScoreboard.cast_usize_u64]
  apply Nat.le_min.mpr
  constructor
  · have bound := (UScalar.cast .U64 row.send_buffer.len).hBounds
    rw [TcpLayerScoreboard.cast_usize_u64] at bound
    rw [UScalar.max_def]
    change row.send_buffer.len.val ≤ 2 ^ 64 - 1
    change row.send_buffer.len.val < 2 ^ 64 at bound
    omega
  · omega

/-- The report immediately following the reset has the required cause and byte count. -/
theorem abandoned_report_response {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (octets : Nat)
    (action : x.d.action = .toListen) (rst : x.seg.header.flags.rst = true)
    (positive : 0 < queued a tr) (covers : queued a tr ≤ octets) :
    let before := tr ++ [.received x m]
    let after := before ++ [.report x.t (.abandoned octets)]
    ∃ j x' m', inResponse after j before.length = true ∧
      before[j]? = some (.received x' m') ∧ x'.d.action = .toListen ∧
      x'.seg.header.flags.rst = true ∧ 0 < queued a (before.take j) ∧
      queued a (before.take j) ≤ octets := by
  intro before after
  have len : before.length = tr.length + 1 := by simp [before]
  refine ⟨tr.length, x, m, by rw [len]; exact inResponse_next _ _, by simp [before], action, rst, ?_, ?_⟩
  · simpa only [before, List.take_left] using positive
  · simpa only [before, List.take_left] using covers

/-- Append the report to the ended passive connection's receive trace. -/
theorem endpointTrace_abandoned_report {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    (x : Rx) (m : RecvMore) (octets : Nat)
    (action : x.d.action = .toListen) (rst : x.seg.header.flags.rst = true)
    (positive : 0 < queued a tr) (covers : queued a tr ≤ octets)
    (time : ∀ e ∈ tr, e.time ≤ x.t)
    (receive : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened)
    (noPending : NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.received x m, .report x.t (.abandoned octets)]) reopened := by
  let before := tr ++ [Entry.received x m]
  have len : before.length = tr.length + 1 := by simp [before]
  have tailIndex {i : Nat} (hi : i + 1 = before.length) : i = tr.length := by omega
  have tail : before[tr.length]? = some (.received x m) := by simp [before]
  have valid : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (before ++ [.report x.t (.abandoned octets)]) reopened := by
    apply TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
      (Or.inr (Or.inr ⟨x.t, .abandoned octets, rfl⟩)) receive
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact time e he
      · rw [List.mem_singleton] at he
        subst e
        exact Nat.le_refl _
    · intro i hi
      obtain rfl := tailIndex hi
      refine ⟨?_, ?_⟩
      · intro y my found reset
        rw [tail] at found
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj found)
        rw [action] at reset
        cases reset
      · intro _ _ found _
        rw [tail] at found
        cases found
    · intro i _ _ hi found
      obtain rfl := tailIndex hi
      rw [tail] at found
      cases found
    · intro i _ hi found
      obtain rfl := tailIndex hi
      rw [tail] at found
      cases found
    · exact noPending.2.2.2.2.1
    · exact noPending.2.2.2.2.2.2.2.2.2.2.1
    · intro i _ hi found
      obtain rfl := tailIndex hi
      rw [tail] at found
      cases found
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ _ _ impossible
      cases impossible
    · intro t report actual
      obtain ⟨rfl, rfl⟩ := Entry.report.inj actual
      exact abandoned_report_response a tr x m octets action rst positive covers
  simpa [before, List.append_assoc] using valid

open TcpLayerTopTimersTickReads (extendMany extendMany_log) in
open TcpLayerTopTimersTickReturnReads (endIncWith) in
/-- The validated reset and its report belong to the same ended incarnation. -/
theorem endInc_passive_reset_report_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    (inc : Inc Msg) (x : Rx) (m : RecvMore) (octets : Nat)
    (action : x.d.action = .toListen) (rst : x.seg.header.flags.rst = true)
    (positive : 0 < queued inc.agreed (entries inc.log))
    (covers : queued inc.agreed (entries inc.log) ≤ octets)
    (time : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (receive : (endInc inc x m).Ok cfgOf secret tolPpm cfg)
    (noPending : NoPendingEndpointObligations cfg inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened) :
    (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).Ok cfgOf secret tolPpm cfg := by
  let endedRow := endIncWith inc [.received x m] (.report x.t (.abandoned octets))
  obtain ⟨net, network, oldOwn, oldTrace⟩ := receive
  refine ⟨net, network, ?_, ?_⟩
  · intro e member
    change e ∈ inc.own ++ [.entry (.received x m), .entry (.report x.t (.abandoned octets))] at member
    rw [show inc.own ++ [.entry (.received x m), .entry (.report x.t (.abandoned octets))] =
      (endInc inc x m).own ++ [.entry (.report x.t (.abandoned octets))] by
        simp [endInc, List.append_assoc]] at member
    rcases List.mem_append.mp member with old | new
    · exact oldOwn e old
    · rw [List.mem_singleton] at new
      subst e
      trivial
  · have original : entries (endInc inc x m).log = entries inc.log ++ [.received x m] := by
      change entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) = _
      rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
      rfl
    rw [original] at noPending oldTrace
    change EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed
      (entries endedRow.log) inc.start.isReopened
    have finished : entries endedRow.log =
        entries inc.log ++ [.received x m, .report x.t (.abandoned octets)] := by
      change entries (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).log = _
      rw [endIncWith, extendMany_log, TcpLayerTopDataRfc.entries_append]
      rfl
    rw [finished]
    exact endpointTrace_abandoned_report x m octets action rst positive covers time oldTrace noPending

/-- Replacing the abandoned-SEND total preserves all other report kinds. -/
theorem rowPendingReports_replace_abandoned {B E : Type} (row : conn.Conn B E) (amount : U64)
    (positive : 0 < amount.val) (r : Report) :
    r ∈ rowPendingReports { row with reports := { row.reports with abandoned := amount, pending := true } } ↔
      r = .abandoned amount.val ∨ (r ∈ rowPendingReports row ∧ ¬ ∃ n, r = .abandoned n) := by
  have splitReports (c : conn.Conn B E) :
      rowPendingReports c = rowPendingReports { c with reports.abandoned := 0#u64 } ++
        (if 0 < c.reports.abandoned.val then [.abandoned c.reports.abandoned.val] else []) := by
    cases hc : c.reports.close <;> simp [rowPendingReports, hc, List.append_assoc]
  have oldReport (n : Nat) :
      Report.abandoned n ∉ rowPendingReports { row with reports.abandoned := 0#u64 } := by
    cases hc : row.reports.close <;> cases hu : row.reports.urgent <;>
      cases hi : row.reports.icmp.active <;> cases hr : row.reports.r1 <;>
      simp [rowPendingReports, hc, hu, hi, hr]
  let newRow : conn.Conn B E := { row with reports := { row.reports with abandoned := amount, pending := true } }
  have newShape : rowPendingReports newRow =
      rowPendingReports { row with reports.abandoned := 0#u64 } ++ [.abandoned amount.val] := by
    rw [splitReports newRow]
    change rowPendingReports { row with reports.abandoned := 0#u64 } ++
      (if 0 < amount.val then [.abandoned amount.val] else []) = _
    rw [ite_eq_left positive]
  change r ∈ rowPendingReports newRow ↔ _
  rw [newShape, splitReports row]
  by_cases abandoned : ∃ n, r = .abandoned n
  · obtain ⟨n, rfl⟩ := abandoned
    simp [List.mem_append, oldReport]
  · have different (n : Nat) : r ≠ .abandoned n := fun eq => abandoned ⟨n, eq⟩
    by_cases oldPositive : 0 < row.reports.abandoned.val <;>
      simp [List.mem_append, abandoned, different, oldPositive]

open TcpLayerTopCloseReports in
/-- Queueing the new total replaces any earlier abandoned-SEND report for this record. -/
theorem upsertReport_abandoned_spec (prs : List (Nat × Report)) (nm octets : Nat)
    (nodup : prs.Nodup) (unique : NoDupSlot prs) :
    (upsertReport prs nm (.abandoned octets)).Nodup ∧
      ∀ n r, (n, r) ∈ upsertReport prs nm (.abandoned octets) ↔
        (n = nm ∧ r = .abandoned octets) ∨
        ((n, r) ∈ prs ∧ ¬ (n = nm ∧ ∃ old, r = .abandoned old)) := by
  have same (r : Report) :
      sameReportSlot r (.abandoned octets) = true ↔ ∃ old, r = .abandoned old := by
    cases r <;> simp [sameReportSlot]
  rcases upsertReport_cases prs nm (.abandoned octets) with
    ⟨absent, perm⟩ | ⟨old, tail, before, oldSlot, after⟩
  · refine ⟨perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, nodup⟩), fun n r => ?_⟩
    · exact fun member => absent _ member ⟨rfl, rfl⟩
    · rw [perm.mem_iff, List.mem_cons, Prod.mk.injEq]
      exact or_congr Iff.rfl ⟨fun member => ⟨member, fun ⟨atName, slot⟩ =>
        absent (n, r) member ⟨atName, (same r).mpr slot⟩⟩, And.left⟩
  · have tailUnique := noDupSlot_perm before unique
    rw [NoDupSlot, List.pairwise_cons] at tailUnique
    have absent : ∀ p ∈ tail, ¬ (p.1 = nm ∧ sameReportSlot p.2 (.abandoned octets) = true) := by
      rintro p member ⟨atName, slot⟩
      exact tailUnique.1 p member ⟨atName.symm, sameReportSlot_trans oldSlot (sameReportSlot_symm slot)⟩
    have nodupTail := (List.nodup_cons.mp (before.nodup_iff.mp nodup)).2
    refine ⟨after.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, nodupTail⟩), fun n r => ?_⟩
    · exact fun member => absent _ member ⟨rfl, rfl⟩
    · rw [after.mem_iff, before.mem_iff]
      simp only [List.mem_cons, Prod.mk.injEq]
      apply or_congr Iff.rfl
      constructor
      · intro member
        exact ⟨Or.inr member, fun ⟨atName, slot⟩ =>
          absent (n, r) member ⟨atName, (same r).mpr slot⟩⟩
      · rintro ⟨⟨rfl, rfl⟩ | member, different⟩
        · exact (different ⟨rfl, (same _).mp oldSlot⟩).elim
        · exact member

open TcpLayerTopCloseReports in
/-- The reset queues or coalesces the abandoned report on exactly the selected record. -/
theorem pendingReports_passive_reset {B E : Type} {l : List (CallsEv Msg)}
    (nm : Nat) (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (row after : conn.Conn B E) (amount : U64)
    (positive : 0 < amount.val)
    (reported : after.reports = { row.reports with abandoned := amount, pending := true })
    (prs : List (Nat × Report)) (before : pendingReports l = some prs)
    (nodup : prs.Nodup) (unique : NoDupSlot prs)
    (own : ∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) :
    ∃ next, pendingReports (l ++ [endEv nm inc.pair x m, .queueReport nm x.t (.abandoned amount.val)])
        = some next ∧ next.Nodup ∧
      ∀ n r, (n, r) ∈ next ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
        (n = nm ∧ r ∈ rowPendingReports after) := by
  obtain ⟨nextNodup, members⟩ := upsertReport_abandoned_spec prs nm amount.val nodup unique
  refine ⟨upsertReport prs nm (.abandoned amount.val), ?_, nextNodup, fun n r => ?_⟩
  · unfold pendingReports at before ⊢
    rw [pendingReportsFrom_append, before]
    rfl
  · have afterReports : rowPendingReports after =
        rowPendingReports { row with reports := { row.reports with abandoned := amount, pending := true } } := by
      unfold rowPendingReports
      rw [reported]
    rw [members, afterReports, rowPendingReports_replace_abandoned row amount positive r]
    by_cases selected : n = nm
    · subst n
      rw [own]
      simp
    · simp [selected]

/-! ## `IncReopens` with the ended log and the next one -/

theorem incReopens_end_next {M Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} (inc inc1 d : Inc M) :
    ∀ (init : List (Inc M)),
    IncReopens cfgOf secret tolPpm (init ++ [inc]) →
    inc.start.isResumed = false →
    inc1.start = inc.start →
    d.start ≠ .reopened →
    (∀ b, init.getLast? = some b → inc.start = .reopened → ∀ net, network b.pair = some net →
      ReopenOkUntimed cfgOf secret net tolPpm b.agreed b.proto inc1.agreed inc1.proto
        (proj (entries (resumedOwn [d.toConn])))) →
    IncReopens cfgOf secret tolPpm (init ++ [inc1, d])
  | [], _, _, _, hd, _ => ⟨fun h => absurd h hd, trivial⟩
  | [a], _, _, hs1, hd, hlast =>
    ⟨fun h net hnet => hlast a rfl (by rw [← hs1]; exact h) net hnet, ⟨fun h => absurd h hd, trivial⟩⟩
  | a :: b :: t, h, hnres, hs1, hd, hlast => by
    simp only [List.cons_append] at h ⊢
    refine ⟨fun hb net hnet => ?_, ?_⟩
    · have hown : resumedOwn ((t ++ [inc1, d]).map Inc.toConn) =
          resumedOwn ((t ++ [inc]).map Inc.toConn) := by
        cases t with
        | nil =>
          simp only [List.nil_append, List.map_cons, resumedOwn, hs1, hnres]
          simp
        | cons c t' => simp [resumedOwn]
      rw [hown]
      exact h.1 hb net hnet
    · have := incReopens_end_next inc inc1 d (b :: t) h.2 hnres hs1 hd (fun b' hb' => by
        apply hlast b'
        rw [List.getLast?_cons_cons]; exact hb')
      simpa only [List.cons_append] using this

/-! ## The LISTEN row's slot -/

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

theorem listenRow_deferred {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) :
    ((listenRow row rs).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 :=
  (cold_mask_clear_deferred_bits row.cold_mask).1

theorem listenRow_cold {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState)
    (hrs : rs.from_tw = false) (h : ColdMaskSound row) : ColdMaskSound (listenRow row rs) := by
  obtain ⟨_, htx, hrx⟩ := cold_mask_clear_deferred_bits row.cold_mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · show ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [htx]
    apply h.1
    simp only [coldTx, listenRow, Bool.or_eq_true, Bool.and_eq_true] at ht ⊢
    simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, false_and, or_false] at ht
    tauto
  · show ((row.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [hrx]
    apply h.2
    simp only [coldRx, listenRow, hrs, Bool.or_eq_true, Bool.false_eq_true, false_or, or_false] at hr ⊢
    tauto

theorem runsInv_empty {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize } lo hi := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · show TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view r.rows) 0#usize)
    simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx
    simp [TcpLayerSackInv.boardOf] at hx

theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨h1, _, _, _⟩ := h
  refine ⟨h1, by simp, fun hc => by simpa using hc, fun _ => ⟨by simp, by simp⟩⟩

/-- `SlotWf` holds after the row's clock moves forward (`row.now := n'`), as
`TcpLayerTopTimersTickNow.slotInv_now_bump` reads it. -/
theorem slotWf_now_bump {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {n' : U64}
    (hwf : SlotWf laws config last l nm row) (hle : row.now.val ≤ n'.val) :
    SlotWf laws config last l nm { row with now := n' } := by
  have h1 := hwf.recv_ring
  have hli := hwf.listener
  have hft := hwf.connected
  refine { hwf with
      listener := fun hl => ?_
      connected := fun hf => ?_ }
  · obtain ⟨a, inc, b, hm, c⟩ := hli hl
    exact ⟨a, inc, b, TcpLayerTopTimersTickRfc.rmi_now_bump hm hle, c⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, le_trans a21 hle, le_trans a22 hle, le_trans a23 hle, le_trans a24 hle, a25,
      a26, a27, a28, a29.imp_right (fun hp => le_trans hp hle), inc, b,
      TcpLayerTopTimersTickRfc.rmi_now_bump hm hle, c⟩

/-- `SlotWf` of the LISTEN row against the next log. -/
theorem listenRow_slotWf {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {d : Inc Msg}
    (rs : conn.ReopenState) (hst : row.state = .SynReceived)
    (hwf : SlotWf laws config last l nm row)
    (hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (listenRow row rs) d) :
    SlotWf laws config (some d) l' nm (listenRow row rs) := by
  unfold SlotWf at hwf ⊢
  have a1 := hwf.recv_ring
  have a2 := hwf.send_ring
  have hF := hwf.connected
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hgen⟩ := hF hft
  refine { hwf with
      recv_ring := ringWf_clear _ _ a1
      send_ring := ringWf_clear _ _ a2
      early_runs := TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.early _ _ _ rfl
      challenge_le := Nat.zero_le _
      closed := (fun h => by cases h)
      listener := fun _ => ⟨by simp only [listenRow]; unfold conn.Timers.NONE; rfl, d, rfl, hm', hgen⟩
      connected := fun h => h.elim }

/-- `RowMatchesInc` reads neither `cold_mask` nor `changed`. -/
theorem rmi_cold_changed {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} (cm : U8) (ch : Bool)
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with incarnation.cold_mask := cm, changed := ch } inc := by
  cases h
  constructor <;> assumption

/-- `SlotWf` of a LISTEN row holds with any `cold_mask` and `changed`: a LISTEN
row's facts read neither. -/
theorem slotWf_listen_cold {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} (cm : U8) (ch : Bool)
    (hst : r.state = .Listen) (hwf : SlotWf laws config last l nm r) :
    SlotWf laws config last l nm { r with incarnation.cold_mask := cm, changed := ch } := by
  have h1 := hwf.recv_ring
  have hli := hwf.listener
  refine { hwf with
      closed := fun hc => ?_
      listener := fun hl => ?_
      connected := fun hf => ?_ }
  · have hc' : r.state = .Closed := hc
    rw [hst] at hc'; cases hc'
  · obtain ⟨a, inc, b, hm, c⟩ := hli hl
    exact ⟨a, inc, b, rmi_cold_changed cm ch hm, c⟩
  · have hf' : HasFourTuple r.state := hf
    rw [hst] at hf'; exact hf'.elim

/-! ## `EndNextStep` for the return to LISTEN -/

/-- The return to LISTEN with the LISTEN row's cold mask `cm` and `changed`
flag as the row's step left them (`reset` refreshes the mask for an <RST>). -/
theorem endNextStep_listen_cm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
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
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    EndNextStep mem laws config key s s' cs l now at_ row ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }) init inc x m
      (listenNext inc x m) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnft : ¬ HasFourTuple ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }).state := id
  have hproto := listenNext_proto hm hst hop htw x m
  have hnres : inc.start.isResumed = false := hm.syn_recv_not_resumed hst
  have hf := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hf
  obtain ⟨hnreop, _, _, hprojlc, haw_l, hall, _⟩ := hf
  have hawait : awaitsAt nm (toHostLog (l ++ [endEv nm inc.pair x m])) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append]
    exact (TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨some inc.pair, none, .entry (.received x m)⟩ rfl).trans haw_l
  obtain ⟨net, hnet, hetu1, _⟩ := id hinc1_closed
  have hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a := by
    refine TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop htw net
      (entries (endInc inc x m).log) ?_ (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace hetu1)
    show (entries inc.log).Sublist (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])))
    rw [← List.append_assoc, TcpLayerTopHandshakeSynRecvBoundLocal.entries_append]
    exact List.sublist_append_left _ _
  have hv0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed [] :=
    validTraceUntimed_nil _ _ _ _ _ hetu1.2.2.2.2.1
  have hrec := hR.1 nm hm.in_names
  rw [hcs_nm] at hrec
  have hnames : nm ∈ names (toHostLog (l ++ [endEv nm inc.pair x m])) := by
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ hm.in_names
  have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      (listenRow { row with now := n' } rs) (listenNext inc x m) :=
    listenRow_match (TcpLayerTopTimersTickRfc.rmi_now_bump hm hn) hst hop htw x m rs hnames hawait
      (tcpLocalConfigOf config.receive_bytes) key net rfl hv0 hloc
  have hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }) (listenNext inc x m) :=
    rmi_cold_changed cm ch hm0
  have htn : (listenRow { row with now := n' } rs).timers.retransmit = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.persist = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.time_wait = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.ack = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.idle = seq.FAR := by
    simp only [listenRow]; unfold conn.Timers.NONE; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hwf := hRows.slot_wf at_ row hslot
  have hwfF := hwf.connected hft
  refine
    { slot := hslot, syn_recv := hst, cs_nm := hcs_nm, match0 := hm, act := hact, xt := hxt,
      fits := hfits, dispatch := hdispatch, inc1_ok := hinc1_ok,
      inc1_closed := hinc1_closed, inc1_syns_ws := hinc1_syns,
      d_own := rfl, d_pair := rfl, d_not_ended := listenNext_not_ended hm hst hop htw x m,
      follows := follows_listenNext _ hm hst hop htw x m hact,
      d_ok := incOk_listenNext (tcpLocalConfigOf config.receive_bytes) key net hm hst hop htw hnet x m rfl hv0
        hloc,
      reopens := ?_, d_clean := ?_, d_syns_ws := ?_, list_end := ?_, to_end := ?_,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
      next_state := .inl rfl,
      not_closed := (fun h => by cases h), not_syn_sent := (fun h => by cases h),
      not_established := (fun h => by cases h),
      generation := rfl, reset := rfl, reports_kept := ⟨rfl, rfl, rfl⟩, negative_advice := rfl,
      cold := hcold,
      now_le := hn',
      deferred_bit := fun h => absurd hcm h,
      tw_live := fun h => absurd hcm h,
      rx_storage := rfl, rtt_config := rfl, from_tw := hrs.1,
      ends_eq := fun h => absurd h hnft,
      retrans_wf := hRows.retrans_limits_wf at_ row hslot,
      syn_una_iss := fun h => absurd h hnft, ts_offset := fun h => absurd h hnft,
      receive_shift := fun h => absurd h hnft,
      pre_sync := ⟨(fun h => by cases h),
        fun _ => ⟨rfl, rfl, rfl, hwfF.window_limit⟩, fun h => by cases h⟩,
      send_max_le_buf := fun h => absurd h hnft,
      slot_wf := slotWf_listen_cold cm ch rfl (listenRow_slotWf rs hst (slotWf_now_bump (slotWf_of_rowsInv hRows hslot) hn) hm0),
      unique_listen := fun _ j r2 hj hs2 hl2 hport => hlisten j r2 hj hs2 hl2 hport,
      rto_floor := fun h => absurd htn.1 h, persist_floor := fun h => absurd htn.2.1 h,
      persist_at_una := fun h => absurd htn.2.1 h,
      fin_ready := fun h => by simp [listenRow] at h,
      start_clean := fun _ => by
        have hph : phase inc.agreed inc.proto = .synReceived := by
          rw [hm.phase_eq]; simp [rowPhase, hst]
        have hlog : (endInc inc x m).log = inc.log ++ [.entry (.received x m)] := by
          show inc.carried ++ (inc.own ++ [.entry (.received x m)]) =
            (inc.carried ++ inc.own) ++ [.entry (.received x m)]
          rw [List.append_assoc]
        have hne : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
          rw [Uniq.entries_append, Uniq.proj_append]
          exact phase_ne_start_of_synReceived _ _ _ hph
        show proj (entries (startPrefix inc.agreed (endInc inc x m).log)) = []
        rw [hlog, startPrefix_snoc _ _ _ hne]
        have hlc := hprojlc
        unfold listenCarried at hlc
        dsimp only at hlc
        rw [Uniq.entries_append, Uniq.proj_append] at hlc
        exact (List.append_eq_nil_iff.mp hlc).1,
      time_wait_exact := (fun h => by cases h), time_wait_only := fun _ => ⟨htn.2.2.1, rfl⟩,
      user_timeout_valid := fun h => absurd rfl h, idle_positive := fun h => absurd htn.2.2.2.2 h,
      idle_exact := ⟨by simp [listenRow, conn.Timers.NONE], fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => ⟨by simp [keepAliveDeadline, listenRow], by simp [userTimeoutDeadline, listenRow]⟩,
        KaOwedDue.of_no rfl⟩,
      wake_eq := by simp [listenRow, conn.Timers.NONE],
      owed_ready := fun h => absurd (by rw [hproto]; rfl : owedReplies (listenNext inc x m).agreed
        (listenNext inc x m).proto = []) h,
      ack_armed := fun idx rx hidx => by rw [hproto] at hidx; simp at hidx,
      rto_armed := fun t0 h => by
        rw [hproto] at h
        simp [earliestOutstanding, sndState, withPrefix, withPrefixAux, SndState.init] at h,
      zwp_armed := fun b h => by
        rw [hproto] at h
        simp [peerAckWindow, sndState, withPrefix, withPrefixAux, SndState.init] at h,
      fin_progress := (fun h => by cases h),
      unsent_progress := fun h => absurd h hnft }
  · exact incReopens_end_next inc (endInc inc x m) (listenNext inc x m) init hrec.2.2.2.1 hnres rfl
      (fun h => by cases h) (fun _ _ h => absurd h hnreop)
  · intro y m0 hcar
    cases hcar.1
  · rw [hproto]; intro _; exact ⟨fun s1 hs1 => by simp [ourSyns, txs] at hs1,
      fun s1 hs1 => by simp [peerSyns, rxs, withPrefix, withPrefixAux] at hs1⟩
  · -- The next log listens on the row's binding, which no other record's overlaps.
    intro aw haw nm' _ aw' haw'
    have h1 := TcpLayerTopHandshakeSynRecvListenRules.stateOf_listening_some _ _ _ _ haw
    rw [TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨some inc.pair, none, .entry (.received x m)⟩ rfl, haw_l] at h1
    cases h1
    exact TcpLayerTopHandshakeSynRecvListenRules.no_overlap_of_rows hR hRows hslot hst hlisten haw'
  · -- No other record listens on an overlapping bound, so the log returns to LISTEN.
    intro _
    have hnb := TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows hR hRows hslot hst
      hlisten haw_l
    constructor
    · constructor
      · intro h
        cases h
      · exact fun h => (hnb h).elim
    · exact ⟨fun _ => hnb, fun _ => rfl⟩

/-- `endNextStep_listen_cm` with the cold mask `listen_again` leaves. -/
theorem endNextStep_listen {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some (listenRow { row with now := n' } rs)))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false) :
    EndNextStep mem laws config key s s' cs l now at_ row (listenRow { row with now := n' } rs) init inc x m
      (listenNext inc x m) :=
  endNextStep_listen_cm rs hR hRows hslot hst hop htw hcs_nm hm hact hxt hfits hdispatch
    hinc1_ok hinc1_closed hinc1_syns hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother
    n' hn hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (listenRow_deferred _ rs)
    (listenRow_cold { row with now := n' } rs hrs.1 (hRows.cold_mask_sound at_ row hslot)) hat hrs hlisten

end TcpLayerTopHandshakeSynRecvEndNextListenSlot
