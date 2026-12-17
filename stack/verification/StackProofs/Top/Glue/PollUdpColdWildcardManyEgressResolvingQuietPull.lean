import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPullNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPullTrace

/-! # `Udp.pull` with no SEND error owed while cold wildcards wait

After a step that answered `.Retry` the scheduler may pull UDP: at once, when a
lower frame went out (`egressRound`), or before it resumes (`pullAfterRetry`).
With no SEND error owed a native pull has no error to hand up. It looks at one
queued head, and either leaves every queue as it was and answers `Nothing`, or
drops that head and reports it, because it does not fit or its source is gone.

A wildcard that waits for an IPv6 lookup keeps its lookup, its index and its
occurrence through every such pull, unless it is itself the head that does not
fit. When every queued head may stay (`UdpHeadsStay`), every answer is `Nothing`
and the history is the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section QuietPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "ManyAt" => ColdWildcardManyAt UM U P Rows Addr

/-- One native pull with no SEND error owed. -/
theorem ColdWildcardManyResolvingState.pull_no_send_error {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {tick : U64} {p : layer.Pulled Ab} (wcLog : List ColdWildcardEvent)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (free : u.send_error = none) (run : (udpLayerTakes mem).pull u tick = ok (p, u')) :
    refusal = none ∧ u'.send_error = none ∧ ∃ b lookups' source, b.u = u' ∧ b.refusal = none ∧
      b.Resolving mem c₀ facts₀ n lookups' ∧
      ColdWildcardResolvingPullMove mem c₀ n ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ lookups p
        b lookups' source := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨ready, cleared, stP⟩ := st.ready laws
  have freeP : ready.send_error = none := by rw [cleared.frame]; exact free
  obtain ⟨p', runP, after⟩ := udp_pull_cleared laws st.body.count free cleared run
  obtain ⟨rfl, outcome⟩ := coldWildcardManyTable_pull_no_send_error_of_run storage sendFacts
    (stP.toTableState freeP wcLog) freeP runP
  have sound := st.lookupSound free
  -- The lookups are put back on the table the pull left, as `move` says.
  have finish : ∀ {b : ManyAt} {lookups' : ColdWildcardLookups} {source : ColdWildcardPullSource},
      b.u = u' → b.refusal = none → UdpPullFrame u u' → UdpLookupsCleared mem lookups' u' p' →
      ColdWildcardManyTableState mem c₀ facts₀ n p' b.l b.h b.q b.tagged b.tracked none b.wcLog →
      ColdWildcardResolvingPullMove mem c₀ n ⟨u, l, h, q, tagged, tracked, none, wcLog⟩ lookups p
        b lookups' source →
      u'.send_error = none ∧ ∃ b lookups' source, b.u = u' ∧ b.refusal = none ∧
        b.Resolving mem c₀ facts₀ n lookups' ∧
        ColdWildcardResolvingPullMove mem c₀ n ⟨u, l, h, q, tagged, tracked, none, wcLog⟩ lookups p
          b lookups' source := by
    intro b lookups' source native noRefusal frame cleared' state move
    have keeps := move.keeps
    refine ⟨by rw [frame]; exact free, b, lookups', source, native, noRefusal, ?_, move⟩
    unfold ColdWildcardManyAt.Resolving
    rw [native, noRefusal]
    refine state.toOwing.of_ready laws cleared' (keeps.heads.lookupHead fun i some_ => ?_) fun _ i hop failed => ?_
    · exact st.body.lookupHead i (by rw [← keeps.lookup some_]; exact some_)
    · exact sound i hop ((keeps.lookup (by rw [failed]; intro h; cases h)).symm.trans failed)
  have silent : p = .Nothing → UdpLookupsCleared mem lookups u' p' := fun none_ =>
    after.elim (·.2) fun h => (h.1 none_).elim
  have quiet : p = .Nothing → UdpPullFrame ready p' → (∀ i, i.val < n.val → UdpRowKept mem ready.rows p'.rows i) →
      ColdWildcardManyTableState mem c₀ facts₀ n p' l h q tagged (tracked.map (·.settled)) none wcLog → _ :=
    fun none_ frame rows state =>
      have frame' := udp_frame_of_cleared cleared (silent none_) frame
      finish (b := ⟨u', l, h, q, tagged, tracked.map (·.settled), none, wcLog⟩) rfl rfl frame' (silent none_) state
        (.quiet u' none_ frame' fun i inside => udp_row_of_cleared cleared (silent none_) rfl (rows i inside))
  have refused : ∀ {i s1}, p ≠ .Nothing → UdpSelectRun mem n ready tick s1 (some i) →
      UdpLookupsCleared mem (lookups.set i .none) u' p' := by
    intro i s1 report select
    obtain ⟨none_, _⟩ | ⟨_, j, _, select', last⟩ := after
    · exact (report none_).elim
    · obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj (select.run.symm.trans select'.run))).2
      exact last
  refine ⟨rfl, ?_⟩
  cases outcome with
  | noSender answer select state => exact quiet answer select.frame select.rows state
  | readyHead _ _ answer select _ _ state => exact quiet answer select.frame select.rows state
  | waiting _ _ answer _ _ _ _ _ frame _ _ rows state => exact quiet answer frame rows state
  | ordinaryRefused i s1 earlier later packet why q' answer select split first behind dropped live host state =>
    have behind' : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos := fun t ht =>
      behind t.settled (List.mem_map_of_mem ht)
    have idle : lookups i = .none := by
      by_contra some_
      obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead i some_
      have := behind' t ht slot; omega
    have last := refused (by rcases answer with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> intro h <;> cases h) select
    have droppedU := udp_dropped_of_cleared laws cleared last dropped
    have same_ : lookups.set i .none = lookups := by rw [← idle]; exact Function.update_eq_self ..
    rw [same_] at last
    rw [List.map_map] at state
    exact finish (b := ⟨u', _, _, q', earlier ++ later, _, none, wcLog⟩) rfl rfl droppedU.frame last state
      (.ordinaryRefused u' i earlier later packet why q' answer split first behind' droppedU live host)
  | wildcardRefused _ s1 _ _ answer select split head others behind unfit dropped state =>
    obtain ⟨before, tail, rfl, rfl, tail'⟩ := List.map_eq_append_iff.mp split
    obtain ⟨t, after', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp tail'
    have last := refused (by rw [answer]; intro h; cases h) select
    have droppedU := udp_dropped_of_cleared laws cleared last dropped
    rw [← List.map_append, List.map_map] at state
    exact finish (b := ⟨u', l, h, q, tagged, _, none, wcLog⟩) rfl rfl droppedU.frame last state
      (.wildcardRefused u' t before after' answer rfl head
        (fun w hw => others w.settled (List.mem_map_of_mem hw))
        (fun w hw => behind w.settled (List.mem_map_of_mem hw))
        (fun len lenEq => by have := unfit len lenEq; rw [cleared.frame] at this; exact this) droppedU)

/-- The same pull when every queued head may stay: the answer is `Nothing`, and
the table, its lookups and its history are the same. -/
theorem ColdWildcardManyResolvingState.pull_quiet {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {tick : U64} {p : layer.Pulled Ab}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (free : u.send_error = none) (heads : UdpHeadsStay mem n u)
    (run : (udpLayerTakes mem).pull u tick = ok (p, u')) :
    p = .Nothing ∧ refusal = none ∧ UdpPullFrame u u' ∧ UdpHeadsStay mem n u' ∧
      (∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) ∧
      ColdWildcardManyResolvingState mem c₀ facts₀ n u' l h q tagged (tracked.map (·.settled)) lookups none := by
  have laws := udpRowsOkOfLawful storage.rows
  have none_ := udp_pull_of_heads laws st.body.count free heads run
  obtain ⟨noRefusal, _, b, lookups', source, native, _, state, move⟩ :=
    st.pull_no_send_error storage sendFacts [] free run
  cases move with
  | quiet _ _ frame rows =>
    subst native noRefusal
    exact ⟨none_, rfl, frame, udp_headsStay_kept laws st.body.count state.body.count frame rows heads, rows, state⟩
  | ordinaryRefused _ _ _ _ _ _ _ answer =>
    rcases answer with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [none_] at h <;> cases h
  | wildcardRefused _ _ _ _ answer => rw [none_] at answer; cases answer

/-- Every native pull of a run that starts with no SEND error owed. -/
private theorem pull_run_trace {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {u u' : UdpState} {tick : U64} (run : UdpPullRun mem tick u u')
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (wcLog : List ColdWildcardEvent)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (free : u.send_error = none) :
    ∃ b lookups' obs, b.u = u' ∧ b.refusal = none ∧ b.wcLog = wcLog ∧ b.Resolving mem c₀ facts₀ n lookups' ∧
      ColdWildcardResolvingPullTrace mem c₀ facts₀ n tick ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ lookups
        b lookups' obs ∧
      ColdWildcardManyPullTotals ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      ColdWildcardResolvingPullKeeps ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ lookups b lookups' obs := by
  have one : ∀ {u u' : UdpState} {p : layer.Pulled Ab} {l h q tagged tracked lookups refusal},
      ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal →
      u.send_error = none → (udpLayerTakes mem).pull u tick = ok (p, u') →
      ∃ b lookups' source, b.u = u' ∧ b.refusal = none ∧ b.wcLog = wcLog ∧ b.u.send_error = none ∧
        b.Resolving mem c₀ facts₀ n lookups' ∧
        ColdWildcardResolvingPullMove mem c₀ n ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ lookups p
          b lookups' source ∧
        ColdWildcardManyPullTotals ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b [(p, source)] := by
    intro u u' p l h q tagged tracked lookups refusal st free native
    obtain ⟨noRefusal, free', b, lookups', source, rfl, none_, state, move⟩ :=
      st.pull_no_send_error storage sendFacts wcLog free native
    exact ⟨b, lookups', source, rfl, none_, by cases move <;> rfl, free', state, move, move.totals noRefusal⟩
  induction run generalizing l h q tagged tracked lookups refusal with
  | nil idle =>
    obtain ⟨b, lookups', source, native, none_, log, free', state, move, totals⟩ := one st free idle
    exact ⟨b, lookups', _, native, none_, log, state, .last (native ▸ idle) move state free', totals, move.keeps⟩
  | single pull =>
    obtain ⟨b, lookups', source, native, none_, log, free', state, move, totals⟩ := one st free pull
    exact ⟨b, lookups', _, native, none_, log, state, .last (native ▸ pull) move state free', totals, move.keeps⟩
  | cons pull _ ih =>
    obtain ⟨mid, lookups', source, rfl, none_, log, free', state, move, totals⟩ := one st free pull
    obtain ⟨b, lookups'', obs, native, noneB, logB, stateB, trace, totalsB, keeps⟩ := ih state free'
    have eta : (⟨mid.u, mid.l, mid.h, mid.q, mid.tagged, mid.tracked, mid.refusal, wcLog⟩ : ManyAt) = mid := by
      rw [← log]
    rw [eta] at trace totalsB keeps
    refine ⟨b, lookups'', _, native, noneB, logB, stateB, .step pull move state free' trace,
      totals.trans none_ (by simp) totalsB, move.keeps.trans (fun t ht => ?_) keeps⟩
    have member : t.occ ∈ mid.tracked.map (·.occ) := List.mem_map_of_mem ht
    obtain ⟨t', ht', occ⟩ := List.mem_map.mp (totals.order.subset member)
    exact ⟨t', ht', occ⟩

/-- The same run when every queued head may stay. -/
private theorem pull_run_quiet {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {u u' : UdpState} {tick : U64} (run : UdpPullRun mem tick u u')
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (free : u.send_error = none) (heads : UdpHeadsStay mem n u) :
    UdpPullFrame u u' ∧ UdpHeadsStay mem n u' ∧ (∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) ∧
      ColdWildcardManyResolvingState mem c₀ facts₀ n u' l h q tagged (tracked.map (·.settled)) lookups none := by
  induction run generalizing tracked refusal with
  | nil idle => exact (st.pull_quiet storage sendFacts free heads idle).2.2
  | single pull => exact (st.pull_quiet storage sendFacts free heads pull).2.2
  | cons pull _ ih =>
    obtain ⟨_, _, frame, stay, rows, state⟩ := st.pull_quiet storage sendFacts free heads pull
    obtain ⟨frame', stay', rows', state'⟩ := ih state (by rw [frame]; exact free) stay
    rw [ColdWildcardTracked.settled_twice] at state'
    exact ⟨frame.trans frame', stay', fun i inside => (rows i inside).trans (rows' i inside), state'⟩

end QuietPull

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What the native `pull_all` at `tick` did to `before`, from `history` with no
SEND error owed, to leave `after`. -/
structure ColdWildcardResolvingPulled (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (tick : U64)
    (history : ColdWildcardResolvingHistory) (before : Sockets) (after : UdpSockets) : Prop where
  run : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok after
  free : after.udp.send_error = none
  trace : ∃ q tagged b lookups obs,
    b.u = after.udp ∧ b.refusal = none ∧ b.wcLog = history.base.events.wildcards ∧
    ColdWildcardResolvingPullTrace udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick
      ⟨before.udp.udp, history.base.events.ordinary, history.base.events.pulls, q, tagged,
        history.base.tracked, history.base.refusal, history.base.events.wildcards⟩ history.lookups b lookups obs ∧
    ColdWildcardManyPullTotals
      ⟨before.udp.udp, history.base.events.ordinary, history.base.events.pulls, q, tagged,
        history.base.tracked, history.base.refusal, history.base.events.wildcards⟩ b obs ∧
    ColdWildcardResolvingPullKeeps
      ⟨before.udp.udp, history.base.events.ordinary, history.base.events.pulls, q, tagged,
        history.base.tracked, history.base.refusal, history.base.events.wildcards⟩ history.lookups b lookups obs ∧
    ColdWildcardResolvingHistory.At ⟨⟨⟨b.l, b.h, b.wcLog⟩, b.tracked, none⟩, lookups, history.log⟩
      udp c₀ facts₀ n { before with udp := after }
  /-- When every queued head may stay, each answer is `Nothing` and the history is the same. -/
  quiet : UdpHeadsStay udp.fictionet_layer_udpmemoryMemoryInst n before.udp.udp →
    (history.next .empty (history.base.tracked.map (·.settled)) none history.lookups []).At udp c₀ facts₀ n
      { before with udp := after } ∧
    UdpHeadsStay udp.fictionet_layer_udpmemoryMemoryInst n after.udp ∧
    UdpPullFrame before.udp.udp after.udp ∧
    ∀ i, i.val < n.val → UdpRowKept udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows after.udp.rows i

/-- The history after `pull_all` extends the one before it. -/
theorem ColdWildcardResolvingPulled.reaches {tick : U64} {history : ColdWildcardResolvingHistory}
    {before : Sockets} {after : UdpSockets}
    (pulled : ColdWildcardResolvingPulled udp c₀ facts₀ n tick history before after) :
    history.Reaches udp c₀ facts₀ n { before with udp := after } := by
  obtain ⟨_, _, b, lookups, obs, _, _, _, _, totals, _, at_⟩ := pulled.trace
  obtain ⟨ordinary, events⟩ := totals.events
  refine ⟨_, ⟨ordinary, obs.flatMap (fun o => o.2.ordinaryItems o.1), obs.flatMap (fun o => o.2.logItems)⟩, [],
    at_, ?_, by simp⟩
  change (⟨b.l, b.h, b.wcLog⟩ : ColdWildcardEgressEvents) = _
  rw [events, totals.history, totals.log]
  rfl

/-- A history whose wildcards are settled, as after a step that answered
`.Retry`, is literally the same after a pull with no report. -/
theorem ColdWildcardResolvingHistory.next_settled {history : ColdWildcardResolvingHistory}
    (settled : history.base.tracked.map (·.settled) = history.base.tracked)
    (noRefusal : history.base.refusal = none) :
    history.next .empty (history.base.tracked.map (·.settled)) none history.lookups [] = history := by
  obtain ⟨⟨events, tracked, refusal⟩, lookups, log⟩ := history
  dsimp only at settled noRefusal
  subst noRefusal
  simp [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, settled]

/-- The actual `UdpSockets.pull_all` with no SEND error owed. -/
theorem coldWildcardResolving_pull_all_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before : Sockets} {after : UdpSockets} {tick : U64} {history : ColdWildcardResolvingHistory}
    (run : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok after)
    (initial : history.At udp c₀ facts₀ n before) (free : before.udp.udp.send_error = none) :
    ColdWildcardResolvingPulled udp c₀ facts₀ n tick history before after := by
  obtain ⟨count, logged, q, tagged, st⟩ := initial
  have countAfter := (udp_pull_all_preserves_count run).trans count
  have pulls := (udp_pull_all_to_run udp run).1
  obtain ⟨_, last⟩ := udp_pull_all_last udp run
  refine ⟨run, (udp_pull_nothing_no_error _ last).2, ?_, fun heads => ?_⟩
  · obtain ⟨b, lookups, obs, native, none_, log, state, trace, totals, keeps⟩ :=
      pull_run_trace storage sendFacts pulls history.base.events.wildcards st free
    refine ⟨q, tagged, b, lookups, obs, native, none_, log, trace, totals, keeps, countAfter, ?_, b.q, b.tagged, ?_⟩
    · have old : ColdWildcardLookupsLogged history.base.tracked lookups history.log := fun i hop some_ =>
        logged i hop (by rw [← keeps.lookup fun h => by rw [h] at some_; cases some_]; exact some_)
      have := keeps.heads.logged old []
      rwa [List.append_nil] at this
    · unfold ColdWildcardManyAt.Resolving at state
      rw [native, none_] at state
      exact state
  · obtain ⟨frame, stay, rows, state⟩ := pull_run_quiet storage sendFacts pulls st free heads
    refine ⟨⟨countAfter, (ColdWildcardHeadsKept.settled _ _).logged logged _, q, tagged, ?_⟩, stay, frame, rows⟩
    simpa [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next] using state

/-- The pull before the scheduler resumes. When UDP goes next there is no pull,
and the sockets are the same. -/
theorem coldWildcardResolving_pull_after_retry_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {ready : Sockets} {history : ColdWildcardResolvingHistory}
    (run : pullAfterRetry udp start = ok ready)
    (initial : history.At udp c₀ facts₀ n start.sockets) (free : start.sockets.udp.udp.send_error = none) :
    (tx.Stack.tcp_first start.ifaceState.stack = ok false ∧ ready = start.sockets) ∨
    ∃ tick after, tx.Stack.tcp_first start.ifaceState.stack = ok true ∧
      Stack.impl.last_now start.ifaceState.stack = ok tick ∧ ready = { start.sockets with udp := after } ∧
      ColdWildcardResolvingPulled udp c₀ facts₀ n tick history start.sockets after := by
  unfold pullAfterRetry at run
  obtain ⟨tcpFirst, turn, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    exact .inl ⟨turn, (Library.ok_inj run).symm⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨tick, clock, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, pulled, run⟩ := Library.bind_ok_inv run
    exact .inr ⟨tick, after, turn, clock, (Library.ok_inj run).symm,
      coldWildcardResolving_pull_all_of_run storage sendFacts pulled initial free⟩

/-- The state a scheduler round leaves. -/
def EgressAdvance.state {S : Type} : EgressAdvance S → S
  | .next state _ => state
  | .stop state _ _ => state

/-- The pull inside a scheduler round whose transport turn answered `.Retry`,
from the sockets that turn returned. The native round pulls only after a lower
frame went out, the lower layers are drained, and TCP goes next. -/
theorem coldWildcardResolving_round_retry_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {marked : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start marked = ok result) :
    ∃ clock, Stack.impl.last_now start.ifaceState.stack = ok clock ∧
      let ready : Sockets := { start.sockets with tcp := { start.sockets.tcp with now := clock } }
      result.state = { start with sockets := ready } ∨
      ∃ due waits went returned dev set marked',
        iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev ready (due, waits) marked =
          ok (went, returned, dev, set, marked') ∧
        (went ≠ .Retry → result.state.sockets = set) ∧
        (went = .Retry → ∀ history : ColdWildcardResolvingHistory, history.At udp c₀ facts₀ n set →
          set.udp.udp.send_error = none → result.state.sockets = set ∨
          ∃ tick after, tx.Stack.tcp_first result.state.ifaceState.stack = ok true ∧
            Stack.impl.last_now result.state.ifaceState.stack = ok tick ∧
            result.state.sockets = { set with udp := after } ∧
            ColdWildcardResolvingPulled udp c₀ facts₀ n tick history set after) := by
  unfold egressRound egressRoundBody at run
  obtain ⟨clock, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have udpEq : udpState = start.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting
      obtain ⟨_, _, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
  subst udpState
  refine ⟨clock, readClock, ?_⟩
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, returned, dev, set, marked'⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    refine .inr ⟨due, waits, went, returned, dev, set, marked', turned, ?_⟩
    cases went with
    | Sent | Nothing | Full =>
      cases Library.ok_inj run
      exact ⟨fun _ => rfl, fun h => by cases h⟩
    | Retry =>
      refine ⟨fun h => (h rfl).elim, fun _ history initial free => ?_⟩
      obtain ⟨⟨lower, stack2, dev2⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases lower with
      | Retry | Nothing | Full =>
        cases Library.ok_inj run
        exact .inl rfl
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          cases Library.ok_inj run
          exact .inl rfl
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨tcpFirst, goes, run⟩ := Library.bind_ok_inv run
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            cases Library.ok_inj run
            exact .inl rfl
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨tick, read, run⟩ := Library.bind_ok_inv run
            obtain ⟨after, pulled, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            exact .inr ⟨tick, after, goes, read, rfl,
              coldWildcardResolving_pull_all_of_run storage sendFacts pulled initial free⟩
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    exact .inl rfl

#print axioms ColdWildcardManyResolvingState.pull_no_send_error
#print axioms ColdWildcardManyResolvingState.pull_quiet
#print axioms ColdWildcardResolvingPulled.reaches
#print axioms ColdWildcardResolvingHistory.next_settled
#print axioms coldWildcardResolving_pull_all_of_run
#print axioms coldWildcardResolving_pull_after_retry_of_run
#print axioms coldWildcardResolving_round_retry_of_run

end StackGlue.Poll
