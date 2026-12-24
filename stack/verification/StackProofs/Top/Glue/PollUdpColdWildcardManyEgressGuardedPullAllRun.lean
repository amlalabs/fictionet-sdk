import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTotals
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingPull

/-! # `UdpSockets.pull_all` from each reached stage

Each theorem starts from the literal native call and the history at the sockets
it was called on. It returns every native read in order, the last read that
found nothing, the state after each read, and the history at the sockets that
came back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- A native pull from the resolving table. -/
theorem ColdWildcardPullAt.Table.pull_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {a : ColdWildcardPullAt UM U P Rows Addr} {tick : U64} {p : layer.Pulled Ab} {u' : UdpState}
    (table : a.Table mem c₀ facts₀ n) (run : (udpLayerTakes mem).pull a.table.u tick = ok (p, u')) :
    ∃ (read : ColdWildcardPullRead UM U P Rows Addr) (b : ColdWildcardPullAt UM U P Rows Addr),
      read.answer = p ∧ read.after = u' ∧ b.table.u = u' ∧
      ColdWildcardPullReadMove mem c₀ facts₀ n a read b ∧ b.Table mem c₀ facts₀ n := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩, lookups, log⟩ := a
  obtain ⟨logged, state⟩ := table
  dsimp only at logged state run
  cases owed : u.send_error with
  | none =>
    obtain ⟨clear, _, b, lookups', source, rfl, after, reached, move⟩ :=
      state.pull_no_send_error storage sendFacts wcLog owed run
    have old : ColdWildcardLookupsLogged tracked lookups' log := fun i hop some_ =>
      logged i hop (move.keeps.lookup (fun none_ => by rw [none_] at some_; cases some_) ▸ some_)
    exact ⟨_, _, rfl, rfl, rfl, .free owed clear move after, by simpa using move.keeps.heads.logged old [], reached⟩
  | some why =>
    obtain ⟨rfl, l₁, h₁, q₁, wcLog₁, taken, refill⟩ := state.pull_send_error rows wcLog owed run
    cases refill with
    | empty noneFailed frame reached =>
      exact ⟨_, _, rfl, rfl, rfl, .reported u' why l₁ h₁ q₁ wcLog₁ owed taken noneFailed frame, logged, reached⟩
    | wildcard before after occ phase hop split was first left frame reached =>
      refine ⟨_, _, rfl, rfl, rfl,
        .reportedWildcard u' why l₁ h₁ q₁ wcLog₁ before after occ phase hop owed taken split was first left frame,
        ?_, reached⟩
      have kept := ColdWildcardHeadsKept.left (before := before) (after := after) (occ := occ) (phase := phase)
        lookups id fun _ => ⟨rfl, rfl⟩
      rw [← split] at kept
      exact kept.logged (logged.set_none _) _
    | ordinary i packet token earlier later inside first untracked split head failed other frame reached =>
      refine ⟨_, _, rfl, rfl, rfl, .reportedOrdinary u' why l₁ h₁ q₁ wcLog₁ i packet token earlier later owed taken
        inside first untracked split head failed other frame, ?_, reached⟩
      have kept : ColdWildcardHeadsKept tracked (tracked.map (·.behindHead i)) lookups :=
        .behind fun t ht slot => Nat.pos_of_ne_zero fun pos => by
          rw [coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩] at untracked; cases untracked
      simpa using kept.logged logged []

/-- A read that answered `Nothing` reported no send, and none is owed after it. -/
theorem ColdWildcardPullReadMove.of_nothing {mem : memory.Memory UM U P Rows Addr}
    {a b : ColdWildcardPullAt UM U P Rows Addr} {read : ColdWildcardPullRead UM U P Rows Addr}
    (move : ColdWildcardPullReadMove mem c₀ facts₀ n a read b) (answer : read.answer = .Nothing) :
    read = ⟨.Nothing, .silent, none, read.after⟩ ∧ b.table.refusal = none := by
  cases move with
  | free _ _ move after =>
    dsimp only at answer
    subst answer
    refine ⟨?_, after⟩
    cases move with
    | quiet => rfl
    | ordinaryRefused _ _ _ _ _ _ _ answer => obtain ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := answer <;> cases h
    | wildcardRefused _ _ _ _ answer => cases answer
  | reported | reportedWildcard | reportedOrdinary => cases answer

/-- Every native read of a drain, followed from the resolving table. -/
theorem ColdWildcardPullAt.Table.pull_reads {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {tick : U64} {single : Bool}
    {u out : UdpState} {reads : List (layer.Pulled Ab × UdpState)}
    (native : UdpPullAllReads mem tick single u reads out) {a : ColdWildcardPullAt UM U P Rows Addr}
    (named : a.table.u = u) (table : a.Table mem c₀ facts₀ n) :
    ∃ (steps : List (ColdWildcardPullRead UM U P Rows Addr)) (b : ColdWildcardPullAt UM U P Rows Addr),
      steps.map (fun r => (r.answer, r.after)) = reads ∧ b.table.u = out ∧ out.send_error = none ∧
      b.table.refusal = none ∧ b.Table mem c₀ facts₀ n ∧
      ColdWildcardPullAllTrace mem c₀ facts₀ n tick a (steps ++ [⟨.Nothing, .silent, none, out⟩]) b := by
  induction native generalizing a with
  | last read _ =>
    subst named
    obtain ⟨r, b, answer, rfl, reached, move, after⟩ := table.pull_of_run storage sendFacts read
    obtain ⟨shape, clear⟩ := move.of_nothing answer
    refine ⟨[], b, rfl, reached, (udp_pull_nothing_no_error mem read).2, clear, after, ?_⟩
    rw [List.nil_append, ← shape]
    exact .step (by rw [answer]; exact read) reached move after (.done b)
  | step read _ _ ih =>
    subst named
    obtain ⟨r, mid, rfl, rfl, reached, move, after⟩ := table.pull_of_run storage sendFacts read
    obtain ⟨steps, b, same_, last, free, clear, final, trace⟩ := ih reached after
    exact ⟨r :: steps, b, by rw [List.map_cons, same_], last, free, clear, final, .step read reached move after trace⟩

/-- What one `pull_all` did, from the native reads to the history at the state
it returned. `final` describes the native sockets that came back. -/
structure ColdWildcardPullAllDone (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (tick : U64) (history final : ColdWildcardResolvingHistory)
    (u u' : UdpState) (reads : List (ColdWildcardPullRead UM U P Rows Addr))
    (last : ColdWildcardPullRead UM U P Rows Addr) : Prop where
  /-- The native pulls, in order, with the state after each. -/
  native : UdpPullAllReads mem tick (decide (n = 1#usize)) u (reads.map fun r => (r.answer, r.after)) u'
  /-- The read that ended the drain found nothing to report. -/
  ended : last = ⟨.Nothing, .silent, none, u'⟩
  /-- Each read moves the whole history, from the state before the call to the
  state it returned. -/
  trace : ∃ q tagged q' tagged',
    ColdWildcardPullAllTrace mem c₀ facts₀ n tick (history.pullAt u q tagged) (reads ++ [last])
      (final.pullAt u' q' tagged') ∧
    ColdWildcardPullAllTotals (history.pullAt u q tagged) (final.pullAt u' q' tagged') (reads ++ [last])
  /-- Nothing is owed, and no lookup is left that had failed. -/
  settled : u'.send_error = none ∧ final.base.refusal = none ∧ ∀ i hop, final.lookups i ≠ .failed hop
  /-- A row that waited for `hop` still does, with the same wildcard first, unless
  that wildcard was reported as too large. -/
  waits : ∀ i hop, history.lookups i = .resolving hop →
    (∀ r ∈ reads, ∀ occ, occ.slot = i → r.source ≠ .queued occ) →
    final.lookups i = .resolving hop ∧ ∀ t ∈ history.base.tracked, t.occ.slot = i → t.pos = 0 →
      ∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = 0

/-- The history after the call extends the one before it. -/
theorem ColdWildcardPullAllDone.reaches {tick : U64} {history final : ColdWildcardResolvingHistory}
    {u u' : UdpState} {reads : List (ColdWildcardPullRead UM U P Rows Addr)}
    {last : ColdWildcardPullRead UM U P Rows Addr} {set : Sockets}
    (done : ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick history final u u'
      reads last) (at_ : final.At udp c₀ facts₀ n set) : history.Reaches udp c₀ facts₀ n set := by
  obtain ⟨_, _, _, _, _, totals⟩ := done.trace
  obtain ⟨ordinary, ordinaryEq⟩ := totals.ordinary
  refine ⟨final, ⟨ordinary, (reads ++ [last]).flatMap fun r => r.source.ordinaryItems r.answer,
    (reads ++ [last]).flatMap (·.logItems)⟩, _, at_, ?_, totals.log⟩
  have pulls := totals.pulls
  have wildcards := totals.wildcards
  dsimp only [ColdWildcardResolvingHistory.pullAt] at ordinaryEq pulls wildcards
  change (⟨final.base.events.ordinary, final.base.events.pulls, final.base.events.wildcards⟩ :
    ColdWildcardEgressEvents) = _
  rw [ordinaryEq, pulls, wildcards]
  rfl

/-- Where no wildcard waits, none does after a pull, and the lookup log is the
same. -/
private theorem no_lookup_trace {mem : memory.Memory UM U P Rows Addr} {tick : U64}
    {a b : ColdWildcardPullAt UM U P Rows Addr} {reads : List (ColdWildcardPullRead UM U P Rows Addr)}
    (trace : ColdWildcardPullAllTrace mem c₀ facts₀ n tick a reads b) (none_ : a.lookups = fun _ => .none) :
    b.lookups = (fun _ => .none) ∧ b.log = a.log ∧ ∀ r ∈ reads, r.refilled = none := by
  induction trace with
  | done => exact ⟨none_, rfl, fun _ h => by cases h⟩
  | @step a mid b read rest _ _ move _ _ ih =>
    have one : mid.lookups = (fun _ => .none) ∧ mid.log = a.log ∧ read.refilled = none := by
      cases move with
      | free _ _ move =>
        refine ⟨funext fun i => ?_, rfl, rfl⟩
        rcases move.keeps.waits i with stays | ⟨gone, _⟩
        · exact stays.trans (congrFun none_ i)
        · exact gone
      | reported | reportedOrdinary => exact ⟨none_, rfl, rfl⟩
      | reportedWildcard _ _ _ _ _ _ _ _ _ _ _ _ _ _ was => rw [none_] at was; cases was
    obtain ⟨last, log, others⟩ := ih one.1
    exact ⟨last, log.trans one.2.1, fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ one.2.2) (others r)⟩

theorem ColdWildcardPullAllDone.no_lookup {mem : memory.Memory UM U P Rows Addr} {tick : U64}
    {history final : ColdWildcardResolvingHistory} {u u' : UdpState}
    {reads : List (ColdWildcardPullRead UM U P Rows Addr)} {last : ColdWildcardPullRead UM U P Rows Addr}
    (done : ColdWildcardPullAllDone mem c₀ facts₀ n tick history final u u' reads last)
    (none_ : history.lookups = fun _ => .none) :
    final.lookups = (fun _ => .none) ∧ final.log = history.log ∧ ∀ r ∈ reads, r.refilled = none := by
  obtain ⟨_, _, _, _, trace, _⟩ := done.trace
  obtain ⟨lookups, log, refilled⟩ := no_lookup_trace trace none_
  exact ⟨lookups, log, fun r hr => refilled r (List.mem_append_left _ hr)⟩

/-- The scheduler's actual `pull_all` while wildcards wait for lookups. -/
theorem coldWildcardResolving_egress_pull_all
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before : Sockets} {after : UdpSockets} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok (handed, after))
    {history : ColdWildcardResolvingHistory} (initial : history.At udp c₀ facts₀ n before) :
    ∃ final reads last,
      UdpSetAfter udp before.udp after after.udp (udpPullReports (reads.map (·.answer))) ∧
      ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick history final
        before.udp.udp after.udp reads last ∧
      final.At udp c₀ facts₀ n { before with udp := after } := by
  obtain ⟨rows, native, count, reads, frame⟩ := udp_pull_all_reads udp run
  obtain ⟨named, logged, q, tagged, state⟩ := initial
  obtain rfl := Library.ok_inj (count.symm.trans state.body.count)
  have start : (history.pullAt before.udp.udp q tagged).Table udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ rows :=
    ⟨logged, state⟩
  obtain ⟨steps, b, same_, last, free, clear, final, trace⟩ := start.pull_reads storage sendFacts reads rfl
  have totals := trace.totals start
  subst native
  have shape : b = b.history.pullAt after.udp b.table.q b.table.tagged := by rw [← last]; rfl
  have sound := final.state.lookupSound (by rw [last]; exact free)
  refine ⟨b.history, steps, _, by rw [List.map_map] at frame; exact frame, ⟨reads, rfl, ⟨q, tagged, b.table.q, b.table.tagged, shape ▸ trace, shape ▸ totals⟩,
    ⟨free, clear, sound⟩, fun i hop waits fits => ?_⟩,
    (udp_pull_all_preserves_count run).trans named, final.logged, b.table.q, b.table.tagged, last ▸ final.state⟩
  have stays : b.lookups i = .resolving hop := by
    rcases totals.lookups i with stays | ⟨_, t, _, slot, _, r, hr, why⟩
    · exact stays.trans waits
    · rcases why with queued | ⟨_, failed, _⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact (fits r hr t.occ slot queued).elim
        · rw [List.mem_singleton.mp hr] at queued; cases queued
      · cases failed.symm.trans waits
  exact ⟨stays, totals.heads i (by rw [stays]; intro h; cases h)⟩

/-- The same at the scheduler's whole state, at the clock it read. The
interface, its Link and IP, the device and the TCP sockets are the ones before
the call. -/
theorem coldWildcardResolving_guarded_egress_pull_all
    {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (frame : ∀ {state : State} {after : UdpSockets} {tick : U64} {handed : Bool},
      Stack.impl.last_now state.ifaceState.stack = ok tick →
      sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after) →
      ready state → ready { state with sockets := { state.sockets with udp := after } })
    {state : State} {after : UdpSockets} {tick : U64}
    (clock : Stack.impl.last_now state.ifaceState.stack = ok tick)
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after))
    {history : ColdWildcardResolvingHistory}
    (startReady : ready state) (initial : history.At udp c₀ facts₀ n state.sockets) :
    tick = state.ifaceState.stack.last_now ∧
    ready { state with sockets := { state.sockets with udp := after } } ∧
    history.Reaches udp c₀ facts₀ n { state.sockets with udp := after } ∧
    ∃ final reads last,
      ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick history final
        state.sockets.udp.udp after.udp reads last ∧
      final.At udp c₀ facts₀ n { state.sockets with udp := after } := by
  obtain ⟨final, reads, last, _, done, at_⟩ := coldWildcardResolving_egress_pull_all storage sendFacts run initial
  refine ⟨(Library.ok_inj clock).symm, frame clock run startReady, ?_, final, reads, last, done, at_⟩
  exact done.reaches at_

/-- The ordinary or owing stage, where no wildcard waits. The same call ends in
the ordinary stage with nothing owed, and no lookup event is added. -/
theorem coldWildcardMany_egress_pull_all_reads
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before : Sockets} {after : UdpSockets} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok (handed, after))
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n before) :
    ∃ (final : ColdWildcardEgressHistory) (reads : List (ColdWildcardPullRead UM U P Rows Addr))
      (last : ColdWildcardPullRead UM U P Rows Addr),
      UdpSetAfter udp before.udp after after.udp (udpPullReports (reads.map (·.answer))) ∧
      ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick
        ⟨history, fun _ => .none, []⟩ ⟨final, fun _ => .none, []⟩ before.udp.udp after.udp reads last ∧
      (∀ r ∈ reads, r.refilled = none) ∧
      (∃ q tagged, ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n after.udp
        final.events.ordinary final.events.pulls q tagged final.tracked none final.events.wildcards) ∧
      final.At udp c₀ facts₀ n { before with udp := after } := by
  obtain ⟨final, reads, last, frame, done, at_⟩ := coldWildcardResolving_egress_pull_all storage sendFacts run
    (coldWildcardResolving_at_none_iff (log := []).mpr initial)
  obtain ⟨noneWaits, noneLogged, noneRefilled⟩ := done.no_lookup rfl
  obtain ⟨base, lookups, log⟩ := final
  dsimp only at noneWaits noneLogged
  subst noneWaits noneLogged
  have reached := coldWildcardResolving_at_none_iff.mp at_
  refine ⟨base, reads, last, frame, done, noneRefilled, ?_, reached⟩
  obtain ⟨free, clear, _⟩ := done.settled
  dsimp only at clear
  obtain ⟨_, ⟨q, tagged, st⟩ | ⟨q, tagged, st⟩⟩ := reached
  · exact ⟨q, tagged, clear ▸ st⟩
  · exact ⟨q, tagged, clear ▸ st.toTableState free _⟩

#print axioms ColdWildcardPullAt.Table.pull_of_run
#print axioms coldWildcardResolving_egress_pull_all
#print axioms coldWildcardResolving_guarded_egress_pull_all
#print axioms coldWildcardMany_egress_pull_all_reads

end StackGlue.Poll
