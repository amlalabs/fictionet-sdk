import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendWait
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressTcpFrame

/-! # A native `udp_step` that sent nothing, with any number of cold wildcards

`coldWildcardMany_udp_step_no_send_of_run` follows the literal calls of every
successful `InterfaceOf.udp_step` whose result is not `.Sent`. Three cases are
left as `ColdWildcardNoSendBoundary`: an ordinary packet that IP or Link refused,
an ordinary packet that waits for an IPv6 lookup, and a wildcard that waits for
one. After the last, no history is `At` the returned sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The phase of a wildcard after native `prepare` took it. One whose source was
never checked stays unchecked in its queue. -/
def ColdWildcardPhase.afterPrepare (phase : ColdWildcardPhase) (addr : addresses.Address) :
    ColdWildcardPhase :=
  match phase with
  | .unchecked => .unchecked
  | _ => .prepared addr

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The history after `events`, with these wildcards and this refusal. -/
def ColdWildcardEgressHistory.next (history : ColdWildcardEgressHistory) (events : ColdWildcardEgressEvents)
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    ColdWildcardEgressHistory :=
  ⟨history.events.append events, tracked, refusal⟩

/-- Native `prepare` at `now` took the wildcard `occ`, the first entry of its row. -/
structure ColdWildcardHeadPrepared (mem : memory.Memory UM U P Rows Addr) (n : Usize)
    (s ready : UdpState) (now : U64) (history : ColdWildcardEgressHistory)
    (before after : List ColdWildcardTracked) (occ : ColdWildcardOccurrence) (phase : ColdWildcardPhase)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  tracked : history.tracked = before ++ ⟨occ, 0, phase⟩ :: after
  noRefusal : history.refusal = none
  prepare : udpPrepare mem s now = ok (some header, ready)
  selected : ready.chosen = occ.slot
  prepared : ∃ s0, ColdWildcardPrepared mem n s s0 ready now occ header

/-- The source native code resolves for `occ`. -/
abbrev coldWildcardSource (occ : ColdWildcardOccurrence) (s : UdpState) : addresses.Address :=
  coldWildcardResolvedAddr occ.family s.source4 s.source6

/-- The steps this file does not carry into a later history. Each gives the
literal calls and the related state before them. -/
inductive ColdWildcardNoSendBoundary (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (isIp : Bool) (now : U64)
    (history : ColdWildcardEgressHistory) (set set' : Sockets) : Prop
  /-- IP or Link refused the ordinary packet first on row `i`. `unsent` takes it
  off its queue and owes `why` for row `i`. -/
  | ordinaryRefused {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {why : fictionet_interface_datagrams.SendRefusal}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.tracked i header)
      (related : (history.next .empty (history.tracked.map (·.settled)) none).At udp c₀ facts₀ n
        { set with udp := { set.udp with udp := ready } })
      (unsent : udpUnsent udp.fictionet_layer_udpmemoryMemoryInst ready now why = ok set'.udp.udp)
  /-- The ordinary IPv6 packet first on row `i` waits for the lookup `hop`.
  `plain` is what `deferred` alone returns. -/
  | ordinaryWaits {i : Usize} {ready marked plain : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
      (ethernet : isIp = false) (ipv6 : ∃ address, header.requested.destination = .V6 address)
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.tracked i header)
      (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp)
      (alone : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok plain)
      (onlyWait : UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp i hop)
      (related : (history.next ⟨[], [.deferred (callTime now)], []⟩ (history.tracked.map (·.settled)) none).At
        udp c₀ facts₀ n { set with udp := { set.udp with udp := plain } })
  /-- The IPv6 wildcard `occ` waits for the lookup `hop`. Its queue and index
  stay. No history is `At` these sockets. -/
  | wildcardWaits {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {ready marked plain : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
      (ethernet : isIp = false) (ipv6 : occ.family = .v6)
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history before after occ phase header)
      (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp)
      (alone : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok plain)
      (onlyWait : UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp occ.slot hop)
      (related : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp)]⟩
        (history.tracked.map (·.settled)) none).At udp c₀ facts₀ n
        { set with udp := { set.udp with udp := plain } })
      (none_ : ∀ later : ColdWildcardEgressHistory, ¬ later.At udp c₀ facts₀ n set')

/-- What a step that sent nothing did with the tracked wildcards and the
histories, at the sockets it returned. -/
inductive ColdWildcardNoSendOutcome (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (isIp : Bool) (now : U64)
    (history : ColdWildcardEgressHistory) (set set' : Sockets) : iface.Went → Prop
  /-- Nothing to send, or a SEND error is owed. -/
  | quiet
      (prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp now = ok (none, set'.udp.udp))
      (at_ : (history.next .empty (history.tracked.map (·.settled)) history.refusal).At udp c₀ facts₀ n set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Nothing
  /-- The device had no room for the wildcard `occ`. -/
  | wildcardFull {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp set'.udp.udp now
        history before after occ phase header)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp)]⟩
        (before.map (·.settled) ++
          ⟨occ, 0, phase.afterPrepare (coldWildcardSource occ set.udp.udp)⟩ :: after.map (·.settled)) none).At
        udp c₀ facts₀ n set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Full
  /-- The wildcard `occ` has to wait. Every index stays. -/
  | wildcardDeferred {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history before after occ phase header)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp)
      (row : UdpDeferredRow udp.fictionet_layer_udpmemoryMemoryInst n ready set'.udp.udp now occ.slot)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp)]⟩
        (history.tracked.map (·.settled)) none).At udp c₀ facts₀ n set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Retry
  /-- The wildcard `occ` was refused and left its queue. `why` is owed for its
  row, and the wildcards behind it on that row moved down by one. -/
  | wildcardRefused {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {why : fictionet_interface_datagrams.SendRefusal}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history before after occ phase header)
      (unsent : udpUnsent udp.fictionet_layer_udpmemoryMemoryInst ready now why = ok set'.udp.udp)
      (left : ColdWildcardUnsent udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp occ why)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp),
          .unsentRefusal occ why]⟩
        ((before ++ after).map fun t => t.settled.behindHead occ.slot) (some (occ, why))).At udp c₀ facts₀ n set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Retry
  /-- The device had no room for the ordinary packet first on row `i`. -/
  | ordinaryFull {i : Usize} {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp set'.udp.udp now
        history.tracked i header)
      (at_ : (history.next .empty (history.tracked.map (·.settled)) none).At udp c₀ facts₀ n set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Full
  /-- The ordinary packet first on row `i` has to wait, not for an IPv6 lookup. -/
  | ordinaryDeferred {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.tracked i header)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp)
      (row : UdpDeferredRow udp.fictionet_layer_udpmemoryMemoryInst n ready set'.udp.udp now i)
      (at_ : (history.next ⟨[], [.deferred (callTime now)], []⟩ (history.tracked.map (·.settled)) none).At
        udp c₀ facts₀ n set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Retry
  | boundary (left : ColdWildcardNoSendBoundary udp c₀ facts₀ n isIp now history set set') :
      ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp now history set set' .Retry

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

private theorem settled_twice (tracked : List ColdWildcardTracked) :
    (tracked.map (·.settled)).map (·.settled) = tracked.map (·.settled) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_, _, phase⟩ := t
  cases phase <;> rfl

/-- A history at a table whose SEND error slot is empty is in the first stage. -/
private theorem ColdWildcardEgressHistory.At.related_or_owed {history : ColdWildcardEgressHistory}
    {set : Sockets} (initial : history.At udp c₀ facts₀ n set) :
    ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
        history.events.ordinary history.events.pulls history.tracked history.refusal history.events.wildcards ∨
      set.udp.udp.send_error ≠ none ∧ ∃ q tagged,
        ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
          history.events.ordinary history.events.pulls q tagged history.tracked history.refusal := by
  obtain ⟨_, rel | ⟨q, tagged, st⟩⟩ := initial
  · exact .inl rel
  · by_cases free : set.udp.udp.send_error = none
    · exact .inl ⟨q, tagged, st.run, st.kept, st.notUnfit, st.body, st.slotSound free⟩
    · exact .inr ⟨free, q, tagged, st⟩

/-- Native `prepare` of the wildcard tracked at index 0, in either phase. -/
private theorem prepare_wildcard_head {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {s ready : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {tick : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (prepare : udpPrepare mem s tick = ok (some header, ready)) (selected : ready.chosen = occ.slot) :
    (∃ s0, ColdWildcardPrepared mem n s s0 ready tick occ header) ∧
    (∃ check, (phase.afterPrepare (coldWildcardSource occ s)).queuedCheck = some check) ∧
    ColdWildcardManyRel mem c₀ facts₀ n ready l h
      (before.map (·.settled) ++ ⟨occ, 0, phase.afterPrepare (coldWildcardSource occ s)⟩ :: after.map (·.settled))
      none (wcLog ++ [.prepareSelectSource occ (coldWildcardSource occ s)]) := by
  cases phase with
  | unchecked =>
    obtain ⟨_, _, _, prepared, _, _, next⟩ := coldWildcardMany_prepare_unchecked_of_run storage rel prepare selected
    exact ⟨prepared, ⟨_, rfl⟩, next⟩
  | pendingUnsentRefusal _ =>
    obtain ⟨_, _, st⟩ := rel
    exact (st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)).elim
  | _ =>
    obtain ⟨_, _, prepared, _, _, next⟩ := coldWildcardMany_prepare_selected_of_run storage rel rfl prepare selected
    exact ⟨prepared, ⟨_, rfl⟩, next⟩

/-- Every native `udp_step` that returned and sent nothing, on bare IP or Ethernet. -/
theorem coldWildcardMany_udp_step_no_send_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : ColdWildcardEgressHistory} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    ColdWildcardNoSendOutcome udp c₀ facts₀ n isIp s.stack.last_now history set set' went ∧
    UdpNoSendLower driver tcp udp isIp s s' now dev dev' set set' went := by
  obtain ⟨calls, written, lower⟩ := udp_step_no_send_of_run noSend step
  refine ⟨?_, lower⟩
  have laws := udpRowsOkOfLawful storage.rows
  have count : set'.udp.count = n := by rw [written]; exact initial.1
  -- A step that prepared a header started with no error owed.
  have start : ∀ {header ready}, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
      s.stack.last_now = ok (some header, ready) →
      ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
        history.events.ordinary history.events.pulls history.tracked history.refusal history.events.wildcards := by
    intro header ready prepare
    rcases initial.related_or_owed with rel | ⟨owed, _, _, st⟩
    · exact rel
    · cases (st.prepare_owed owed prepare).1
  -- The wildcard first on the chosen row.
  have wild : ∀ {header ready before after occ phase},
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (some header, ready) →
      history.refusal = none → history.tracked = before ++ ⟨occ, 0, phase⟩ :: after → ready.chosen = occ.slot →
      ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready s.stack.last_now
        history before after occ phase header := by
    intro header ready before after occ phase prepare clear split_ selected
    have rel := start prepare
    rw [split_] at rel
    exact ⟨split_, clear, prepare, selected, (prepare_wildcard_head storage rel prepare selected).1⟩
  cases calls with
  | quiet prepare =>
    refine .quiet prepare ⟨count, ?_⟩
    simp only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append_empty]
    rcases initial.related_or_owed with rel | ⟨owed, q, tagged, st⟩
    · exact .inl (coldWildcardMany_prepare_none_of_run laws rel prepare)
    · obtain ⟨_, _, same_, next⟩ := st.prepare_owed owed prepare
      rw [same_]; exact .inr ⟨q, tagged, next⟩
  | full prepare =>
    have rel := start prepare
    obtain ⟨clear, ⟨before, after, occ, phase, split_, selected⟩ | ⟨head, next⟩⟩ :=
      coldWildcardMany_prepare_some_of_run laws rel prepare
    · rw [split_] at rel
      refine .wildcardFull (wild prepare clear split_ selected) ⟨count, .inl ?_⟩
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using
        (prepare_wildcard_head storage rel prepare selected).2.2
    · refine .ordinaryFull head ⟨count, .inl ?_⟩
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append_empty] using next
  | deferred prepare deferred =>
    have rel := start prepare
    obtain ⟨clear, ⟨before, after, occ, phase, split_, selected⟩ | ⟨head, next⟩⟩ :=
      coldWildcardMany_prepare_some_of_run laws rel prepare
    · rw [split_] at rel
      obtain ⟨_, _, _, row, _, next⟩ := coldWildcardMany_prepare_deferred_of_run storage rel prepare selected deferred
      refine .wildcardDeferred (wild prepare clear split_ selected) deferred row ⟨count, .inl ?_⟩
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil, split_] using next
    · obtain ⟨sock, live, _⟩ := head.row
      obtain ⟨row, next⟩ := coldWildcardMany_deferred_ordinary_of_run laws next head.noError.2 head.inside
        ⟨sock, live⟩ deferred
      rw [settled_twice] at next
      refine .ordinaryDeferred head deferred row ⟨count, .inl ?_⟩
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using next
  | refused prepare unsent =>
    have rel := start prepare
    obtain ⟨clear, ⟨before, after, occ, phase, split_, selected⟩ | ⟨head, next⟩⟩ :=
      coldWildcardMany_prepare_some_of_run laws rel prepare
    · rw [split_] at rel
      obtain ⟨_, _, left, _, _, next⟩ := coldWildcardMany_prepare_unsent_of_run storage rel prepare selected unsent
      refine .wildcardRefused (wild prepare clear split_ selected) unsent left ⟨count, .inl ?_⟩
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using next
    · refine .boundary (.ordinaryRefused head ⟨initial.1, .inl ?_⟩ unsent)
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append_empty] using next
  | waits ethernet ipv6 prepare waiting deferred =>
    have rel := start prepare
    obtain ⟨clear, ⟨before, after, occ, phase, split_, selected⟩ | ⟨head, next⟩⟩ :=
      coldWildcardMany_prepare_some_of_run laws rel prepare
    · rw [split_] at rel
      obtain ⟨⟨s0, prepared⟩, ⟨check, queued⟩, q, tagged, st⟩ := prepare_wildcard_head storage rel prepare selected
      have member := List.mem_append_right (before.map (·.settled)) (List.mem_cons_self
        (a := (⟨occ, 0, phase.afterPrepare (coldWildcardSource occ set.udp.udp)⟩ : ColdWildcardTracked))
        (l := after.map (·.settled)))
      obtain ⟨sock, m, rest, met, pay, row, _, queue, entry⟩ := st.body.tracked_head member rfl queued
      have inside := (st.body.present _ member).1
      dsimp only at row inside
      have nonempty : sock.tx.len ≠ 0#usize := fun h0 => by
        have := queue.view.len; rw [h0] at this; simp at this
      rw [← selected] at row inside
      obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run laws st.body.count inside row nonempty waiting deferred
      have plainRow := udp_deferred_row_of_run laws st.body.count inside alone
      obtain ⟨_, _, _, _, _, next⟩ := coldWildcardMany_prepare_deferred_of_run storage rel prepare selected alone
      have family : occ.family = .v6 := by
        obtain ⟨address, destination⟩ := ipv6
        have remote := occ.remoteOk
        rw [prepared.request] at destination
        change occ.remote = _ at destination
        cases fam : occ.family with
        | v6 => rfl
        | v4 => rw [fam] at remote; obtain ⟨_, v4, _⟩ := remote; rw [destination] at v4; cases v4
      rw [selected] at differs
      refine .boundary (.wildcardWaits ethernet family (wild prepare clear split_ selected) waiting deferred
        alone differs
        ⟨initial.1, .inl ?_⟩ fun later at_ => ?_)
      · simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil, split_] using next
      · -- The row that waits still has the wildcard first.
        obtain ⟨plainSock, readPlain, _, read⟩ := differs.row
        have sameTx : plainSock.tx = sock.tx := by
          by_cases early : s.stack.last_now < core.num.U64.MAX
          · have r := (plainRow.marked early).2.2 sock row
            rw [selected, readPlain] at r
            rw [Option.some.inj (Library.ok_inj r)]
          · rw [plainRow.idle early] at readPlain
            change _ = _ at readPlain
            rw [← selected, row] at readPlain
            rw [Option.some.inj (Library.ok_inj readPlain)]
        have impossible : ∀ {c q ups tagged tracked refusal},
            ¬ ColdWildcardManyBody udp.fictionet_layer_udpmemoryMemoryInst c set'.udp.udp q ups n tagged
              tracked refusal := fun b =>
          coldWildcardMany_waiting_wildcard_not_related (by rw [← selected]; exact inside) read rfl
            (by rw [← sameTx] at queue; exact queue.view) (ColdWildcardPhase.queuedCheck_cases queued) entry b
        obtain ⟨_, ⟨_, _, st'⟩ | ⟨_, _, st'⟩⟩ := at_
        · exact impossible st'.body
        · exact impossible st'.body
    · obtain ⟨sock, live, nonempty⟩ := head.row
      have counted : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
          _ = ok n := next.choose_spec.choose_spec.body.count
      obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run laws counted head.inside live nonempty waiting deferred
      obtain ⟨_, next⟩ := coldWildcardMany_deferred_ordinary_of_run laws next head.noError.2 head.inside
        ⟨sock, live⟩ alone
      rw [settled_twice] at next
      refine .boundary (.ordinaryWaits ethernet ipv6 head waiting deferred alone differs ⟨initial.1, .inl ?_⟩)
      simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using next

/-- The history goes on at the returned sockets, or the step is a boundary. -/
theorem coldWildcardMany_udp_step_no_send_reaches
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : ColdWildcardEgressHistory} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' ∨
      went = .Retry ∧ ColdWildcardNoSendBoundary udp c₀ facts₀ n isIp s.stack.last_now history set set' := by
  cases (coldWildcardMany_udp_step_no_send_of_run storage noSend step initial).1 with
  | quiet _ at_ | wildcardFull _ at_ | wildcardDeferred _ _ _ at_ | wildcardRefused _ _ _ at_
  | ordinaryFull _ at_ | ordinaryDeferred _ _ _ at_ => exact .inl ⟨_, _, at_, rfl⟩
  | boundary left => exact .inr ⟨rfl, left⟩

/-- The transport laws from the step that sent and the three boundaries. A
wildcard that waits for an IPv6 lookup refutes `boundary`, so on Ethernet these
laws hold only where no wildcard waits for one. -/
theorem ColdWildcardEgressTransportLaws.ofSentAndBoundary
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sent : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
      {history : ColdWildcardEgressHistory},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set') →
      history.At udp c₀ facts₀ n set → history.Reaches udp c₀ facts₀ n set')
    (boundary : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
      {history : ColdWildcardEgressHistory},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set') →
      history.At udp c₀ facts₀ n set →
      ColdWildcardNoSendBoundary udp c₀ facts₀ n isIp s.stack.last_now history set set' →
      history.Reaches udp c₀ facts₀ n set') :
    ColdWildcardEgressTransportLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n := by
  refine .ofUdpStep fun {s s' dev dev' set set' went history} step initial => ?_
  by_cases sends : went = .Sent
  · subst sends; exact sent step initial
  · rcases coldWildcardMany_udp_step_no_send_reaches storage sends step initial with reached | ⟨rfl, left⟩
    · exact reached
    · exact boundary step initial left

#print axioms coldWildcardMany_udp_step_no_send_of_run
#print axioms coldWildcardMany_udp_step_no_send_reaches
#print axioms ColdWildcardEgressTransportLaws.ofSentAndBoundary

end StackGlue.Poll
