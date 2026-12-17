import StackProofs.Top.Glue.PollUdpPublicEgressRetryCrossed
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryRetry

/-! # The resolving UDP history after `.Retry`, for the answer the step got

The results of `coldWildcardResolving_udp_step_no_send_of_run` and
`coldWildcardResolving_udp_step_ordinary_retry_of_run` name some lookup or some
reason. Here the answer is fixed first, so a lookup is logged exactly when Link
named one, and it is that one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The history after `answer` for the wildcard `occ`, taken with the source
`source`, that was first on its row between `before` and `after`. -/
def ColdWildcardResolvingHistory.wildcardRetried (history : ColdWildcardResolvingHistory)
    (before after : List ColdWildcardTracked) (occ : ColdWildcardOccurrence) (source : addresses.Address) :
    TransportRetryAnswer → ColdWildcardResolvingHistory
  -- It stays first on its row, and a lookup it waited for stays.
  | .later none => history.next ⟨[], [], [.prepareSelectSource occ source]⟩
      (history.base.tracked.map (·.settled)) none history.lookups []
  -- It stays first on its row and waits for `hop`.
  | .later (some hop) => history.next ⟨[], [], [.prepareSelectSource occ source]⟩
      (history.base.tracked.map (·.settled)) none (history.lookups.set occ.slot (.resolving hop))
      [.waits occ source hop]
  -- It left its queue, and its lookup with it. `why` is owed for it.
  | .never why => history.next ⟨[], [], [.prepareSelectSource occ source, .unsentRefusal occ why]⟩
      ((before ++ after).map fun t => t.settled.behindHead occ.slot) (some (occ, why))
      (history.lookups.set occ.slot .none) []

/-- The ordinary events of `answer` for the SEND `unit`, whose packet was first on
its row in `ready`. -/
inductive OrdinaryRetryEvents (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (ready : UdpState)
    (now : U64) (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) :
    TransportRetryAnswer → ColdWildcardEgressEvents → Prop
  | later (token : Option U64) :
      OrdinaryRetryEvents mem c₀ ready now unit (.later token)
        ⟨token.toList.map udpWaitingEvent,
          token.toList.map (fun hop => .waiting hop.val) ++ [.deferred (callTime now)], []⟩
  | never {why : fictionet_interface_datagrams.SendRefusal} {q : RunWithConfig}
      {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
      {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
      (selected : ColdWildcardOrdinarySelected mem c₀ ready q tagged earlier later packet src addrs sent unit) :
      OrdinaryRetryEvents mem c₀ ready now unit (.never why)
        ⟨udpRefusedEvents c₀ q packet src sent why, [.down (.request unit.requested), .unsent why], []⟩

/-- The trackers after `answer` for the ordinary packet first on row `i`. -/
def coldWildcardTrackedAfterOrdinary (tracked : List ColdWildcardTracked) (i : Usize) :
    TransportRetryAnswer → List ColdWildcardTracked
  | .later _ => tracked.map (·.settled)
  | .never _ => tracked.map fun t => t.settled.behindHead i

/-- What `answer` for the SEND `unit` that `prepare` took did to `history`. -/
inductive ColdWildcardResolvingRetried (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) (history : ColdWildcardResolvingHistory)
    (set set' : Sockets) (ready : UdpState)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (answer : TransportRetryAnswer) :
    Prop
  /-- `unit` was the wildcard `occ`. -/
  | wildcard {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base before after occ phase unit)
      (at_ : (history.wildcardRetried before after occ (coldWildcardSource occ set.udp.udp) answer).At
        udp c₀ facts₀ n set')
  /-- `unit` was an ordinary packet. Every lookup stays. -/
  | ordinary {events : ColdWildcardEgressEvents}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked ready.chosen unit)
      (idle : history.lookups ready.chosen = .none)
      (ran : OrdinaryRetryEvents udp.fictionet_layer_udpmemoryMemoryInst c₀ ready now unit answer events)
      (at_ : (history.next events (coldWildcardTrackedAfterOrdinary history.base.tracked ready.chosen answer)
        none history.lookups []).At udp c₀ facts₀ n set')

/-- The history goes on at the returned sockets. -/
theorem ColdWildcardResolvingRetried.reaches {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64} {history : ColdWildcardResolvingHistory}
    {set set' : Sockets} {ready : UdpState}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {answer : TransportRetryAnswer}
    (retried : ColdWildcardResolvingRetried udp c₀ facts₀ n now history set set' ready unit answer) :
    history.Reaches udp c₀ facts₀ n set' := by
  cases retried with
  | wildcard _ at_ =>
    rcases answer with (_ | _) | _ <;> exact ⟨_, _, _, at_, rfl, rfl⟩
  | ordinary _ _ _ at_ => exact ⟨_, _, _, at_, rfl, rfl⟩

/-! ## The SEND error after each call -/

private theorem udp_unsent_owes {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (run : udpUnsent mem s now why = ok s') :
    s'.send_error = some why := by
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem udp_deferred_keeps_error {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize} {s s' : UdpState} {now : U64}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (inside : s.chosen.val < n.val)
    (run : udpDeferred mem s now = ok s') : s'.send_error = s.send_error := by
  have row := udp_deferred_row_of_run laws count inside run
  by_cases early : now < core.num.U64.MAX
  · rw [(row.marked early).1]
  · rw [row.idle early]

section Later

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {now : U64} {history : ColdWildcardResolvingHistory}
variable {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {ready : Udp UM U P Rows Addr}
variable {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

private theorem settled_tracked_twice (tracked : List ColdWildcardTracked) :
    (tracked.map (·.settled)).map (·.settled) = tracked.map (·.settled) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_, _, phase⟩ := t
  cases phase <;> rfl

private theorem lookup_heads (initial : history.At udp c₀ facts₀ n set) :
    (∀ i, history.lookups i ≠ .none → ∃ t ∈ history.base.tracked.map (·.settled),
      t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6) ∧
    ∀ more, ColdWildcardLookupsLogged (history.base.tracked.map (·.settled)) history.lookups
      (history.log ++ more) := by
  have kept := ColdWildcardHeadsKept.settled history.base.tracked history.lookups
  refine ⟨kept.lookupHead ?_, kept.logged initial.2.1⟩
  obtain ⟨_, _, _, _, st⟩ := initial
  exact st.body.lookupHead

/-- IP, or Link without an IPv6 lookup, answered "later" to the wildcard `occ`. -/
private theorem wildcard_later_none (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (initial : history.At udp c₀ facts₀ n set) (count : set'.udp.count = n)
    (sound : ∀ i hop, history.lookups i ≠ .failed hop) {p readyP : UdpState}
    (cleared : UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst history.lookups ready readyP)
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p history.base.events.ordinary
      history.base.events.pulls history.base.tracked history.base.refusal history.base.events.wildcards)
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    (taken : ColdWildcardResolvingHead udp c₀ facts₀ n now history set.udp.udp ready p readyP before after occ
      phase unit)
    (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp) :
    (history.wildcardRetried before after occ (coldWildcardSource occ set.udp.udp) (.later none)).At
      udp c₀ facts₀ n set' := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨heads, logged⟩ := lookup_heads initial
  have split_ := taken.head.tracked
  rw [split_] at rel
  have selectedP : readyP.chosen = occ.slot := by rw [taken.sameP.2]; exact taken.head.selected
  have source : coldWildcardSource occ p = coldWildcardSource occ set.udp.udp := by
    unfold coldWildcardSource; rw [taken.sameP.1]
  obtain ⟨sock, _, _, _, _, _, read, _⟩ := taken.row
  have inside := taken.inside
  rw [← taken.head.selected] at inside read
  obtain ⟨p', deferredP, cleared'⟩ := udp_deferred_cleared rows taken.countR inside ⟨sock, read⟩ cleared deferred
  obtain ⟨_, _, _, _, _, next⟩ := coldWildcardMany_prepare_deferred_of_run storage rel taken.prepareP selectedP
    deferredP
  refine .of_ready rows count ?_ cleared' heads sound (logged [])
  change ColdWildcardManyRel _ _ _ _ _ _ _ _ _ (_ ++ [.prepareSelectSource occ (coldWildcardSource occ p)]) at next
  rw [source] at next
  simpa only [ColdWildcardResolvingHistory.wildcardRetried, ColdWildcardResolvingHistory.next,
    ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil, split_] using next

/-- IP, or Link without an IPv6 lookup, answered "later". -/
private theorem retried_later_none (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (initial : history.At udp c₀ facts₀ n set) (count : set'.udp.count = n)
    (prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp now = ok (some unit, ready))
    (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp) :
    ColdWildcardResolvingRetried udp c₀ facts₀ n now history set set' ready unit (.later none) ∧
    set'.udp.udp.send_error = none := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨_, sound, freeR, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, next⟩⟩ :=
    coldWildcardResolving_prepare_some storage initial prepare
  · exact ⟨.wildcard taken.head (wildcard_later_none storage initial count sound cleared rel taken deferred),
      (udp_deferred_keeps_error rows taken.countR (by rw [taken.head.selected]; exact taken.inside) deferred).trans
        freeR⟩
  · obtain ⟨heads, logged⟩ := lookup_heads initial
    obtain ⟨sock, read, _⟩ := head.row
    have countR : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        ready.rows = ok n := cleared.count.symm.trans next.choose_spec.choose_spec.body.count
    obtain ⟨p', deferredP, cleared'⟩ := udp_deferred_cleared rows countR head.inside ⟨sock, read⟩ cleared deferred
    have sameP := cleared.choice
    obtain ⟨_, next⟩ := coldWildcardMany_deferred_ordinary_of_run rows next (sameP.2.trans freeR)
      (by rw [sameP.1]; exact head.inside)
      ⟨sock, by rw [sameP.1, cleared.same_row rows idle]; exact read⟩ deferredP
    rw [settled_tracked_twice] at next
    refine ⟨.ordinary head idle (.later none) (.of_ready rows count ?_ cleared' heads sound (logged [])),
      (udp_deferred_keeps_error rows countR head.inside deferred).trans freeR⟩
    simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, coldWildcardTrackedAfterOrdinary,
      ColdWildcardEgressEvents.append, List.append_nil, Option.toList_none, List.map_nil, List.nil_append] using next

/-- The IPv6 wildcard `occ`, first on its row, started to wait for `hop` after the
history `after` held at `plain`. -/
private theorem at_marked (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {after : ColdWildcardResolvingHistory} {plain : UdpState} {occ : ColdWildcardOccurrence}
    {phase : ColdWildcardPhase} {hop : U64} {source : addresses.Address}
    (at_ : after.At udp c₀ facts₀ n { set' with udp := { set'.udp with udp := plain } })
    (free : plain.send_error = none)
    (member : (⟨occ, 0, phase⟩ : ColdWildcardTracked) ∈ after.base.tracked) (family : occ.family = .v6)
    (mark : UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp occ.slot hop) :
    ColdWildcardResolvingHistory.At ⟨after.base, after.lookups.set occ.slot (.resolving hop),
      after.log ++ [.waits occ source hop]⟩ udp c₀ facts₀ n set' := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨count, logged, q, tagged, st⟩ := at_
  have oldHead := st.body.lookupHead
  have sound := st.lookupSound free
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  have inside := (st.body.present _ member).1
  have idle : ∀ sk, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      p.rows occ.slot = ok (some sk) → sk.wait_v6 = .None := by
    intro sk readP
    obtain ⟨plainSock, readPlain, queued, _⟩ := mark.row
    have there := cleared.fwd readPlain
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans readP))
    have head := stP.body.heads _ _ inside readP (by rw [ColdWildcardLookup.clear_tx]; exact queued)
    rwa [ite_eq_left (coldWildcardAt_iff.mpr ⟨_, member, rfl, rfl⟩)] at head
  refine ⟨count, fun i hop' some_ => ?_, q, tagged, stP.of_ready rows (cleared.marked mark idle)
    (fun i some_ => ?_) fun _ i hop' failed => ?_⟩
  · change ((after.lookups.set occ.slot _) i).hop? = _ at some_
    by_cases eq : i = occ.slot
    · rw [eq, ColdWildcardLookups.set_same] at some_
      obtain rfl := Option.some.inj some_
      exact ⟨_, member, eq.symm, rfl, _, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · rw [ColdWildcardLookups.set_other _ eq] at some_
      obtain ⟨t, ht, slot, pos, src, there⟩ := logged i hop' some_
      exact ⟨t, ht, slot, pos, src, List.mem_append_left _ there⟩
  · by_cases eq : i = occ.slot
    · exact ⟨_, member, eq.symm, rfl, family⟩
    · exact oldHead i (ColdWildcardLookups.set_other (lookups := after.lookups) _ eq ▸ some_)
  · change (after.lookups.set occ.slot _) i = _ at failed
    by_cases eq : i = occ.slot
    · rw [eq, ColdWildcardLookups.set_same] at failed; cases failed
    · rw [ColdWildcardLookups.set_other _ eq] at failed; exact sound i hop' failed

/-- Link named the IPv6 lookup `hop`. -/
private theorem retried_later_some (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (initial : history.At udp c₀ facts₀ n set) (count : set'.udp.count = n)
    (ipv6 : ∃ address, unit.requested.destination = .V6 address) {marked : UdpState} {hop : U64}
    (prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp now = ok (some unit, ready))
    (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
    (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp) :
    ColdWildcardResolvingRetried udp c₀ facts₀ n now history set set' ready unit (.later (some hop)) ∧
    set'.udp.udp.send_error = none := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨_, sound, freeR, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, next⟩⟩ :=
    coldWildcardResolving_prepare_some storage initial prepare
  · obtain ⟨sock, _, _, _, _, _, read, nonempty, _⟩ := taken.row
    have inside := taken.inside
    rw [← taken.head.selected] at inside read
    obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run rows taken.countR inside read nonempty waiting deferred
    have freeA : plain.send_error = none := (udp_deferred_keeps_error rows taken.countR inside alone).trans freeR
    have free : set'.udp.udp.send_error = none := by rw [differs.frame]; exact freeA
    rw [taken.head.selected] at differs
    refine ⟨?_, free⟩
    have family : occ.family = .v6 := by
      obtain ⟨address, destination⟩ := ipv6
      obtain ⟨_, prepared⟩ := taken.head.prepared
      have remote := occ.remoteOk
      rw [prepared.request] at destination
      change occ.remote = _ at destination
      cases fam : occ.family with
      | v6 => rfl
      | v4 => rw [fam] at remote; obtain ⟨_, v4, _⟩ := remote; rw [destination] at v4; cases v4
    have member : (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled ∈ history.base.tracked.map (·.settled) :=
      List.mem_map_of_mem (by rw [taken.head.tracked]; exact List.mem_append_right _ List.mem_cons_self)
    have marked_ := at_marked (source := coldWildcardSource occ set.udp.udp) storage
      (wildcard_later_none (set' := { set' with udp := { set'.udp with udp := plain } }) storage initial count
        sound cleared rel taken alone) freeA member family differs
    change ColdWildcardResolvingHistory.At ⟨_, _, (history.log ++ []) ++ _⟩ _ _ _ _ _ at marked_
    rw [List.append_nil] at marked_
    exact .wildcard taken.head marked_
  · obtain ⟨heads, logged⟩ := lookup_heads initial
    obtain ⟨_, _, _, _, q, tagged, _, readyP, _, cleared, _, _, before, retained, untracked⟩ :=
      coldWildcardResolving_prepare_ordinary storage initial prepare head.ordinary
    have countR := cleared.count.symm.trans before.body.count
    obtain ⟨⟨markedP, waitingP, clearedM⟩, sameChosen, sameCount, live⟩ := udp_waiting_cleared rows idle cleared waiting
    obtain ⟨sock0, read0, nonempty⟩ := head.row
    obtain ⟨p', deferredP, cleared'⟩ := udp_deferred_cleared rows (sameCount.trans countR)
      (by rw [sameChosen]; exact head.inside) (by rw [sameChosen]; exact live ⟨sock0, read0⟩) clearedM deferred
    obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run rows countR head.inside read0 nonempty waiting deferred
    obtain ⟨_, _, _, _, _, _, _, _, _, _, next⟩ :=
      coldWildcardMany_waits_ordinary_state storage before retained untracked ipv6 waitingP deferredP
    rw [settled_tracked_twice] at next
    have finish : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p' _ _ _ _ _ :=
      ⟨_, _, next⟩
    refine ⟨.ordinary head idle (.later (some hop)) (.of_ready rows count ?_ cleared' heads sound (logged [])), ?_⟩
    · simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        coldWildcardTrackedAfterOrdinary, ColdWildcardEgressEvents.append, List.append_nil, Option.toList_some,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append] using finish
    · rw [differs.frame]
      exact (udp_deferred_keeps_error rows countR head.inside alone).trans freeR

end Later

/-- The sockets a step that answered `.Retry` returned, for the calls it made. -/
theorem coldWildcardResolving_retried_of_calls {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    {history : ColdWildcardResolvingHistory} {ready : UdpState}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {answer : TransportRetryAnswer}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpLayerTop.IpEv}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (.Retry, s', dev', set'))
    (calls : UdpRetryCalls udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now set.udp.udp ready
      set'.udp.udp unit answer)
    (crossed : TransportRetryCrossed isIp s.stack s'.stack unit.requested answer linkCrossed ipCrossed)
    (initial : history.At udp c₀ facts₀ n set) :
    ColdWildcardResolvingRetried udp c₀ facts₀ n s.stack.last_now history set set' ready unit answer ∧
    set'.udp.udp.send_error = answer.owes := by
  obtain ⟨_, written, _⟩ := udp_step_no_send_of_run (by simp) step
  have count : set'.udp.count = n := by rw [written]; exact initial.1
  cases calls with
  | @later marked token prepare recorded deferred =>
    cases token with
    | none =>
      obtain rfl := Library.ok_inj recorded
      exact retried_later_none storage initial count prepare deferred
    | some hop =>
      have ipv6 : ∃ address, unit.requested.destination = .V6 address := by
        obtain ⟨_, _, _, hd, _, _, _, header, next, _⟩ := crossed.token_names_next_hop
        cases family : unit.requested.destination with
        | V6 address => exact ⟨address, rfl⟩
        | V4 _ =>
          obtain ⟨_, v4⟩ := ip_ready_v4_next_hop family header
          rw [next] at v4; cases v4
      exact retried_later_some storage initial count ipv6 prepare recorded deferred
  | @never why prepare unsent =>
    have owes := udp_unsent_owes (now := s.stack.last_now) unsent
    refine ⟨?_, owes⟩
    have owesNone : ∀ {next : UdpState}, udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready s.stack.last_now =
        ok next → next.send_error = none := fun {next} deferred =>
      (retried_later_none (set' := { set' with udp := { set'.udp with udp := next } }) storage initial count
        prepare deferred).2
    have notLater : ∀ {i : Usize} {plain : UdpState} {hop : U64},
        udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready s.stack.last_now = ok plain →
        ¬ UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp i hop := fun alone mark => by
      have := mark.frame ▸ owes
      rw [show _ = none from owesNone alone] at this
      cases this
    have same_ : ∀ {header ready'}, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
        s.stack.last_now = ok (some header, ready') → header = unit ∧ ready' = ready := fun other => by
      obtain ⟨one, two⟩ := Library.ok_pair_inj (other.symm.trans prepare)
      exact ⟨Option.some.inj one, two⟩
    by_cases top : coldWildcardAt history.base.tracked ready.chosen 0 = true
    · cases (coldWildcardResolving_udp_step_no_send_of_run storage (by simp) step initial).1 with
      | wildcardRefused head again _ at_ =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        obtain rfl := Option.some.inj ((udp_unsent_owes again).symm.trans owes)
        exact .wildcard head at_
      | wildcardDeferred head deferred _ _ =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        cases (owesNone deferred).symm.trans owes
      | wildcardWaits _ _ head _ _ alone onlyWait _ =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        exact (notLater alone onlyWait).elim
      | ordinaryDeferred head _ _ _ | ordinaryRefused head _ _ | ordinaryWaits _ _ head _ _ _ _ _ =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        have := head.ordinary
        rw [← head.chosen, top] at this
        cases this
    · cases (coldWildcardResolving_udp_step_ordinary_retry_of_run storage sendFacts step initial
        fun _ _ other => by rw [(same_ other).2]; exact Bool.eq_false_iff.mpr top).1 with
      | refused head idle again before selected _ _ _ _ at_ _ =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        obtain rfl := Option.some.inj ((udp_unsent_owes again).symm.trans owes)
        obtain rfl := head.chosen
        exact .ordinary head idle (.never selected) at_
      | waits _ _ head _ _ _ alone onlyWait =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        exact (notLater alone onlyWait).elim
      | deferred head deferred _ _ =>
        obtain ⟨rfl, rfl⟩ := same_ head.prepare
        cases (owesNone deferred).symm.trans owes

#print axioms ColdWildcardResolvingRetried.reaches
#print axioms coldWildcardResolving_retried_of_calls

end StackGlue.Poll
