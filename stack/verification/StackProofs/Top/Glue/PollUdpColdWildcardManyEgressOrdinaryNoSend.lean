import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendRefused
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendWaits
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSend

/-! # A native `udp_step` that kept or refused an ordinary send

`coldWildcardMany_udp_step_ordinary_no_send_of_run` takes the two ordinary cases of
`ColdWildcardNoSendBoundary` at the actual `udp_step` to a later history at the
sockets the step returned. After it, a step that sent nothing ends at a later
history unless an IPv6 wildcard has to wait for its next hop, on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- What a step at `now` did with the ordinary send first on its chosen row, when
IP or Link did not take it. `before` is the table native `prepare` left. -/
inductive ColdWildcardOrdinaryNoSend (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (isIp : Bool) (now : U64)
    (history : ColdWildcardEgressHistory) (set set' : Sockets) : Prop
  /-- IP or Link refused `packet`. It left its queue, and `why` is owed for row `i`. -/
  | refused {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {why : fictionet_interface_datagrams.SendRefusal} {q : RunWithConfig}
      {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
      {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.tracked i header)
      (unsent : udpUnsent udp.fictionet_layer_udpmemoryMemoryInst ready now why = ok set'.udp.udp)
      (before : ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ready
        history.events.ordinary history.events.pulls q tagged (history.tracked.map (·.settled)) none
        history.events.wildcards)
      (selected : ColdWildcardOrdinarySelected udp.fictionet_layer_udpmemoryMemoryInst c₀ ready q tagged
        earlier later packet src addrs sent header)
      (left : UdpHeadUnsent udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp why)
      (behind : ∀ t ∈ history.tracked, t.occ.slot = i → 0 < t.pos)
      (kept : ∀ t ∈ history.tracked, t.settled.KeptBehindHead udp.fictionet_layer_udpmemoryMemoryInst
        ready.rows set'.udp.udp.rows i)
      (after : ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set'.udp.udp
        (history.events.ordinary ++ udpRefusedEvents c₀ q packet src sent why)
        (history.events.pulls ++ [.down (.request header.requested), .unsent why])
        (udpRunRefused q (earlier ++ later) why) (earlier ++ later)
        (history.tracked.map fun t => t.settled.behindHead i) none history.events.wildcards)
      (at_ : (history.next ⟨udpRefusedEvents c₀ q packet src sent why,
          [.down (.request header.requested), .unsent why], []⟩
        (history.tracked.map fun t => t.settled.behindHead i) none).At udp c₀ facts₀ n set')
      (noneFailed : NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst set'.udp.udp.rows n.val) :
      ColdWildcardOrdinaryNoSend udp c₀ facts₀ n isIp now history set set'
  /-- `packet` waits for the IPv6 lookup `hop`. It is still first on row `i`. -/
  | waits {i : Usize} {ready marked : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
      {q : RunWithConfig} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
      {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
      {sent : Udp.Host.IpSend}
      (ethernet : isIp = false) (ipv6 : ∃ address, header.requested.destination = .V6 address)
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.tracked i header)
      (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp)
      (before : ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ready
        history.events.ordinary history.events.pulls q tagged (history.tracked.map (·.settled)) none
        history.events.wildcards)
      (selected : ColdWildcardOrdinarySelected udp.fictionet_layer_udpmemoryMemoryInst c₀ ready q tagged
        earlier later packet src addrs sent header)
      (row : ∃ sock d,
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row ready.rows i =
          ok (some sock) ∧
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          set'.udp.udp.rows i = ok (some { sock with wait_v6 := .Resolving hop, deferred := d }))
      (kept : ∀ t ∈ history.tracked, t.settled.KeptQueued udp.fictionet_layer_udpmemoryMemoryInst
        ready.rows set'.udp.udp.rows)
      (after : ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set'.udp.udp
        (history.events.ordinary ++ [udpWaitingEvent hop])
        (history.events.pulls ++ [.waiting hop.val, .deferred (callTime now)])
        (udpRunWaiting q (earlier ++ (i, udpPacketWaiting packet hop) :: later))
        (earlier ++ (i, udpPacketWaiting packet hop) :: later) (history.tracked.map (·.settled)) none
        history.events.wildcards)
      (at_ : (history.next ⟨[udpWaitingEvent hop], [.waiting hop.val, .deferred (callTime now)], []⟩
        (history.tracked.map (·.settled)) none).At udp c₀ facts₀ n set') :
      ColdWildcardOrdinaryNoSend udp c₀ facts₀ n isIp now history set set'

/-- The IPv6 wildcard `occ`, first on its row, waits for the lookup `hop`. -/
def ColdWildcardHeadWaits (udp : sockets.UdpMemory UM UE U P Rows Addr) (n : Usize) (isIp : Bool)
    (now : U64) (history : ColdWildcardEgressHistory) (set set' : Sockets) : Prop :=
  isIp = false ∧ ∃ before after occ phase ready marked header hop, occ.family = .v6 ∧
    ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
      history before after occ phase header ∧
    udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked ∧
    udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem ColdWildcardOrdinaryNoSend.reaches {tick : U64} {history : ColdWildcardEgressHistory}
    {set set' : Sockets} (done : ColdWildcardOrdinaryNoSend udp c₀ facts₀ n isIp tick history set set') :
    history.Reaches udp c₀ facts₀ n set' := by
  cases done with
  | refused _ _ _ _ _ _ _ _ at_ | waits _ _ _ _ _ _ _ _ _ _ at_ => exact ⟨_, _, at_, rfl⟩

/-- The ordinary cases of the boundary, at the sockets the actual step returned. -/
theorem coldWildcardMany_udp_step_ordinary_no_send_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {history : ColdWildcardEgressHistory}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set)
    (left : ColdWildcardNoSendBoundary udp c₀ facts₀ n isIp s.stack.last_now history set set') :
    ColdWildcardOrdinaryNoSend udp c₀ facts₀ n isIp s.stack.last_now history set set' ∨
      ColdWildcardHeadWaits udp n isIp s.stack.last_now history set set' := by
  obtain ⟨_, written, _⟩ := udp_step_no_send_of_run (by simp) step
  have count : set'.udp.count = n := by rw [written]; exact initial.1
  have table : ∀ {ready i header}, OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp
      ready s.stack.last_now history.tracked i header → ∃ q tagged, ColdWildcardManyTableState
        udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp history.events.ordinary
        history.events.pulls q tagged history.tracked history.refusal history.events.wildcards := by
    intro ready i header head
    rcases initial.2 with rel | ⟨q, tagged, st⟩
    · exact rel
    · exact ⟨q, tagged, st.toTableState head.noError.1 _⟩
  have untracked : ∀ i, coldWildcardAt history.tracked i 0 = false →
      coldWildcardAt (history.tracked.map (·.settled)) i 0 = false := fun i h => by
    rw [coldWildcardAt_map (f := (·.settled)) ColdWildcardTracked.settled_same]; exact h
  cases left with
  | @ordinaryRefused i ready header why head _ unsent =>
    obtain ⟨q, tagged, st⟩ := table head
    obtain rfl := head.chosen
    obtain ⟨_, ⟨_, prepared⟩, _, _, before, _⟩ :=
      coldWildcardMany_prepare_ordinary_state storage st head.prepare head.ordinary
    obtain ⟨_, behind, kept, gone, noneFailed, earlier, _, later, _, _, _, selected, after⟩ :=
      coldWildcardMany_unsent_ordinary_state storage before sendFacts prepared.ready
        (untracked _ head.ordinary) unsent
    rw [List.map_map, Function.comp_def] at after
    refine .inl (.refused head unsent before selected gone
      (fun t ht => behind t.settled (List.mem_map_of_mem ht)) (fun t ht => kept _ (List.mem_map_of_mem ht))
      after ⟨count, .inl ⟨udpRunRefused q (earlier ++ later) why, earlier ++ later, ?_⟩⟩ noneFailed)
    simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using after
  | @ordinaryWaits i ready marked plain header hop ethernet ipv6 head waiting deferred _ _ _ =>
    obtain ⟨q, tagged, st⟩ := table head
    obtain rfl := head.chosen
    obtain ⟨_, ⟨_, prepared⟩, _, _, before, _⟩ :=
      coldWildcardMany_prepare_ordinary_state storage st head.prepare head.ordinary
    obtain ⟨_, kept, row, earlier, packet, later, _, _, _, selected, after⟩ :=
      coldWildcardMany_waits_ordinary_state storage before prepared.ready (untracked _ head.ordinary) ipv6
        waiting deferred
    have twice : (history.tracked.map (·.settled)).map (·.settled) = history.tracked.map (·.settled) := by
      rw [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨_, _, phase⟩ := t
      cases phase <;> rfl
    rw [twice] at after
    refine .inl (.waits ethernet ipv6 head waiting deferred before selected row
      (fun t ht => kept _ (List.mem_map_of_mem ht)) after ⟨count, .inl
        ⟨udpRunWaiting q (earlier ++ (ready.chosen, udpPacketWaiting packet hop) :: later),
          earlier ++ (ready.chosen, udpPacketWaiting packet hop) :: later, ?_⟩⟩)
    simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using after
  | wildcardWaits ethernet ipv6 head waiting deferred _ _ _ _ =>
    exact .inr ⟨ethernet, _, _, _, _, _, _, _, _, ipv6, head, waiting, deferred⟩

/-- The native pull after the refused case: the refusal goes up for row `i`. -/
theorem ColdWildcardOrdinaryNoSend.pull_refused
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {tick later : U64} {history : ColdWildcardEgressHistory} {set set' : Sockets} {u : UdpState}
    {p : layer.Pulled Ab} {why : fictionet_interface_datagrams.SendRefusal}
    (done : ColdWildcardOrdinaryNoSend udp c₀ facts₀ n isIp tick history set set')
    (owed : set'.udp.udp.send_error = some why)
    (run : udpPull udp.fictionet_layer_udpmemoryMemoryInst set'.udp.udp later = ok (p, u)) :
    p = .Up (.IpResult (some set'.udp.udp.send_error_at) (.Refused why)) ∧
    u = { set'.udp.udp with send_error := none } ∧
    ∃ facts request src sent header,
      (history.next
        ⟨[.retainedSend facts request src sent,
            .configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why))))),
            coldWildcardDeliverEvent (ipSendRefusalOf why)],
          [.down (.request header), .unsent why] ++ pulled p, []⟩
        (history.tracked.map fun t => t.settled.behindHead set'.udp.udp.send_error_at) none).At
        udp c₀ facts₀ n { set' with udp := { set'.udp with udp := u } } := by
  cases done with
  | waits _ _ head _ _ before _ _ _ after _ =>
    have none_ := before.body.report
    have some_ := after.body.report
    rw [ColdWildcardManyReport, head.noError.2] at none_
    rw [ColdWildcardManyReport, owed] at some_
    cases none_.symm.trans some_
  | @refused i ready header why' q tagged earlier later packet src addrs sent head _ _ _ left _ _ after at_
      noneFailed =>
    have slot := left.frame
    have sameWhy : set'.udp.udp.send_error = some why' := by rw [slot]
    obtain rfl := Option.some.inj (owed.symm.trans sameWhy)
    have row : set'.udp.udp.send_error_at = i := by rw [slot]; exact head.chosen
    obtain ⟨answer, emptied, _, state⟩ := coldWildcardMany_pull_ordinary_refusal storage after owed noneFailed run
    refine ⟨answer, emptied, udpSendFactsAt c₀ q packet, packet.request, src, sent, header.requested, at_.1, .inl
      ⟨coldWildcardDelivered (udpRunRefused q (earlier ++ later) why), earlier ++ later, ?_⟩⟩
    rw [row]
    simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append] using state

/-- A step that sent nothing ends at a later history, unless an IPv6 wildcard has
to wait for its next hop. On bare IP it always does. -/
theorem coldWildcardMany_udp_step_no_send_reaches_unless_waits
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : ColdWildcardEgressHistory} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' ∨
      went = .Retry ∧ ColdWildcardHeadWaits udp n isIp s.stack.last_now history set set' := by
  rcases coldWildcardMany_udp_step_no_send_reaches storage noSend step initial with reached | ⟨rfl, left⟩
  · exact .inl reached
  · rcases coldWildcardMany_udp_step_ordinary_no_send_of_run storage sendFacts step initial left with done | waits
    · exact .inl done.reaches
    · exact .inr ⟨rfl, waits⟩

#print axioms coldWildcardMany_udp_step_ordinary_no_send_of_run
#print axioms ColdWildcardOrdinaryNoSend.pull_refused
#print axioms coldWildcardMany_udp_step_no_send_reaches_unless_waits

end StackGlue.Poll
