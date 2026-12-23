import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTcp

/-! # `SocketSet.pull_transports` with both report histories

The native call pulls every TCP report first, then decides from the UDP sockets
alone whether to pull UDP's. The two lists below are those reads in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- A report one of the two transports handed up. -/
inductive TransportReport where
  | tcp (notice : TcpNotice)
  | udp (report : Ab)

/-- The native order: TCP's reports, then UDP's. -/
def transportReports (tcp : List TcpNotice) (udp : List Ab) : List TransportReport :=
  tcp.map .tcp ++ udp.map .udp

/-- The two calls inside one native `pull_transports` from `before` to `after`.
`middle` is TCP's table after its last read. -/
inductive TransportPullCalls (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (tick : U64) (before : Sockets)
    (tcpReads : List (TcpNotice × TcpSocks)) (middle : TcpSocks) : Bool → Sockets → Prop
  /-- No SEND error was owed and no row had a datagram: UDP was not pulled. -/
  | quiet (idle : before.udp.udp.send_error = none)
      (empty : sockets.udp.UdpSockets.waiting udp before.udp = ok false) :
      TransportPullCalls tcp udp tick before tcpReads middle true
        { before with
          tcp := { middle with
            touched := middle.touched || !tcpReads.isEmpty
            reported := middle.reported || !tcpReads.isEmpty }
          udp_quiet := true }
  | drained {udpAfter : sockets.udp.UdpSockets UM UE U P Rows Addr}
      {handed : Bool} (pulled : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok (handed, udpAfter))
      (asked : before.udp.udp.send_error ≠ none ∨ sockets.udp.UdpSockets.waiting udp before.udp = ok true) :
      TransportPullCalls tcp udp tick before tcpReads middle false
        { before with
          tcp := { middle with
            touched := middle.touched || !tcpReads.isEmpty
            reported := middle.reported || !tcpReads.isEmpty }
          udp := udpAfter, arrived_changed := handed || before.arrived_changed, udp_quiet := false }

/-- What native `pull_transports` called and returned. -/
theorem socket_pull_transports_calls {before after : Sockets} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after) :
    ∃ tcpReads middle,
      TcpPullReportReads tcp tick before.tcp tcpReads middle ∧ middle.host.reports_owed = false ∧
      TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick before.tcp.host
        (tcpReads.map (fun r => .Up r.1) ++ [.Nothing]) after.tcp.host ∧
      TransportPullCalls tcp udp tick before tcpReads middle after.udp_quiet after := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨pulled, middle⟩, tcpRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨reads, native, some_, owed, steps⟩ := tcp_pull_report_reads tcp tcpRun
  obtain ⟨kept, reported, run⟩ := Library.bind_ok_inv run
  obtain rfl : kept = { middle with
      touched := middle.touched || !reads.isEmpty
      reported := middle.reported || !reads.isEmpty } := by
    rw [← some_]
    cases pulled with
    | true => cases Library.ok_inj reported; simp
    | false => cases Library.ok_inj reported; simp
  obtain ⟨quiet, asked, run⟩ := Library.bind_ok_inv run
  have idle : quiet = true ↔ before.udp.udp.send_error = none ∧
      sockets.udp.UdpSockets.waiting udp before.udp = ok false := by
    cases free : before.udp.udp.send_error with
    | some _ =>
      simp only [free, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at asked
      cases Library.ok_inj asked; simp
    | none =>
      simp only [free, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at asked
      obtain ⟨b, waits, asked⟩ := Library.bind_ok_inv asked
      cases Library.ok_inj asked
      rw [waits]; cases b <;> simp
  cases quiet with
  | true =>
    cases Library.ok_inj run
    exact ⟨reads, middle, native, owed, steps, .quiet (idle.mp rfl).1 (idle.mp rfl).2⟩
  | false =>
    obtain ⟨_, _, drain, rfl⟩ := StackEffect.pull_transports_udp run
    refine ⟨reads, middle, native, owed, steps, .drained drain ?_⟩
    by_cases free : before.udp.udp.send_error = none
    · simp only [free, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at asked
      obtain ⟨b, waits, asked⟩ := Library.bind_ok_inv asked
      cases b with
      | true => exact .inr waits
      | false => cases Library.ok_inj asked
    · exact .inl free

/-- `pull_transports` while wildcards wait for lookups, at the sockets it
returned. A quiet call leaves the UDP sockets and their history as they were. -/
theorem coldWildcardResolving_pull_transports_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before after : Sockets} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after)
    {history : ColdWildcardResolvingHistory} (initial : history.At udp c₀ facts₀ n before) :
    ∃ (tcpReads : List (TcpNotice × TcpSocks)) (middle : TcpSocks) (final : ColdWildcardResolvingHistory)
      (reports : List TransportReport),
      TcpPullReportReads tcp tick before.tcp tcpReads middle ∧ middle.host.reports_owed = false ∧
      TransportPullCalls tcp udp tick before tcpReads middle after.udp_quiet after ∧
      final.At udp c₀ facts₀ n after ∧ after.udp.udp.send_error = none ∧
      ((after.udp_quiet = true ∧ after.udp = before.udp ∧ final = history ∧ history.base.refusal = none ∧
          reports = transportReports (tcpReads.map (·.1)) []) ∨
        (after.udp_quiet = false ∧ ∃ reads last,
          ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick history final
            before.udp.udp after.udp.udp reads last ∧
          reports = transportReports (tcpReads.map (·.1)) (udpPullReports (reads.map (·.answer))))) := by
  obtain ⟨tcpReads, middle, native, owed, _, calls⟩ := socket_pull_transports_calls run
  have whole := calls
  generalize flag : after.udp_quiet = quiet at calls
  cases calls with
  | quiet idle empty =>
    refine ⟨tcpReads, middle, history, _, native, owed, whole, initial, idle, .inl ⟨rfl, rfl, rfl, ?_, rfl⟩⟩
    obtain ⟨_, _, _, _, state⟩ := initial
    cases refusal : history.base.refusal with
    | none => rfl
    | some r => have owes := state.body.report; rw [refusal] at owes; have := owes.1; rw [idle] at this; cases this
  | drained pulled asked =>
    obtain ⟨final, reads, last, _, done, at_⟩ :=
      coldWildcardResolving_egress_pull_all storage sendFacts pulled initial
    exact ⟨tcpReads, middle, final, _, native, owed, whole, at_, done.settled.1, .inr ⟨rfl, reads, last, done, rfl⟩⟩

/-- The same from the ordinary or owing stage. It ends in the ordinary stage. -/
theorem coldWildcardMany_pull_transports_reads_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before after : Sockets} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n before) :
    ∃ (tcpReads : List (TcpNotice × TcpSocks)) (middle : TcpSocks) (final : ColdWildcardEgressHistory)
      (reports : List TransportReport),
      TcpPullReportReads tcp tick before.tcp tcpReads middle ∧ middle.host.reports_owed = false ∧
      TransportPullCalls tcp udp tick before tcpReads middle after.udp_quiet after ∧
      final.At udp c₀ facts₀ n after ∧ after.udp.udp.send_error = none ∧
      ((after.udp_quiet = true ∧ after.udp = before.udp ∧ final = history ∧ history.refusal = none ∧
          reports = transportReports (tcpReads.map (·.1)) []) ∨
        (after.udp_quiet = false ∧ ∃ reads last,
          ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick
            ⟨history, fun _ => .none, []⟩ ⟨final, fun _ => .none, []⟩ before.udp.udp after.udp.udp reads last ∧
          reports = transportReports (tcpReads.map (·.1)) (udpPullReports (reads.map (·.answer))))) := by
  obtain ⟨tcpReads, middle, native, owed, _, calls⟩ := socket_pull_transports_calls run
  have whole := calls
  generalize flag : after.udp_quiet = quiet at calls
  cases calls with
  | quiet idle empty =>
    refine ⟨tcpReads, middle, history, _, native, owed, whole, initial, idle, .inl ⟨rfl, rfl, rfl, ?_, rfl⟩⟩
    obtain ⟨_, _, _, _, state⟩ := coldWildcardResolving_at_none_iff (log := []).mpr initial
    cases refusal : history.refusal with
    | none => rfl
    | some r =>
      have owes := state.body.report; dsimp only at owes; rw [refusal] at owes
      have := owes.1; rw [idle] at this; cases this
  | drained pulled asked =>
    obtain ⟨final, reads, last, _, done, _, _, at_⟩ :=
      coldWildcardMany_egress_pull_all_reads storage sendFacts pulled initial
    exact ⟨tcpReads, middle, final, _, native, owed, whole, at_, done.settled.1, .inr ⟨rfl, reads, last, done, rfl⟩⟩

/-- `pull_transports` at the stack's clock, inside the whole egress state. Link,
IP and the device are the ones before the call, and the socket pair is the one
it returned. -/
theorem coldWildcardResolving_guarded_pull_transports
    {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (frame : ∀ {state : State} {after : Sockets},
      sockets.upper.SocketSet.pull_transports tcp udp state.sockets state.ifaceState.stack.last_now = ok after →
      ready state → ready { state with sockets := after })
    {state out : State} {after : Sockets}
    (run : sockets.upper.SocketSet.pull_transports tcp udp state.sockets state.ifaceState.stack.last_now = ok after)
    (returned : out = { state with sockets := after })
    {history : ColdWildcardResolvingHistory}
    (startReady : ready state) (initial : history.At udp c₀ facts₀ n state.sockets) :
    out.ifaceState.stack.link = state.ifaceState.stack.link ∧ out.ifaceState.stack.ip = state.ifaceState.stack.ip ∧
    out.dev = state.dev ∧ ready out ∧ history.Reaches udp c₀ facts₀ n out.sockets := by
  subst returned
  refine ⟨rfl, rfl, rfl, frame run startReady, ?_⟩
  obtain ⟨_, _, final, _, _, _, _, at_, _, ⟨_, _, rfl, _⟩ | ⟨_, _, _, done, _⟩⟩ :=
    coldWildcardResolving_pull_transports_of_run storage sendFacts run initial
  · exact ⟨final, .empty, [], at_, by simp [ColdWildcardEgressEvents.append, ColdWildcardEgressEvents.empty], by simp⟩
  · exact done.reaches at_

#print axioms socket_pull_transports_calls
#print axioms coldWildcardResolving_pull_transports_of_run
#print axioms coldWildcardMany_pull_transports_reads_of_run
#print axioms coldWildcardResolving_guarded_pull_transports

end StackGlue.Poll
