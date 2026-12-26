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

#print axioms socket_pull_transports_calls
end StackGlue.Poll
