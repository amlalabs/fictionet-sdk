import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollTurnDispatch

/-! # How TCP's turn ended when a transport turn answered Nothing

A TCP turn (`tcp_turn`) answers Nothing in two ways only: its last step prepared no segment
(`TcpTurnLast.none`), or its last step sent one and the single row's wake is then past the
table's clock (`TcpTurnLast.idle`). `turn_tcp_nothing` reads this off a transport turn that
asked TCP and answered Nothing, with the UDP turn that ran after TCP's when TCP had the first
turn.

These are facts of the native run alone. Nothing here is said of a layer's log. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The last step of a TCP turn that answered Nothing, with the state the steps of the turn
left, before `egress_done`. -/
inductive TcpTurnLast (isIp : Bool) (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : time.Instant) :
    iface.InterfaceOf R MB → D → Sockets → Prop
  /-- The last step prepared no segment. -/
  | none {state state' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
      (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp state now dev set =
        ok (.Nothing, state', dev', set')) :
      TcpTurnLast isIp driver tcp udp now state' dev' set'
  /-- The last step sent a segment, and the wake of the single row is past the table's clock. -/
  | idle {state state' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {wake : U64}
      (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp state now dev set =
        ok (.Sent, state', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host =
        ok wake)
      (nz : wake ≠ 0#u64) (future : wake > set'.tcp.now) :
      TcpTurnLast isIp driver tcp udp now state' dev' { set' with tcp := { set'.tcp with due_at := wake } }

/-- A run of TCP's steps that answered Nothing ended in one of the two ways. -/
theorem TcpTurnRun.nothing_last {state state' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set before state' dev' set' after went)
    (nothing : went = .Nothing) : TcpTurnLast isIp driver tcp udp now state' dev' set' := by
  induction run with
  | stop _ step => subst nothing; exact .none step
  | sentIdle step idle nz future => exact .idle step idle nz future
  | sentYieldWake => cases nothing
  | sentYield => cases nothing
  | sentMoreWake _ _ _ _ _ _ ih => exact ih nothing
  | sentMore _ _ _ _ ih => exact ih nothing

/-- A transport turn that asked TCP and answered Nothing: TCP's turn answered Nothing, in one of
the two ways, and it was the last of the turn or UDP's turn after it answered Nothing too. The
indices are the state the transport turn left. -/
inductive TurnTcpNothing (isIp : Bool) (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : time.Instant) :
    iface.InterfaceOf R MB → D → Sockets → Prop
  /-- TCP's turn was the last of the transport turn. -/
  | last {state mid : iface.InterfaceOf R MB} {dev midDev : D} {set midSet : Sockets} {udpMay finalSent : Bool}
      {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
      (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set false mid midDev midSet finalSent .Nothing)
      (done : sockets.tcp.TcpSockets.egress_done tcp midSet.tcp (finalSent || wentActive .Nothing) = ok tcpDone)
      (ended : TcpTurnLast isIp driver tcp udp now mid midDev midSet) :
      TurnTcpNothing isIp driver tcp udp now mid midDev { midSet with tcp := tcpDone }
  /-- TCP had the first turn, and UDP's turn after it answered Nothing. -/
  | thenUdp {state mid last : iface.InterfaceOf R MB} {dev midDev lastDev : D} {set midSet lastSet : Sockets}
      {udpMay finalSent marked after : Bool} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
      (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set false mid midDev midSet finalSent .Nothing)
      (done : sockets.tcp.TcpSockets.egress_done tcp midSet.tcp (finalSent || wentActive .Nothing) = ok tcpDone)
      (ended : TcpTurnLast isIp driver tcp udp now mid midDev midSet)
      (udpTurn : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp mid now midDev
        { midSet with tcp := tcpDone } false marked = ok (.Nothing, last, lastDev, lastSet, after)) :
      TurnTcpNothing isIp driver tcp udp now last lastDev lastSet

/-- A transport turn that asked TCP and answered Nothing. -/
theorem turn_tcp_nothing {state state' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {udpMay before after : Bool}
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp state now dev set (true, udpMay) before =
      ok (.Nothing, state', dev', set', after)) :
    TurnTcpNothing isIp driver tcp udp now state' dev' set' := by
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    obtain ⟨⟨first, s1, dev1, set1, c1⟩, ran, rest⟩ := Library.bind_ok_inv returned
    cases first with
    | Sent | Retry | Full => cases Library.ok_inj rest
    | Nothing =>
      obtain ⟨midSet, finalSent, tcpDone, run, done, rfl, -⟩ := tcp_turn_to_run ran
      have ended := run.nothing_last rfl
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at rest
        cases Library.ok_inj rest
        exact .last run done ended
      | true =>
        simp only [↓reduceIte] at rest
        exact .thenUdp run done ended rest
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    obtain ⟨⟨first, s1, dev1, set1, c1⟩, ran, rest⟩ := Library.bind_ok_inv returned
    cases first with
    | Sent | Retry | Full => cases Library.ok_inj rest
    | Nothing =>
      simp only [↓reduceIte] at rest
      obtain ⟨midSet, finalSent, tcpDone, run, done, rfl, -⟩ := tcp_turn_to_run rest
      exact .last run done (run.nothing_last rfl)

#print axioms TcpTurnRun.nothing_last
#print axioms turn_tcp_nothing

end StackGlue.Poll
