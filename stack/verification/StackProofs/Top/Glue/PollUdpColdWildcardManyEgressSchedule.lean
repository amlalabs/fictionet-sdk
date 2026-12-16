import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop

/-! # The two native calls that update indexed UDP evidence during scheduling

The scheduler's clock, TCP readiness and UDP waiting calls only read. The
lower frame branch writes the IP stack and device. Socket updates with an
indexed UDP history come from the actual transport turn and, on paths that
pull before giving TCP the next turn, the actual native UDP pull.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Per-call UDP correspondence for the transport turn and the UDP pull. Each
returns evidence at precisely the sockets in its native result. -/
structure ColdWildcardEgressNativeLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop where
  turn : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    {history : ColdWildcardEgressHistory},
    iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked) →
    history.At udp c₀ facts₀ n set →
    history.Reaches udp c₀ facts₀ n set'
  pullAll : ∀ {set : Sockets} {after : UdpSockets} {tick : U64}
    {history : ColdWildcardEgressHistory},
    sockets.udp.UdpSockets.pull_all udp set.udp tick = ok after →
    history.At udp c₀ facts₀ n set →
    history.Reaches udp c₀ facts₀ n { set with udp := after }

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The actual scheduler round performs a transport turn if a transport can
proceed, and appends a UDP pull only after a sent lower frame, continuing
drain, and native TCP-first selection. -/
theorem coldWildcardMany_egress_round_of_native_calls
    (laws : ColdWildcardEgressNativeLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {start : State} {before : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok result)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    match result with
    | .next next _ => history.Reaches udp c₀ facts₀ n next.sockets
    | .stop finish _ _ => history.Reaches udp c₀ facts₀ n finish.sockets := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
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
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, marked1⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have afterTurn := laws.turn turned initial
    cases went with
    | Sent | Nothing | Full =>
      cases Library.ok_inj run
      exact afterTurn
    | Retry =>
      obtain ⟨⟨lower, stack2, dev2⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases lower with
      | Retry | Nothing | Full =>
        cases Library.ok_inj run
        exact afterTurn
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          cases Library.ok_inj run
          exact afterTurn
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            cases Library.ok_inj run
            exact afterTurn
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨after, pulled, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            obtain ⟨middle, turnEvents, atMiddle, turnEq⟩ := afterTurn
            obtain ⟨finish, pullEvents, atFinish, pullEq⟩ := laws.pullAll pulled atMiddle
            refine ⟨finish, turnEvents.append pullEvents, atFinish, ?_⟩
            rw [pullEq, turnEq, ColdWildcardEgressEvents.append_assoc]
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    exact ColdWildcardEgressHistory.reaches_self initial

/-- The actual resumed pre-pull carries no UDP updates when the native turn
selector returns false, and records just the successful pull when it is true. -/
theorem coldWildcardMany_pull_after_retry_of_native_calls
    (laws : ColdWildcardEgressNativeLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n)
    {start : State} {ready : Sockets} (run : pullAfterRetry udp start = ok ready)
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n start.sockets) :
    history.Reaches udp c₀ facts₀ n ready := by
  unfold pullAfterRetry at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ColdWildcardEgressHistory.reaches_self initial
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, pulled, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact laws.pullAll pulled initial

/-- The two native call laws supply all actual egress iteration steps. -/
theorem ColdWildcardEgressNativeLaws.toStepLaws
    (laws : ColdWildcardEgressNativeLaws (R := R) (MB := MB) driver now tcp udp isIp c₀ facts₀ n) :
    ColdWildcardEgressStepLaws (R := R) (MB := MB) driver now tcp udp isIp udpEmpty c₀ facts₀ n where
  round := by
    intro idle start before result history run initial
    cases result <;> exact coldWildcardMany_egress_round_of_native_calls laws run initial
  retryPull := by
    intro start ready history run initial
    exact coldWildcardMany_pull_after_retry_of_native_calls laws run initial

#print axioms coldWildcardMany_egress_round_of_native_calls
#print axioms coldWildcardMany_pull_after_retry_of_native_calls
#print axioms ColdWildcardEgressNativeLaws.toStepLaws

end StackGlue.Poll
