import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundReceipt

/-! # The native egress round and the pull before a resume, while cold wildcards wait

Both theorems start from the literal native call, the whole-stack condition at
the state it was called on, and the resolving history at its sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The whole-stack condition across each native call of a scheduler round. The
turn gives its own path. `pull` may use the history at the sockets the pull was
called on. What the pull does to that history is proved, not assumed. -/
structure ColdWildcardResolvingGuardedNativeLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  clock : ∀ {start : State} {tick : U64},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    ready start →
    ready { start with sockets := { start.sockets with tcp := { start.sockets.tcp with now := tick } } }
  lowerStep : ∀ {base : iface.InterfaceOf R MB} {before after : Stack R MB}
    {dev dev' : D} {set : Sockets} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, after, dev') →
    ready ⟨{ base with stack := before }, dev, set⟩ →
    ready ⟨{ base with stack := after }, dev', set⟩
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    ready start → ready (start.withIp ip)
  turn : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    {history : ColdWildcardResolvingHistory},
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked) →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    ∃ final, ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history
      ⟨s', dev', set'⟩ final
  pull : ∀ {start : State} {after : UdpSockets} {tick : U64} {history : ColdWildcardResolvingHistory} {handed : Bool},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after) →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    ready { start with sockets := { start.sockets with udp := after } }
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

theorem ColdWildcardResolvingGuardedNativeLaws.lowerDrain
    (laws : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    {before after : Stack R MB} {dev dev' : D} {changed continues finalChanged : Bool}
    (run : LowerDrain driver now before dev changed after dev' continues finalChanged)
    {base : iface.InterfaceOf R MB} {set : Sockets}
    (initial : ready ⟨{ base with stack := before }, dev, set⟩) :
    GuardedLowerDrain driver now ready base set before dev changed after dev' continues finalChanged := by
  induction run with
  | idle step => exact .idle step (laws.lowerStep step initial)
  | retry step => exact .retry step (laws.lowerStep step initial)
  | blocked step => exact .blocked step (laws.lowerStep step initial)
  | sent step _ ih => exact .sent step (laws.lowerStep step initial) (ih (laws.lowerStep step initial))

/-- UDP's native pull, with its reads. -/
theorem coldWildcardResolving_guarded_reports
    (laws : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {set : Sockets} (run : udpPulled udp start = ok set)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ final reports, ColdWildcardResolvingGuardedReports udp c₀ facts₀ n ready start history set final reports := by
  obtain ⟨tick, handed, after, clock, pulled, rfl⟩ := udpPulled_ran run
  obtain rfl := Library.ok_inj clock
  obtain ⟨final, reads, last, frame, done, at_⟩ :=
    coldWildcardResolving_egress_pull_all storage sendFacts pulled initial
  exact ⟨_, _, .taken clock pulled frame done (laws.pull clock pulled startReady initial) at_⟩

/-- The native `pullAfterRetry`, with the reads of the pull it made, or the same
sockets when it made none. -/
theorem coldWildcardResolving_guarded_pull_after_retry
    (laws : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {set : Sockets} (run : pullAfterRetry udp start = ok set)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ final reports, ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready start history set final reports := by
  obtain ⟨goes, rfl⟩ | ⟨goes, run⟩ := pullAfterRetry_pulled run
  · exact ⟨_, _, .skipped goes startReady initial⟩
  · obtain ⟨_, _, taken⟩ := coldWildcardResolving_guarded_reports laws storage sendFacts run startReady initial
    exact ⟨_, _, .pulled goes taken⟩

/-- The native `egress_round`, from the state it was called on to the result it
returned. -/
theorem coldWildcardResolving_guarded_egress_round
    (laws : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {start : State} {before : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok result)
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ final reports, ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready
      start before history result final reports := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, readClock, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj readClock
  obtain ⟨due, dueRead, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have asked : udpState = start.sockets.udp ∧ EgressRoundAsked tcp udp udpEmpty tcpIdle start due waits := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting
      exact ⟨waiting.1.symm, dueRead, by simp [waiting.2]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting
      obtain ⟨_, read, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      obtain ⟨rfl, rfl⟩ := waiting
      exact ⟨rfl, dueRead, read⟩
  obtain ⟨rfl, asked⟩ := asked
  have clockReady : ready start.clocked := laws.clock rfl startReady
  have clockAt : history.At udp c₀ facts₀ n start.clocked.sockets := initial.of_udp_eq rfl
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, marked1⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨middle, path⟩ := laws.turn (start := start.clocked) turned clockReady clockAt
    have turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready start
        before history went ⟨iface1, dev1, sockets1⟩ marked1 middle := ⟨⟨due, waits, asked, active, turned⟩, path⟩
    cases went with
    | Sent => cases Library.ok_inj run; exact ⟨_, _, .sent turn⟩
    | Nothing =>
      obtain ⟨_, goes, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨_, _, .ended (out := ⟨iface1, dev1, sockets1⟩) turn asked goes⟩
    | Full => cases Library.ok_inj run; exact ⟨_, _, .full turn⟩
    | Retry =>
      obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have lowerReady := laws.lowerStep (base := iface1) lowerRun path.reached.1
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj run
        exact ⟨_, _, .lowerEnded turn (by simp) (by simp) lowerRun lowerReady⟩
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        obtain ⟨final, reports, pull⟩ := coldWildcardResolving_guarded_pull_after_retry laws storage sendFacts
          pulled lowerReady path.reached.2.1
        exact ⟨_, _, .lowerFull turn lowerRun lowerReady pull⟩
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, drained, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have native := lower_drain_to_run drained
        have frame : { iface1 with stack := iface3.stack } = iface3 := by
          have same := Library.ok_inj ((lower_drain_of_run native).symm.trans drained)
          exact congrArg (fun r => r.2.1) same
        have drain := laws.lowerDrain native lowerReady
        have drainReady := drain.run.2
        obtain ⟨set, pulled, run⟩ := Library.bind_ok_inv run
        have pulled : pullAfterRetry udp ⟨{ iface1 with stack := iface3.stack }, dev3, sockets1⟩ = ok set := by
          rw [frame]; exact pulled
        obtain ⟨final, reports, pull⟩ := coldWildcardResolving_guarded_pull_after_retry laws storage sendFacts
          pulled drainReady path.reached.2.1
        cases continues with
        | false =>
          cases Library.ok_inj run
          have round := ColdWildcardResolvingGuardedRound.drainFull turn lowerRun lowerReady drain drainReady pull
          dsimp only at round
          rw [frame] at round
          exact ⟨_, _, round⟩
        | true =>
          cases Library.ok_inj run
          have round := ColdWildcardResolvingGuardedRound.drained turn lowerRun lowerReady drain pull
          dsimp only at round
          rw [frame] at round
          exact ⟨_, _, round⟩
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at active
    obtain ⟨rfl, rfl⟩ := active
    exact ⟨_, _, .idle asked clockReady clockAt⟩

#print axioms ColdWildcardResolvingGuardedNativeLaws.lowerDrain
#print axioms coldWildcardResolving_guarded_reports
#print axioms coldWildcardResolving_guarded_pull_after_retry
#print axioms coldWildcardResolving_guarded_egress_round

end StackGlue.Poll
