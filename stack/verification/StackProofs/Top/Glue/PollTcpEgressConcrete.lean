import StackProofs.Top.Glue.PollTcpEgressConcreteSteps
import StackProofs.Top.Glue.PollTcpEgressConcreteCache
import StackProofs.Top.Glue.PollTcpEgressSpec

/-! Full API-polymorphic `TcpEgressTurnSpec` and `EgressHistorySpec.turn`
assembly for the concrete native TCP egress lane. Combines the active-step
dispatchers of `PollTcpEgressConcreteSteps` with the exact lower-quiet and
`PrefixSockets`/`LiveEgressPoint` cache preservation theorems of
`PollTcpEgressConcreteCache`, feeding directly into
`PollTcpEgressSpec.egress_turn_of_tcp_and_udp`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets (Frame)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

private abbrev StepExactInv (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (inv : Point → Prop) : Prop :=
  ∀ {before : Point} {after : State} {went : iface.Went}
    {control : Control} {joined : Layers} {ops : List (FrameOp D)},
    inv before → went ≠ .Nothing →
    TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went ops
      after.ifaceState after.dev after.sockets control joined →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets = ok (went, after.toTuple) →
    inv ⟨after, control, joined⟩

private abbrev StepAfterIdleInv (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (inv : Point → Prop) : Prop :=
  ∀ {pre post : Point} {after : State} {went : iface.Went}
    {control : Control} {joined : Layers} {ops : List (FrameOp D)},
    inv pre → inv post → went ≠ .Nothing →
    TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
      pre.concrete.sockets pre.control pre.joined went ops
      after.ifaceState after.dev after.sockets control joined →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp post.concrete.ifaceState now
      post.concrete.dev post.concrete.sockets = ok (went, after.toTuple) →
    inv ⟨after, control, joined⟩

private abbrev StepFallbackInv (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (inv : Point → Prop) : Prop :=
  ∀ {before readyPt : Point} {nativeStart after : State} {went : iface.Went}
    {control : Control} {joined : Layers} {ops : List (FrameOp D)},
    inv before → inv readyPt →
    readyPt.concrete.ifaceState = nativeStart.ifaceState →
    readyPt.concrete.dev = nativeStart.dev →
    readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp →
    went ≠ .Nothing →
    TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went ops
      after.ifaceState after.dev after.sockets control joined →
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, after.toTuple) →
    inv ⟨after, control, joined⟩

private abbrev QuietPairInv (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (inv outInv : Point → Prop) : Prop :=
  ∀ (pre readyPt : Point) (idleTcp : fictionet_layer_tcp.Tcp TM B G C O)
    (idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
    (networkPending' : layer.Pending (Frame U32)) (joined : Layers),
    inv pre → inv readyPt →
    (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
      readyPt.concrete.sockets.tcp.host readyPt.concrete.ifaceState.stack.last_now = ok (none, idleTcp) →
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      pre.concrete.sockets.udp.udp readyPt.concrete.ifaceState.stack.last_now = ok (none, idleUdp) →
    let nextSockets : Sockets :=
      { readyPt.concrete.sockets with
        tcp := { readyPt.concrete.sockets.tcp with host := idleTcp },
        udp := { readyPt.concrete.sockets.udp with udp := idleUdp } }
    let nextControl : Control :=
      { pre.control with networkPending := networkPending', transportPending := .Nothing }
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      readyPt.concrete.ifaceState nextSockets nextControl joined →
    outInv ⟨{ readyPt.concrete with sockets := nextSockets }, nextControl, joined⟩

/-- Narrow invariant-transfer hooks on top of `TcpStepSpecs` to build a full
API-polymorphic `TcpEgressTurnSpec`. -/
structure TcpEgressConcreteInvHooks
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool)
    {tcpLogsTy tcpHistTy ipLogsTy ipHistTy linkLogsTy linkHistTy : Type}
    (tcpRel : fictionet_layer_tcp.Tcp TM B G C O → tcpLogsTy → tcpHistTy → Prop)
    (ipRel : StackDriven.IpState R MB → ipLogsTy → ipHistTy → Prop)
    (linkRel : StackDriven.LinkState → linkLogsTy → linkHistTy → Prop)
    (inv : Point → Prop) : Prop where
  invRelated : ∀ pt : Point, inv pt →
    RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined
  liveAt : ∀ pt : Point, inv pt → TcpStepLiveAt driver now isIp tcpRel ipRel linkRel pt.concrete
  settled : ∀ pt : Point, inv pt → LowerQuietSettled pt.concrete.ifaceState.stack
  invStepExact : StepExactInv driver now tcp udp isIp inv
  invStepAfterIdle : StepAfterIdleInv driver now tcp udp isIp inv
  invStepFallback : StepFallbackInv driver now tcp udp isIp inv
  wakeInv : LiveTcpWakeInv tcp inv
  doneInv : LiveTcpDoneInv tcp inv
  invQuietPair : QuietPairInv tcp udp inv inv

/-- Specialized hook bundle when the loop invariant is `LiveEgressPoint ∧ Extra`.
Automatically discharges `RelatedByRows` and `PrefixSockets` in `wakeInv`,
`doneInv`, and `invQuietPair`, leaving only `Extra` transfer and `udp.count`
constancy. -/
structure TcpEgressLiveExtraHooks
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool)
    {tcpLogsTy tcpHistTy ipLogsTy ipHistTy linkLogsTy linkHistTy : Type}
    (tcpRel : fictionet_layer_tcp.Tcp TM B G C O → tcpLogsTy → tcpHistTy → Prop)
    (ipRel : StackDriven.IpState R MB → ipLogsTy → ipHistTy → Prop)
    (linkRel : StackDriven.LinkState → linkLogsTy → linkHistTy → Prop)
    (Extra : Point → Prop) : Prop where
  udpRowsLaw :
    RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
  liveAt : ∀ pt : Point, LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt → Extra pt →
    TcpStepLiveAt driver now isIp tcpRel ipRel linkRel pt.concrete
  settled : ∀ pt : Point, LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt → Extra pt →
    LowerQuietSettled pt.concrete.ifaceState.stack
  sameUdpCount : ∀ pt₁ pt₂ : Point, Extra pt₁ → Extra pt₂ →
    pt₂.concrete.sockets.udp.count = pt₁.concrete.sockets.udp.count
  wakeReady : ∀ (pt : Point) (wake : U64),
    LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt → Extra pt →
    fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst
      pt.concrete.sockets.tcp.host = ok wake → wake ≠ 0#u64 →
    pt.concrete.sockets.tcp.host.prepared = .Nothing ∧
    pt.concrete.sockets.tcp.host.clock ≤ pt.concrete.ifaceState.stack.last_now ∧
    Extra { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
      tcp := { pt.concrete.sockets.tcp with due_at := wake } } } }
  doneReady : ∀ (pt : Point) (active : Bool) (tcpDone : sockets.tcp.TcpSockets TM TE B G C O),
    LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt → Extra pt →
    sockets.tcp.TcpSockets.egress_done tcp pt.concrete.sockets.tcp active = ok tcpDone →
    ((active || pt.concrete.sockets.tcp.input) = false →
      pt.concrete.sockets.tcp.host.prepared = .Nothing ∧
      pt.concrete.sockets.tcp.host.clock ≤ pt.concrete.ifaceState.stack.last_now ∧
      pt.concrete.sockets.tcp.host.deferred_mask = 0#u8 ∧
      ∀ row,
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          pt.concrete.sockets.tcp.host.rows 0#usize = ok (some row) → row.owes = false) ∧
    Extra { pt with concrete := { pt.concrete with sockets := { pt.concrete.sockets with
      tcp := tcpDone } } }
  quietExtra : QuietPairInv tcp udp
    (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) Extra
  stepExact : StepExactInv driver now tcp udp isIp
    (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt)
  stepAfterIdle : StepAfterIdleInv driver now tcp udp isIp
    (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt)
  stepFallback : StepFallbackInv driver now tcp udp isIp
    (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt)

/-- Construct the full API-polymorphic `TcpEgressTurnSpec` from `TcpStepSpecs`
and `TcpEgressConcreteInvHooks`. -/
theorem tcpEgressTurnSpec_concrete
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (hooks : TcpEgressConcreteInvHooks driver now tcp udp isIp tcpRel ipRel linkRel inv) :
    TcpEgressTurnSpec driver now tcp udp isIp api initial inv where
  rowsLaw := specs.rowsLaw
  invRelated := hooks.invRelated
  stepTcpExact := fun before after went hInv hActive hTurnOrUdp returned => by
    obtain ⟨_, hQuiet⟩ := exactLowerQuiet_of_settled (hooks.settled before hInv)
    exact stepTcpExact_concrete specs (fun pt h => ⟨hooks.invRelated pt h, hooks.liveAt pt h⟩)
      hooks.invStepExact hInv hActive hTurnOrUdp hQuiet returned
  stepTcpFirstAfterIdle := fun pre post after went lower socketsEq ifaceEq tcpFirst hActive
      preInv postInv returned =>
    stepTcpFirstAfterIdle_concrete specs (fun pt h => ⟨hooks.invRelated pt h, hooks.liveAt pt h⟩)
      hooks.invStepAfterIdle lower socketsEq ifaceEq tcpFirst hActive preInv postInv returned
  stepTcpFallback := fun prep hActive beforeInv hReady returned =>
    stepTcpFallback_concrete specs (fun pt h => ⟨hooks.invRelated pt h, hooks.liveAt pt h⟩)
      hooks.invStepFallback prep hActive beforeInv hReady returned
  wakeInv := hooks.wakeInv
  doneInv := hooks.doneInv
  exactLowerQuiet := fun pt hInv => exactLowerQuiet_of_settled (hooks.settled pt hInv)
  invQuietPair := hooks.invQuietPair

/-- Construct `TcpEgressTurnSpec` on `LiveEgressPoint ∧ Extra`, discharging all
`RelatedByRows` and `PrefixSockets` obligations in `wakeInv`, `doneInv`, and
`invQuietPair` directly from `PollTcpEgressConcreteCache`. -/
theorem tcpEgressTurnSpec_live_concrete
    {isIp : Bool} {Q A : Type} {api : Api Layers Q A} {initial : Layers} {Extra : Point → Prop}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (hooks : TcpEgressLiveExtraHooks driver now tcp udp isIp tcpRel ipRel linkRel Extra) :
    TcpEgressTurnSpec driver now tcp udp isIp api initial
      (fun pt => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) pt ∧ Extra pt) :=
  tcpEgressTurnSpec_concrete specs
    { invRelated := fun _ h => h.1.1
      liveAt := fun pt h => hooks.liveAt pt h.1 h.2
      settled := fun pt h => hooks.settled pt h.1 h.2
      invStepExact := hooks.stepExact
      invStepAfterIdle := hooks.stepAfterIdle
      invStepFallback := hooks.stepFallback
      wakeInv := fun pt wake h fast nz => by
        obtain ⟨hRes, hClk, hExtra⟩ := hooks.wakeReady pt wake h.1 h.2 fast nz
        exact ⟨liveEgressPoint_wakeInv h.1 fast nz hRes hClk, hExtra⟩
      doneInv := fun pt active tcpDone h done => by
        obtain ⟨hQuiet, hExtra⟩ := hooks.doneReady pt active tcpDone h.1 h.2 done
        exact ⟨liveEgressPoint_doneInv h.1 done (fun hF => (hQuiet hF).1)
            (fun hF => (hQuiet hF).2.1) (fun hF => (hQuiet hF).2.2), hExtra⟩
      invQuietPair := fun pre readyPt idleTcp idleUdp netPend joined hPre hReady hTcp hUdp hRel =>
        ⟨liveEgressPoint_invQuietPair specs.rowsLaw hooks.udpRowsLaw hPre.1 hReady.1
            (hooks.sameUdpCount pre readyPt hPre.2 hReady.2) hTcp hUdp hRel,
          hooks.quietExtra pre readyPt idleTcp idleUdp netPend joined
            hPre hReady hTcp hUdp hRel⟩ }

/-- Direct drop-in `EgressHistorySpec.turn` builder combining concrete TCP
egress specs with `UdpActiveTurnHooks` and a localized `skippedUdpPrepare`
receipt via `PollTcpEgressSpec.egress_turn_of_tcp_and_udp`. -/
theorem egress_turn_concrete_of_udp_hooks
    {isIp udpEmpty tcpIdle : Bool} {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {inv : Point → Prop}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (hooks : TcpEgressConcreteInvHooks driver now tcp udp isIp tcpRel ipRel linkRel inv)
    (udpHooks : UdpActiveTurnHooks driver now tcp udp isIp udpEmpty tcpIdle api initial inv)
    {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went}
    (skippedUdpPrepare : waits = false →
      (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
        ok (none, ready.sockets.udp.udp))
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after :=
  egress_turn_of_tcp_and_udp (tcpEgressTurnSpec_concrete specs hooks)
    skippedUdpPrepare udpHooks cursor eligibility active returned

#print axioms tcpEgressTurnSpec_concrete
#print axioms tcpEgressTurnSpec_live_concrete
#print axioms egress_turn_concrete_of_udp_hooks

end StackGlue.Poll
