import StackProofs.Top.Glue.PollTcpEgressSpec
import StackProofs.Top.Glue.PollUdpActiveReplay

/-! Assemble UDP scheduler outcomes from a matched first step and the
exact continuation of a native burst. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Construct a scheduler receipt from the active matcher and the
reached quiet prepare. In either case the matched step carries the
actual native state on which the egress invariant must hold. -/
theorem UdpStepReplay.of_matches
    {Q A : Type} {api : Api Layers Q A} {inv : Point → Prop}
    {before : Point} {ready : State} {isIp due : Bool}
    (activeMatch : ∀ {after : State} {went : iface.Went}, went ≠ .Nothing →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
        ready.dev ready.sockets = ok (went, after.toTuple) →
      ∃ control joined ops,
        TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
          before.concrete.sockets before.control before.joined went ops
          after.ifaceState after.dev after.sockets control joined)
    (idleMatch : ∀ {after : State}, due = false →
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
        ready.dev ready.sockets = ok (.Nothing, after.toTuple) →
      ∃ control joined, PollReach tcp udp api before.joined joined ∧
        TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
          before.concrete.sockets before.control before.joined .Nothing []
          after.ifaceState after.dev after.sockets control joined)
    (keep : ∀ {after : State} {went : iface.Went} {ops : List (FrameOp D)} {control joined},
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined →
      inv ⟨after, control, joined⟩) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api inv isIp due before ready := by
  intro after went selected returned
  by_cases empty : went = .Nothing
  · subst went
    obtain ⟨control, joined, reached, matched⟩ := idleMatch (selected.resolve_left (fun f => f rfl))
      returned
    exact ⟨control, joined, [], matched, fun _ => reached, keep matched⟩
  · obtain ⟨control, joined, ops, matched⟩ := activeMatch empty returned
    exact ⟨control, joined, ops, matched, fun h => (empty h).elim, keep matched⟩

/-- A replayable first UDP step together with the history preceding it. -/
abbrev UdpTurnStart {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (isIp due : Bool) (dev0 : D) (ready : State) : Prop :=
  ∃ before ops,
    ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now ∧
    PollReach tcp udp api initial before.joined ∧
    TxDeviceTrace driver now dev0 ops before.concrete.dev ∧
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api inv isIp due before ready

/-- A selected UDP first step either begins at the current reachable
point or consumes the idle lower prepare recorded by the cursor. -/
theorem udp_turn_start_of_cursor
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {isIp due : Bool} {ready : State}
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (exactStep : ∀ (point : Point), point.concrete = ready → inv point →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp due point ready)
    (idleStep : ∀ {pre post : Point}, post.concrete = ready → inv pre → inv post →
      LowerCall driver now Tcp Udp pre .Nothing none post →
      post.concrete.sockets = pre.concrete.sockets →
      post.concrete.ifaceState = { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack } →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp due pre ready) :
    UdpTurnStart (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api initial inv isIp due dev0 ready := by
  cases cursor with
  | exact reach tx live =>
    exact ⟨_, _, rfl, reach, tx, exactStep _ rfl live⟩
  | @afterLowerIdle pre post ops reach tx idle socketsEq ifaceEq livePre livePost =>
    have clock := idle.idle_keeps_last_now
    have device : post.concrete.dev = pre.concrete.dev := by
      cases idle with
      | idle _ _ _ _ same => exact same
    exact ⟨_, _, clock, reach, device ▸ tx, idleStep rfl livePre livePost idle socketsEq ifaceEq⟩

/-- Feed all UDP scheduler branches into the combined turn builder.
The TCP fallback case starts from the exact handoff TCP returned. -/
theorem udp_active_turn_hooks_of_starts
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp udpEmpty tcpIdle : Bool}
    (continuation : ∀ pt : Point, inv pt →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp false pt pt.concrete)
    (start : ∀ {dev0 : D} {ready : State} {due : Bool},
      EgressCursor driver now tcp udp api initial inv dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due true →
      (ready.ifaceState.stack.turn = .Second ∨ due = false) →
      UdpTurnStart (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api initial inv isIp due dev0 ready)
    (fallback : ∀ {dev0 : D} {ready mid : State},
      EgressEligibility tcp udp ready udpEmpty tcpIdle true true →
      ready.ifaceState.stack.turn = .First →
      TcpFirstNothingFallback driver now tcp udp api initial inv dev0 ready mid →
      UdpTurnStart (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api initial inv isIp false dev0 mid) :
    UdpActiveTurnHooks driver now tcp udp isIp udpEmpty tcpIdle api initial inv where
  udpOnlyOnTcpTurn := by
    intro dev0 ready after changed marked went cursor eligible _ returned
    obtain ⟨_, _, clock, reach, tx, first⟩ := start cursor eligible (.inr rfl)
    exact udp_turn_outcome_with_first (fun pt _ => continuation pt)
      clock first (.inr rfl) reach tx returned
  udpFallbackAfterTcpNothing := by
    intro dev0 ready mid after changed marked went eligible turn handoff returned
    obtain ⟨_, _, clock, reach, tx, first⟩ := fallback eligible turn handoff
    exact udp_turn_outcome_with_first (fun pt _ => continuation pt)
      clock first (.inr rfl) reach tx returned
  udpFirstActiveOrOnly := by
    intro dev0 ready after due changed marked went cursor eligible turn selected returned
    obtain ⟨_, _, clock, reach, tx, first⟩ := start cursor eligible (.inl turn)
    exact udp_turn_outcome_with_first (fun pt noDue => by cases noDue; exact continuation pt)
      clock first selected reach tx returned

#print axioms UdpStepReplay.of_matches
#print axioms udp_turn_start_of_cursor
#print axioms udp_active_turn_hooks_of_starts

end StackGlue.Poll
