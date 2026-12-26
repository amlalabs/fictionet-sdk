import StackProofs.Top.Glue.PollEgressPhase
import Library
import LayerJoin.ChainIngress
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Top.Glue.PollRankLower

/-! Parametric per-step history receipts for ordered poll egress assembly:
lower drains, unconsumed lower-idle cursors, retry handoffs,
and transport turns abstracted over the state relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- An idle lower call reads only `stack`, `dev`, and `joined.lower`, so updating
both endpoints' socket sets and upper transport pair preserves `LowerCall.idle`. -/
theorem LowerCall.idle_mapUpper
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : Point}
    (call : LowerCall driver now tcp udp before .Nothing none after)
    (sockets : Sockets)
    (upper : TransportPair TM UM B G C O U P Rows Addr) :
    LowerCall driver now tcp udp
      ⟨{ before.concrete with sockets }, before.control, { before.joined with upper }⟩
      .Nothing none
      ⟨{ after.concrete with sockets }, after.control, { after.joined with upper }⟩ := by
  cases call with
  | idle step prepared _ pending device =>
    exact .idle step prepared rfl pending device

/-- Outcome of lifting a `LowerDrain` into joined `PollReach` plus ordered
`TxDeviceTrace`: either blocked (fully consumed into `PollReach`) or idle
(all sent frames folded into `PollReach` with the final `LowerCall.idle`
retained for the next transport or quiet step). -/
inductive LowerDrainHistory
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (dev0 : D) :
    Bool → State → Prop
  | blocked {final : Point} {ops : List (FrameOp D)}
      (reach : PollReach tcp udp api initial final.joined)
      (tx : TxDeviceTrace driver now dev0 ops final.concrete.dev)
      (live : inv final) :
      LowerDrainHistory driver now tcp udp api initial inv dev0 false final.concrete
  | idle {pre post : Point} {ops : List (FrameOp D)}
      (reach : PollReach tcp udp api initial pre.joined)
      (tx : TxDeviceTrace driver now dev0 ops post.concrete.dev)
      (lower : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post)
      (socketsEq : post.concrete.sockets = pre.concrete.sockets)
      (ifaceEq : post.concrete.ifaceState =
        { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
      (livePre : inv pre) (livePost : inv post) :
      LowerDrainHistory driver now tcp udp api initial inv dev0 true post.concrete

/-- Fold a finite `LowerDrain` through a live per-step `LowerCall` matcher into
joined `PollReach` and ordered `TxDeviceTrace`. Every emitted frame and denied
transmit comes directly from the matched `LowerCall` receipts. -/
theorem lower_drain_reaches_and_tx
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    (inv : Point → Prop)
    (matchStep : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      inv point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let concrete := { point.concrete with
          ifaceState := { point.concrete.ifaceState with stack }, dev }
        let next : Point := ⟨concrete, control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧ inv next)
    {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) :
    ∀ (point : Point) {dev0 : D} {ops : List (FrameOp D)},
      point.concrete.ifaceState.stack = s → point.concrete.dev = dev →
      PollReach tcp udp api initial point.joined →
      TxDeviceTrace driver now dev0 ops point.concrete.dev →
      inv point →
      LowerDrainHistory driver now tcp udp api initial inv dev0 continues
        { point.concrete with ifaceState := { point.concrete.ifaceState with stack := out }, dev := outDev } := by
  induction run with
  | @idle s next dev nextDev changed step =>
    intro point dev0 ops hStack hDev hReach hTx hInv
    obtain ⟨control, joined, output, call, kept⟩ :=
      matchStep point .Nothing next nextDev hInv (by simpa only [hStack, hDev] using step)
    cases call with
    | idle lstep lprep lupper lpending ldev =>
      dsimp only at ldev
      have hTx' : TxDeviceTrace driver now dev0 ops nextDev := ldev.symm ▸ hTx
      exact .idle hReach hTx' (.idle lstep lprep lupper lpending ldev) rfl rfl hInv kept
  | blocked step =>
    intro point dev0 ops hStack hDev hReach hTx hInv
    obtain ⟨control, joined, output, call, kept⟩ :=
      matchStep point .Full _ _ hInv (by simpa only [hStack, hDev] using step)
    have hReach' := lower_transmit_reaches hReach call (fun h => by cases h)
    obtain ⟨stepOps, stepTx, _⟩ := lower_call_tx_trace call
    exact .blocked hReach' (hTx.append stepTx) kept
  | retry step =>
    exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | @sent s mid out dev midDev outDev before continued marked step rest ih =>
    intro point dev0 ops hStack hDev hReach hTx hInv
    obtain ⟨control, joined, output, call, kept⟩ :=
      matchStep point .Sent mid midDev hInv (by simpa only [hStack, hDev] using step)
    have hReachMid := lower_transmit_reaches hReach call (fun h => by cases h)
    obtain ⟨stepOps, stepTx, _⟩ := lower_call_tx_trace call
    let midPt : Point :=
      ⟨{ point.concrete with
         ifaceState := { point.concrete.ifaceState with stack := mid },
         dev := midDev },
       control, joined⟩
    exact ih midPt rfl rfl hReachMid (hTx.append stepTx) kept

/-- Fold an `Admission.Run` of non-idle lower calls (as produced by
`lower_drain_lift` on transmitted/denied prefixes) into `PollReach` and an
ordered `TxDeviceTrace` whose emitted frame bytes match `frames.flatMap Option.toList`. -/
theorem lower_run_transmits_reaches_and_tx
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {before after : Point} {calls : List iface.Went} {frames : List (Option (Slice U8))}
    (run : Admission.Run (LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst) before calls frames after)
    (allAttempted : ∀ w ∈ calls, w ≠ .Nothing)
    (hReach : PollReach tcp udp api initial before.joined) :
    ∃ ops,
      PollReach tcp udp api initial after.joined ∧
      TxDeviceTrace driver now before.concrete.dev ops after.concrete.dev ∧
      ops.map FrameOp.bytes = frames.flatMap Option.toList := by
  induction run with
  | nil =>
    exact ⟨[], hReach, .nil _, rfl⟩
  | @cons a b c w ws f fs step rest ih =>
    have hw : w ≠ .Nothing := allAttempted w (List.mem_cons_self ..)
    have hReachB := lower_transmit_reaches hReach step hw
    obtain ⟨ops1, tx1, bytes1⟩ := lower_call_tx_trace step
    obtain ⟨ops2, hReachC, tx2, bytes2⟩ :=
      ih (fun x hx => allAttempted x (List.mem_cons_of_mem _ hx)) hReachB
    exact ⟨ops1 ++ ops2, hReachC, tx1.append tx2,
      by simp only [List.map_append, bytes1, bytes2, List.flatMap_cons]⟩

/-- Position between rounds of `UntilRun (egressRound ...)`: either a settled
joined point (`exact`), or a native state right after an unconsumed
`LowerCall.idle` whose lower-only prepare awaits the next transport or quiet step. -/
inductive EgressCursor
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (dev0 : D) : State → Prop
  | exact {pt : Point} {ops : List (FrameOp D)}
      (reach : PollReach tcp udp api initial pt.joined)
      (tx : TxDeviceTrace driver now dev0 ops pt.concrete.dev)
      (live : inv pt) :
      EgressCursor driver now tcp udp api initial inv dev0 pt.concrete
  | afterLowerIdle {pre post : Point} {ops : List (FrameOp D)}
      (reach : PollReach tcp udp api initial pre.joined)
      (tx : TxDeviceTrace driver now dev0 ops post.concrete.dev)
      (lower : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post)
      (socketsEq : post.concrete.sockets = pre.concrete.sockets)
      (ifaceEq : post.concrete.ifaceState =
        { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
      (livePre : inv pre) (livePost : inv post) :
      EgressCursor driver now tcp udp api initial inv dev0 post.concrete

theorem EgressCursor.mapInvariant
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv nextInv : Point → Prop} {dev0 : D} {state : State}
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 state)
    (keep : ∀ p, inv p → nextInv p) :
    EgressCursor driver now tcp udp api initial nextInv dev0 state := by
  cases cursor with
  | exact reach trace live => exact .exact reach trace (keep _ live)
  | afterLowerIdle reach trace lower sockets same pre post =>
    exact .afterLowerIdle reach trace lower sockets same (keep _ pre) (keep _ post)

/-- Handoff from a transport `.Retry` into the first native `lower_step`.
Extends reach and the device trace with the matching bytes and loan return. -/
def RetryHandoff
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers)
    (preRetry mid : Point) : Prop :=
  ∀ {went : iface.Went} {frame : Option (Slice U8)} {after : Point},
    PollReach tcp udp api initial preRetry.joined →
    LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst mid went frame after →
    ∃ ops,
      PollReach tcp udp api initial after.joined ∧
      TxDeviceTrace driver now mid.concrete.dev ops after.concrete.dev ∧
      ops.map FrameOp.bytes = frame.toList

/-- Direct constructor of `RetryHandoff` from Codex's `TurnStepJoined.retry`
via `PollReach.retry_then_lower_transmit_reaches` and
`PollReach.retry_then_lower_idle_reaches`. -/
theorem retryHandoff_of_turnStepJoined
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {preRetry mid : Point}
    (retry : TurnStepJoinedByRows driver tcp udp now preRetry.concrete.ifaceState preRetry.concrete.dev
      preRetry.concrete.sockets preRetry.control preRetry.joined .Retry []
      mid.concrete.ifaceState mid.concrete.dev mid.concrete.sockets mid.control mid.joined)
    (clock : mid.concrete.ifaceState.stack.last_now = preRetry.concrete.ifaceState.stack.last_now) :
    RetryHandoff driver now tcp udp api initial preRetry mid := by
  intro went frame after hReach lower
  have hDevEq : mid.concrete.dev = preRetry.concrete.dev := by
    rcases preRetry with ⟨⟨_, _, _⟩, _, _⟩
    rcases mid with ⟨⟨_, _, _⟩, _, _⟩
    cases retry; rfl
  cases went with
  | Nothing =>
    cases lower with
    | idle lstep lprep lupper lpending ldev =>
      obtain ⟨hReach', hTx⟩ :=
        retry_then_lower_idle_reaches hReach retry clock (.idle lstep lprep lupper lpending ldev)
      exact ⟨[], hReach', hDevEq.symm ▸ hTx, rfl⟩
  | Sent =>
    obtain ⟨ops, hReach', hTx, hBytes⟩ :=
      retry_then_lower_transmit_reaches hReach retry clock lower (fun h => by cases h)
    exact ⟨ops, hReach', hDevEq.symm ▸ hTx, hBytes⟩
  | Full =>
    obtain ⟨ops, hReach', hTx, hBytes⟩ :=
      retry_then_lower_transmit_reaches hReach retry clock lower (fun h => by cases h)
    exact ⟨ops, hReach', hDevEq.symm ▸ hTx, hBytes⟩
  | Retry =>
    obtain ⟨ops, hReach', hTx, hBytes⟩ :=
      retry_then_lower_transmit_reaches hReach retry clock lower (fun h => by cases h)
    exact ⟨ops, hReach', hDevEq.symm ▸ hTx, hBytes⟩

/-- Outcome of a matched `InterfaceOf.turn` starting from an `EgressCursor`,
abstracting cleanly over exact `Related` vs observational `RelatedByRows`:
- `settled`: `.Sent`, `.Full`, or `.Nothing`, fully folded into `PollReach` and `TxDeviceTrace`.
- `retry`: `.Retry`, carrying `PollReach` up to `preRetry`, accumulated `TxDeviceTrace`
  up to `mid.concrete.dev`, and the `RetryHandoff` for the first `lower_step`. -/
inductive TurnHistoryOutcome
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (dev0 : D) :
    iface.Went → State → Prop
  | settled {went : iface.Went} {pt : Point} {ops : List (FrameOp D)}
      (notRetry : went ≠ .Retry)
      (reach : PollReach tcp udp api initial pt.joined)
      (tx : TxDeviceTrace driver now dev0 ops pt.concrete.dev)
      (live : inv pt) :
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 went pt.concrete
  | retry {preRetry mid : Point} {ops : List (FrameOp D)}
      (reach : PollReach tcp udp api initial preRetry.joined)
      (tx : TxDeviceTrace driver now dev0 ops mid.concrete.dev)
      (handoff : RetryHandoff driver now tcp udp api initial preRetry mid)
      (liveMid : inv mid) :
      TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Retry mid.concrete

/-- Read the reached point, device trace and live state of a successful send. -/
theorem TurnHistoryOutcome.mapInvariant
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv nextInv : Point → Prop} {dev0 : D} {went : iface.Went} {state : State}
    (outcome : TurnHistoryOutcome driver now tcp udp api initial inv dev0 went state)
    (keep : ∀ p, p.concrete = state → inv p → nextInv p) :
    TurnHistoryOutcome driver now tcp udp api initial nextInv dev0 went state := by
  cases outcome with
  | settled stopped reach tx live => exact .settled stopped reach tx (keep _ rfl live)
  | retry reach tx handoff live => exact .retry reach tx handoff (keep _ rfl live)

theorem TurnHistoryOutcome.sent_parts
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {after : State}
    (outcome : TurnHistoryOutcome driver now tcp udp api initial inv dev0 .Sent after) :
    ∃ control joined ops, PollReach tcp udp api initial joined ∧
      TxDeviceTrace driver now dev0 ops after.dev ∧ inv ⟨after, control, joined⟩ := by
  cases outcome with
  | @settled _ pt ops _ reached tx live => exact ⟨pt.control, pt.joined, ops, reached, tx, live⟩

/-- Continue from a settled outcome using the exact returned point. -/
theorem TurnHistoryOutcome.exactCursor
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {went : iface.Went} {after : State}
    (outcome : TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after)
    (notRetry : went ≠ .Retry) :
    EgressCursor driver now tcp udp api initial inv dev0 after := by
  cases outcome with
  | settled _ reach tx live => exact .exact reach tx live
  | retry => exact (notRetry rfl).elim

/-- Direct constructor of `TurnHistoryOutcome` for one `TurnStepJoined` that
either transmitted/denied (`.Sent`/`.Full`), retried (`.Retry`), or settled on a
full joined quiet prepare (`.Nothing` via `nothingJoined`). -/
theorem turnHistoryOutcome_of_turnStepJoined
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A} {initial : Layers}
    {inv : Point → Prop} {dev0 : D} {ops0 ops1 : List (FrameOp D)}
    {before after : Point} {went : iface.Went}
    (hReach : PollReach tcp udp api initial before.joined)
    (hTx0 : TxDeviceTrace driver now dev0 ops0 before.concrete.dev)
    (step : TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went ops1
      after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined)
    (clock : went = .Retry → after.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (notHalf : went = .Nothing → PollReach tcp udp api initial after.joined)
    (liveAfter : inv after) :
    TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after.concrete := by
  cases went with
  | Sent =>
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches hReach step (Or.inl rfl)
    exact .settled (fun h => by cases h) hReach' (hTx0.append hTx1) liveAfter
  | Full =>
    obtain ⟨hReach', hTx1⟩ := turn_transmit_reaches hReach step (Or.inr rfl)
    exact .settled (fun h => by cases h) hReach' (hTx0.append hTx1) liveAfter
  | Nothing =>
    have hTx1 := turn_step_tx_trace step
    exact .settled (fun h => by cases h) (notHalf rfl) (hTx0.append hTx1) liveAfter
  | Retry =>
    have hOps : ops1 = [] := by
      rcases before with ⟨⟨_, _, _⟩, _, _⟩
      rcases after with ⟨⟨_, _, _⟩, _, _⟩
      cases step; rfl
    subst hOps
    have hTx1 := turn_step_tx_trace step
    exact .retry hReach (hTx0.append hTx1) (retryHandoff_of_turnStepJoined step (clock rfl)) liveAfter

/-- The cached flags and the results of the eligibility checks in this round. -/
structure EgressEligibility
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ready : State) (udpEmpty tcpIdle due waits : Bool) : Prop where
  tcpClock : ready.sockets.tcp.now = ready.ifaceState.stack.last_now
  tcpDue : (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due tcp
    ready.sockets.tcp ready.ifaceState.stack.last_now) = ok due
  udpWaiting : (if udpEmpty then ok false
    else if core.option.Option.is_none ready.sockets.udp.udp.send_error
      then sockets.udp.UdpSockets.waiting udp ready.sockets.udp else ok false) = ok waits

/-- Parametric bundle of per-step history receipts for assembling `EgressLoopRun`
into one `PollReach` and one paired ordered `TxDeviceTrace`. Every step is
abstracted over `inv : Point → Prop` so callers can supply `RelatedByRows` +
live layer invariants without coupling to Lane 4 internals. -/
structure EgressHistorySpec
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    {Q A : Type} (api : Machines.Calls.Api Layers Q A) (initial : Layers)
    (inv : Point → Prop) (phase : Option (State → Prop) := none) : Prop where
  lowerStep : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
    inv point →
    iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev) →
    ∃ control joined output,
      let concrete := { point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧ inv next
  /-- When the device is full, IP ends its overdue reassemblies. -/
  lowerExpire : ∀ (point : Point) (ip : StackEffect.StackIp R MB), inv point →
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) point.concrete.ifaceState.stack.ip
      point.concrete.ifaceState.stack.last_now = ok ip →
    ∃ control joined, PollReach tcp udp api point.joined joined ∧
      inv ⟨point.concrete.withIp ip, control, joined⟩
  setTcpNow : ∀ (point : Point), inv point →
    inv { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
      tcp := { point.concrete.sockets.tcp with now := point.concrete.ifaceState.stack.last_now } } } }
  udpPullAll : ∀ (point : Point) (us' : sockets.udp.UdpSockets UM UE U P Rows Addr),
    inv point →
    ∀ {handed : Bool}, sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
      point.concrete.ifaceState.stack.last_now = ok (handed, us') →
    ∃ control' joined',
      PollReach tcp udp api point.joined joined' ∧
      inv ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := us' } },
        control', joined'⟩
  /-- When the device is full and TCP is due, the text TCP holds back starts to wait. -/
  textWaits : ∀ (point : Point) (host : fictionet_layer_tcp.Tcp TM B G C O), inv point →
    point.concrete.sockets.tcp.due_at ≤ point.concrete.ifaceState.stack.last_now →
    fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst point.concrete.sockets.tcp.host
      point.concrete.ifaceState.stack.last_now = ok host →
    ∃ control' joined',
      PollReach tcp udp api point.joined joined' ∧
      inv ⟨{ point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with host } } }, control', joined'⟩
  /-- When the device is full and TCP is due, TCP's timers run and the table is marked touched. -/
  runTimers : ∀ (point : Point) (host : fictionet_layer_tcp.Tcp TM B G C O), inv point →
    point.concrete.sockets.tcp.due_at ≤ point.concrete.ifaceState.stack.last_now →
    fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst point.concrete.sockets.tcp.host
      point.concrete.ifaceState.stack.last_now = ok host →
    ∃ control' joined',
      PollReach tcp udp api point.joined joined' ∧
      inv ⟨{ point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with host, touched := true } } }, control', joined'⟩
  udpPullAfterIdle : ∀ (pre post : Point) (us' : sockets.udp.UdpSockets UM UE U P Rows Addr),
    LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post →
    post.concrete.sockets = pre.concrete.sockets →
    inv pre → inv post →
    ∀ {handed : Bool}, sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok (handed, us') →
    ∃ pre' post',
      PollReach tcp udp api pre.joined pre'.joined ∧
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := us' } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := us' } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧
      inv pre' ∧ inv post'
  quietRound : ∀ {dev0 : D} {ready : State} {due waits : Bool},
    EgressCursor driver now tcp udp api initial inv dev0 ready →
    EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
    (due || waits) = false →
    ∃ pt ops,
      pt.concrete = ready ∧
      PollReach tcp udp api initial pt.joined ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧
      inv pt
  turn : ∀ {dev0 : D} {ready after : State}
      {due waits changed marked : Bool} {went : iface.Went},
    EgressCursor driver now tcp udp api initial inv dev0 ready →
    EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
    (due || waits) = true →
    iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
      (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
    withArrivalEvidence phase ready (TurnHistoryOutcome driver now tcp udp api initial inv dev0 went after)
  readyAfterSetTcpNow : ∀ (start : State), evidenceOk phase start →
    evidenceOk phase { start with sockets := { start.sockets with
      tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } } := by
    intros
    trivial
  readyAfterLowerDrain : ∀ (start : Point) {stack : Stack R MB} {dev : D} {before marked : Bool},
    inv start →
    LowerDrain driver now start.concrete.ifaceState.stack start.concrete.dev before stack dev true marked →
    evidenceOk phase { start.concrete with ifaceState := { start.concrete.ifaceState with stack }, dev } := by
    intros
    trivial
  readyAfterRound : ∀ {start out : State} {changed marked : Bool}, evidenceOk phase start →
    egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok (.next out marked) →
    evidenceOk phase out := by
    intros
    trivial

/-- An idle lower call always preserves `stack.last_now`. -/
theorem LowerCall.idle_keeps_last_now
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : Point}
    (call : LowerCall driver now tcp udp before .Nothing none after) :
    after.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now := by
  cases call with
  | idle step _ _ _ _ => exact (lower_step_keeps_last_now driver now step).1

/-- Helper: whenever `udpPullAll` updates only `joined.upper` (leaving `lower`
and `pending` unchanged) and `inv` frames over `(sockets.udp, joined.upper)`
across `LowerCall.idle`, `udpPullAfterIdle` follows automatically via
`LowerCall.idle_mapUpper`. -/
theorem udpPullAfterIdle_of_upperOnly
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Machines.Calls.Api Layers Q A}
    {inv : Point → Prop}
    (pullUpper : ∀ (point : Point) (us' : sockets.udp.UdpSockets UM UE U P Rows Addr),
      inv point →
      ∀ {handed : Bool}, sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
        point.concrete.ifaceState.stack.last_now = ok (handed, us') →
      ∃ upper',
        let next : Point := ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := us' } },
          point.control, { point.joined with upper := upper' }⟩
        PollReach tcp udp api point.joined next.joined ∧ inv next)
    (framePost : ∀ (pre post : Point) (us' : sockets.udp.UdpSockets UM UE U P Rows Addr)
      (upper' : TransportPair TM UM B G C O U P Rows Addr),
      inv pre → inv post →
      inv ⟨{ pre.concrete with sockets := { pre.concrete.sockets with udp := us' } },
        pre.control, { pre.joined with upper := upper' }⟩ →
      inv ⟨{ post.concrete with sockets := { post.concrete.sockets with udp := us' } },
        post.control, { post.joined with upper := upper' }⟩)
    (pre post : Point) (us' : sockets.udp.UdpSockets UM UE U P Rows Addr)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post)
    (hSock : post.concrete.sockets = pre.concrete.sockets)
    (hPre : inv pre) (hPost : inv post)
    {handed : Bool} (pulled : sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok (handed, us')) :
    ∃ pre' post',
      PollReach tcp udp api pre.joined pre'.joined ∧
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := us' } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := us' } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧
      inv pre' ∧ inv post' := by
  have hClk := LowerCall.idle_keeps_last_now idle
  rw [hSock, hClk] at pulled
  obtain ⟨upper', hReach, hPre'⟩ := pullUpper pre us' hPre pulled
  let pre' : Point :=
    ⟨{ pre.concrete with sockets := { pre.concrete.sockets with udp := us' } },
      pre.control, { pre.joined with upper := upper' }⟩
  let post' : Point :=
    ⟨{ post.concrete with sockets := { post.concrete.sockets with udp := us' } },
      post.control, { post.joined with upper := upper' }⟩
  have hIdle' : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre' .Nothing none post' := by
    have h := LowerCall.idle_mapUpper idle { pre.concrete.sockets with udp := us' } upper'
    simpa only [pre', post', hSock] using h
  have hPost' : inv post' := framePost pre post us' upper' hPre hPost hPre'
  exact ⟨pre', post', hReach, hIdle', rfl, rfl, by simp only [pre', post', hSock], hPre', hPost'⟩

#print axioms LowerCall.idle_mapUpper
#print axioms LowerCall.idle_keeps_last_now
#print axioms lower_drain_reaches_and_tx
#print axioms lower_run_transmits_reaches_and_tx
#print axioms retryHandoff_of_turnStepJoined
#print axioms turnHistoryOutcome_of_turnStepJoined
#print axioms udpPullAfterIdle_of_upperOnly

end StackGlue.Poll
