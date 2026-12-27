import StackProofs.Top.Glue.PollHistoryAssemblyCore
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollUdpRetryClock

/-! Fold the matched sends in each finite transport turn. An idle terminal
prepare stays available to combine with the other transport. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

private abbrev MatchedTransportStep (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : Point) (went : iface.Went) (ops : List (FrameOp D)) (after : Point) : Prop :=
  TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
    before.concrete.sockets before.control before.joined went ops
    after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined

/-- The history consumed by one transport leg, with any outstanding
terminal prepare available to the scheduler. -/
inductive TransportLegHistory
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) (dev0 : D) :
    iface.Went → List (FrameOp D) → Point → Prop
  | reached {out : Point} {went : iface.Went} {ops : List (FrameOp D)}
      (notRetry : went ≠ .Retry) (reached : PollReach tcp udp api initial out.joined)
      (tx : TxDeviceTrace driver now dev0 ops out.concrete.dev) :
      TransportLegHistory driver now tcp udp api initial dev0 went ops out
  | idle {before out : Point} {ops : List (FrameOp D)}
      (reached : PollReach tcp udp api initial before.joined)
      (tx : TxDeviceTrace driver now dev0 ops out.concrete.dev)
      (step : MatchedTransportStep driver now tcp udp before .Nothing [] out) :
      TransportLegHistory driver now tcp udp api initial dev0 .Nothing ops out
  | retry {before out : Point} {ops : List (FrameOp D)}
      (reached : PollReach tcp udp api initial before.joined)
      (tx : TxDeviceTrace driver now dev0 ops out.concrete.dev)
      (handoff : RetryHandoff driver now tcp udp api initial before out) :
      TransportLegHistory driver now tcp udp api initial dev0 .Retry ops out

private theorem TransportLegHistory.of_stop
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {s s' : iface.InterfaceOf R MB} {dev dev' dev0 : D} {set set' : Sockets}
    {control control' : Control} {joined joined' : Layers}
    {ops : List (FrameOp D)} {went : iface.Went}
    (reached : PollReach tcp udp api initial joined)
    (tx : TxDeviceTrace driver now dev0 ops dev)
    (notSent : went ≠ .Sent)
    (step : TurnStepJoinedByRows driver tcp udp now s dev set control joined went []
      s' dev' set' control' joined')
    (clock : went = .Retry → s'.stack.last_now = s.stack.last_now) :
    TransportLegHistory driver now tcp udp api initial dev0 went ops ⟨⟨s', dev', set'⟩, control', joined'⟩ := by
  let before : Point := ⟨⟨s, dev, set⟩, control, joined⟩
  let out : Point := ⟨⟨s', dev', set'⟩, control', joined'⟩
  have matched : MatchedTransportStep driver now tcp udp before went [] out := step
  have txOut := tx.append (turn_step_tx_trace step)
  rw [List.append_nil] at txOut
  cases went with
  | Sent => exact (notSent rfl).elim
  | Full =>
    exact .reached (fun h => by cases h)
      (turn_transmit_reaches (before := before) (after := out) reached matched (Or.inr rfl)).1 txOut
  | Nothing => exact .idle reached txOut matched
  | Retry =>
    exact .retry reached txOut (retryHandoff_of_turnStepJoined (preRetry := before) (mid := out) matched (clock rfl))

private theorem transport_sent_reaches
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {control control' : Control} {joined joined' : Layers} {op : FrameOp D}
    (reached : PollReach tcp udp api initial joined)
    (step : TurnStepJoinedByRows driver tcp udp now s dev set control joined .Sent [op]
      s' dev' set' control' joined') :
    PollReach tcp udp api initial joined' ∧ TxDeviceTrace driver now dev [op] dev' :=
  turn_transmit_reaches (before := ⟨⟨s, dev, set⟩, control, joined⟩)
    (after := ⟨⟨s', dev', set'⟩, control', joined'⟩) reached step (Or.inl rfl)

/-- Fold the row-related TCP leg by consuming each actual send in order.
The cached wake exit already consumed its last send, while an executed
idle or retry prepare keeps the earlier reachable state available. -/
theorem tcp_transport_trace_history
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before out : Point} {dev0 : D} {ops : List (FrameOp D)} {went : iface.Went}
    {isIp udpMay sent sentOut : Bool}
    (trace : TcpTurnTraceByRows isIp driver tcp udp now udpMay
      before.concrete.ifaceState before.concrete.dev before.concrete.sockets
      before.control before.joined sent out.concrete.ifaceState out.concrete.dev
      out.concrete.sockets out.control out.joined sentOut went ops) :
    ∀ {txPrefix : List (FrameOp D)},
      PollReach tcp udp api initial before.joined →
      TxDeviceTrace driver now dev0 txPrefix before.concrete.dev →
      TransportLegHistory driver now tcp udp api initial dev0 went (txPrefix ++ ops) out := by
  rcases before with ⟨⟨s, dev, sockets⟩, control, joined⟩
  rcases out with ⟨⟨s', dev', sockets'⟩, control', joined'⟩
  dsimp only at trace ⊢
  induction trace with
  | stop notSent step witness =>
    intro txPrefix reached tx
    simpa only [List.append_nil] using
      (TransportLegHistory.of_stop reached tx notSent witness
        (fun _ => (tcp_step_keeps_udp isIp driver tcp udp step).2))
  | sentIdle _ witness _ _ _ =>
    intro txPrefix reached tx
    obtain ⟨reached', sentTx⟩ := transport_sent_reaches reached witness
    exact .reached (fun h => by cases h) reached' (tx.append sentTx)
  | sentYieldWake _ witness _ _ _ _ | sentYield _ witness _ _ =>
    intro txPrefix reached tx
    obtain ⟨reached', sentTx⟩ := transport_sent_reaches reached witness
    exact .reached (fun h => by cases h) reached' (tx.append sentTx)
  | sentMoreWake _ witness _ _ _ _ _ ih | sentMore _ witness _ _ _ ih =>
    intro txPrefix reached tx
    obtain ⟨reached', sentTx⟩ := transport_sent_reaches reached witness
    simpa only [List.append_assoc, List.singleton_append] using ih reached' (tx.append sentTx)

/-- Fold the row-related UDP leg. A native retry preserves the poll
clock, so the next lower call consumes that same joined prepare. -/
theorem udp_transport_trace_history
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before out : Point} {dev0 : D} {ops : List (FrameOp D)} {went : iface.Went}
    {isIp tcpDue sent sentOut : Bool}
    (trace : UdpTurnTraceByRows isIp driver tcp udp now tcpDue
      before.concrete.ifaceState before.concrete.dev before.concrete.sockets
      before.control before.joined sent out.concrete.ifaceState out.concrete.dev
      out.concrete.sockets out.control out.joined sentOut went ops) :
    ∀ {txPrefix : List (FrameOp D)},
      PollReach tcp udp api initial before.joined →
      TxDeviceTrace driver now dev0 txPrefix before.concrete.dev →
      TransportLegHistory driver now tcp udp api initial dev0 went (txPrefix ++ ops) out := by
  rcases before with ⟨⟨s, dev, sockets⟩, control, joined⟩
  rcases out with ⟨⟨s', dev', sockets'⟩, control', joined'⟩
  dsimp only at trace ⊢
  induction trace with
  | stop notSent step witness =>
    intro txPrefix reached tx
    simpa only [List.append_nil] using
      (TransportLegHistory.of_stop reached tx notSent witness
        (fun retry => udp_step_retry_keeps_clock (by simpa only [retry] using step)))
  | sentYield _ witness _ =>
    intro txPrefix reached tx
    obtain ⟨reached', sentTx⟩ := transport_sent_reaches reached witness
    exact .reached (fun h => by cases h) reached' (tx.append sentTx)
  | sentMore _ witness _ _ ih =>
    intro txPrefix reached tx
    obtain ⟨reached', sentTx⟩ := transport_sent_reaches reached witness
    simpa only [List.append_assoc, List.singleton_append] using ih reached' (tx.append sentTx)

#print axioms tcp_transport_trace_history
#print axioms udp_transport_trace_history

end StackGlue.Poll
