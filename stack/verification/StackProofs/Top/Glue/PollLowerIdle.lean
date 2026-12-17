import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollHistoryAssemblyCore
import StackProofs.Top.Glue.PollTxTrace

/-! Replay the actual lower-only prepare in an otherwise quiet round. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- Read back the reached lower state without running either transport's
prepare or changing the joined reservation. -/
theorem lower_idle_reaches {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {before after : Point}
    (reach : PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst api) initial before.joined)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst before .Nothing none after) :
    PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst api) initial after.joined := by
  cases idle with
  | idle _ prepared upper pending _ =>
    let tick := before.concrete.ifaceState.stack.last_now
    have written : { before.joined with lower := after.joined.lower } = after.joined := by
      cases hBefore : before.joined
      cases hAfter : after.joined
      simp only [hBefore, hAfter] at upper pending ⊢
      simp only [upper, pending]
    change (networkTakes R MB).LayerInst.prepare before.joined.lower tick =
      ok (none, after.joined.lower) at prepared
    refine Reach.call (now := tick) (q := .inr (.prepare tick)) (x := .inr true)
      reach ⟨after.joined.lower, prepared⟩ ?_
    exact (chainScheduleApi.call_idle prepared).trans
      (congrArg (fun state => ok ((Sum.inr true : Sum A Bool), state)) written)

/-- A reached transport writeback hands off to one actual lower call. -/
theorem retryHandoff_of_scheduled_lower {Q A Q' A' : Type}
    {base : Api Layers Q A} {api : Api Layers Q' A'}
    {initial : Layers} {mid : Point}
    (embed : ∀ {before after},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst base)
        before after → PollReach tcp udp api before after) :
    RetryHandoff driver now tcp udp api initial mid mid := by
  intro went frame after reached lower
  obtain ⟨ops, trace, bytes⟩ := lower_call_tx_trace lower
  refine ⟨ops, ?_, trace, bytes⟩
  by_cases idle : went = .Nothing
  · subst went
    cases lower with
    | idle step prepared upper pending unchanged =>
      exact reached.append (embed (lower_idle_reaches .start (.idle step prepared upper pending unchanged)))
  · exact lower_transmit_reaches reached lower idle

/-- Replay a lower-only quiet round in any API that embeds the schedule calls. -/
theorem egress_idle_cursor_exact_of_schedule {Q A Q' A' : Type}
    {base : Api Layers Q A} {api : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready : State}
    (embed : ∀ {before after},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst base)
        before after → PollReach tcp udp api before after)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready) :
    ∃ point ops, point.concrete = ready ∧
      PollReach tcp udp api initial point.joined ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧ inv point := by
  cases cursor with
  | exact reach tx live => exact ⟨_, _, rfl, reach, tx, live⟩
  | afterLowerIdle reach tx lower _ _ _ live =>
    exact ⟨_, _, rfl, reach.append (embed (lower_idle_reaches .start lower)), tx, live⟩

/-- The quiet continuation preserves the native device trace and the
exact live point even when a previously selected UDP socket was removed. -/
theorem egress_idle_cursor_exact {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready : State}
    (cursor : EgressCursor driver now tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst api)
      initial inv dev0 ready) :
    ∃ point ops, point.concrete = ready ∧
      PollReach tcp udp (chainScheduleApi (networkTakes R MB) (TransportOps).LayerInst api) initial point.joined ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧ inv point :=
  egress_idle_cursor_exact_of_schedule (fun recorded => recorded) cursor

#print axioms lower_idle_reaches
#print axioms retryHandoff_of_scheduled_lower
#print axioms egress_idle_cursor_exact_of_schedule
#print axioms egress_idle_cursor_exact

end StackGlue.Poll
