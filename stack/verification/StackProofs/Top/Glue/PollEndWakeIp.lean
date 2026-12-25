import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollRankUdp
import StackProofs.Top.Glue.PollNativeFragment6
import IpLayer.Top.Routed.PrepareWaits

/-! # IP's wake is past the clock where the egress loop ends

`egress_loop_ip_later`: when no step of the loop answered Full, IP's wake is after the clock of the stack at the
state the loop left. The last preparation of IP in a drain gives `IpWaits`, and what the transports send after it
keeps it. The loop stops only when IP has no message ready. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

/-- `IpLayerTop.WaitsAfter` at the clock of the stack. -/
def IpWaits {R MB : Usize} (s : Stack R MB) : Prop :=
  ∃ q, IpLayerTop.WaitsAfter (ipMem R MB) s.ip q s.last_now

theorem IpWaits.wrap {R MB : Usize} {s s' : Stack R MB} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {out out' : Slice U8} (waits : IpWaits s) (clock : s'.last_now = s.last_now)
    (run : (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now request out = ok (s'.ip, out')) : IpWaits s' := by
  obtain ⟨q, waits⟩ := waits
  exact ⟨q, clock ▸ waits.wrap run⟩

theorem IpWaits.same {R MB : Usize} {s s' : Stack R MB} (waits : IpWaits s) (clock : s'.last_now = s.last_now)
    (ip : s'.ip = s.ip) : IpWaits s' := by
  unfold IpWaits at *
  rwa [clock, ip]

section transports

variable {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}

private theorem tcp_step_ip (waits : IpWaits a.stack) (on : went = .Sent ∨ went = .Nothing)
    (step : iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set')) :
    IpWaits b.stack := by
  rcases on with rfl | rfl
  · obtain ⟨clock, ip | ⟨_, _, _, wrapped⟩⟩ := tcp_step_sent_ip_step step
    · exact waits.same clock ip
    · exact waits.wrap clock wrapped
  · rw [tcp_step_nothing_keeps_stack step]; exact waits

private theorem udp_step_ip (waits : IpWaits a.stack) (on : went = .Sent ∨ went = .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set')) :
    IpWaits b.stack := by
  rcases on with rfl | rfl
  · obtain ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    cases ops <;> first | exact waits.same clock ‹_› | exact waits.wrap clock ‹_›
  · rw [(udp_step_nothing_keeps_stack step).1]; exact waits

private theorem tcp_turn_ip {may x y : Bool} (waits : IpWaits a.stack) (on : went = .Sent ∨ went = .Nothing)
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.driver p.tcp p.udp a now dev set may x =
      ok (went, b, dev', set', y)) : IpWaits b.stack := by
  obtain ⟨_, _, _, steps, -⟩ := tcp_turn_to_run run
  clear run
  generalize false = sent at steps
  induction steps with
  | stop _ step => exact tcp_step_ip waits on step
  | sentIdle step | sentYieldWake step | sentYield step => exact tcp_step_ip waits (.inl rfl) step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih => exact ih (tcp_step_ip waits (.inl rfl) step) on

private theorem udp_turn_ip {due x y : Bool} (waits : IpWaits a.stack) (on : went = .Sent ∨ went = .Nothing)
    (run : iface.egress.InterfaceOf.udp_turn isIp p.driver p.tcp p.udp a now dev set due x =
      ok (went, b, dev', set', y)) : IpWaits b.stack := by
  obtain ⟨_, steps, -⟩ := udp_turn_to_run run
  clear run
  generalize false = sent at steps
  induction steps with
  | stop _ step => exact udp_step_ip waits on step
  | sentYield step => exact udp_step_ip waits (.inl rfl) step
  | sentMore step _ _ ih => exact ih (udp_step_ip waits (.inl rfl) step) on

/-- A turn that sent, or had nothing to send. -/
private theorem turn_ip {due may x y : Bool} (waits : IpWaits a.stack) (on : went = .Sent ∨ went = .Nothing)
    (run : iface.egress.InterfaceOf.turn isIp p.driver p.tcp p.udp a now dev set (due, may) x =
      ok (went, b, dev', set', y)) : IpWaits b.stack := by
  cases due with
  | false =>
    rw [turn_tcp_skipped_eq ⟨a, dev, set⟩ may x] at run
    cases may with
    | false => cases Library.ok_inj run; exact waits
    | true => exact udp_turn_ip waits on run
  | true =>
    cases first : a.stack.turn with
    | First =>
      rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      cases one with
      | Sent | Retry | Full => cases Library.ok_inj rest; exact tcp_turn_ip waits on ran
      | Nothing =>
        have half := tcp_turn_ip waits (.inr rfl) ran
        cases may with
        | false => cases Library.ok_inj rest; exact half
        | true => exact udp_turn_ip half on rest
    | Second =>
      rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      have half (on : one = .Sent ∨ one = .Nothing) : IpWaits i.stack := by
        cases may with
        | false => cases Library.ok_inj ran; exact waits
        | true => exact udp_turn_ip waits on ran
      cases one with
      | Sent | Retry | Full => cases Library.ok_inj rest; exact half on
      | Nothing => exact tcp_turn_ip (half (.inr rfl)) on rest

end transports

/-- After `prepare` at a public state, whatever it answered. -/
theorem PublicLoopState.ip_prepared {state : p.State} (here : PublicLoopState p isIp state)
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))} {ip : StackDriven.IpState p.R p.MB}
    (run : (ipTakes p.R p.MB).LayerInst.prepare state.ifaceState.stack.ip state.ifaceState.stack.last_now = ok (o, ip)) :
    ∃ q, IpLayerTop.WaitsAfter (ipMem p.R p.MB) ip q state.ifaceState.stack.last_now ∧
      (o ≠ none → ip.retry = none ∧ q.owed ≠ []) := by
  obtain ⟨_, at_, _⟩ := here
  obtain ⟨_, _, _, _, _, _, ip⟩ := at_.ipRel.1
  have clock := at_.lower.ready.ipClock
  have early := at_.clock_early
  have most : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  exact ip.routedAt.prepare_waits (by rw [Machines.callNow_val]; omega) run

private theorem lower_step_nothing_prepared {R MB : Usize} {D : Type} {driver : device.Device D} {s next : Stack R MB}
    {dev dev' : D} (run : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, dev')) :
    tx.Stack.prepare_lower s = ok (none, next) := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, _⟩, prepared, run⟩ := Library.bind_ok_inv run
  cases plan with
  | none => cases Library.ok_inj run; exact prepared
  | some =>
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨buffer, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases buffer with
    | none => cases Library.ok_inj run
    | some =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run

/-- A step below the transports that had nothing to send. -/
theorem PublicLoopState.lower_nothing_ip {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : Stack p.R p.MB}
    (here : PublicLoopState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (.Nothing, stack, dev')) :
    IpWaits stack := by
  obtain ⟨_, at_, _⟩ := id here
  obtain ⟨⟨_, _, prepared⟩, same⟩ := coldWildcardLowerPrepared_of_run at_.lower.ready (lower_step_nothing_prepared run)
  have clock : stack.last_now = s.stack.last_now := by rw [same]
  unfold IpWaits
  rw [clock]
  generalize planned : (none : Option tx.LowerStep) = plan at prepared
  cases prepared with
  | idle _ ran => exact (here.ip_prepared ran).imp fun _ => And.left
  | @refused _ _ _ _ why _ _ ran _ dropped _ =>
    obtain ⟨_, waits, offered⟩ := here.ip_prepared ran
    obtain ⟨free, some_⟩ := offered nofun
    exact ⟨_, waits.unsent free some_ (why := why) dropped⟩
  | deferred _ ran _ _ _ kept after _ =>
    obtain ⟨_, waits, _⟩ := here.ip_prepared ran
    refine ⟨_, waits.deferred_for (fun target timed => ?_) kept⟩
    have := after target timed
    have := ip_prepare_clock_le ran at_.lower.ready.ipClock le_rfl
    rw [Machines.callNow_val]; omega
  | link | ip => cases planned

variable (laws : PublicPollStepLaws p)

include laws

private theorem drained_ip {s : p.Iface} {stack stack' : Stack p.R p.MB} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    (on : continues = true) (here : PublicLoopState p isIp ⟨{ s with stack }, dev, set⟩) : IpWaits stack' := by
  induction run with
  | idle step => exact here.lower_nothing_ip (s := { s with stack := _ }) step
  | retry step => exact (lower_step_not_retry _ _ _ _ _ _ step).elim
  | blocked => cases on
  | sent step _ ih => exact ih on (here.lower_step laws (s := { s with stack := _ }) step)

theorem ip_loop_kept : LoopKept p isIp udpEmpty tcpIdle now (fun _ => True) (fun s => IpWaits s.ifaceState.stack) where
  lower := fun _ _ _ => trivial
  drained := fun {s _ _ _ _} here _ drain => drained_ip laws (s := s.ifaceState) drain rfl here
  pull := fun _ _ => trivial
  pullTurn := fun waits _ => waits
  quiet := fun _ _ => trivial
  turn := fun _ waits _ run _ => ⟨trivial, fun sent => turn_ip waits (.inl sent) run⟩

/-- **IP's wake is past the clock where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_ip_later {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) {wake : U64}
    (woke : (ipTakes p.R p.MB).LayerInst.wake out.ifaceState.stack.ip = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨⟨_, at_, _⟩, _, ended⟩ := run.last_round laws none here (fun _ => ip_loop_kept laws) fun _ _ => trivial
  obtain ⟨quiet, _, _, _, _, _, carried, _, _, last⟩ := ended.cases
  obtain ⟨_, waits⟩ : IpWaits out.ifaceState.stack := by
    obtain ⟨_, rfl⟩ | ⟨_, _, turn⟩ := last
    · exact carried
    · exact turn_ip carried (.inr rfl) turn
  have early := at_.clock_early
  have behind := at_.lower.ready.ipClock
  have later := waits.wake_later quiet (by rw [Machines.callNow_val]; omega) woke
  rw [Machines.callNow_val] at later
  omega

end StackGlue.Poll
