import StackProofs.Top.Glue.PollPublicReachedSettingsNeighbourConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsNeighbourSend
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Effect.Stack.DrainLinkUpLoop
import LinkLayer.Effect.Refused

/-! # Every public poll keeps the ARP table ready -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The interface's ARP table is ready. -/
abbrev IfaceNeighbourReady (s : iface.InterfaceOf R MB) : Prop := NeighbourTableReady s.stack.link

section Upper

variable {V : Type} {upper : Upper V}

private theorem sync_due {a b : Stack R MB} (ran : Stack.sync_link_due a = ok b) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold StackNeighbourReady
  rw [(sync_link_due_frame ran).1]
  exact ready

private theorem refused_link {a b : Stack R MB} {u u' : V} {now why}
    (ran : Stack.ip_refused upper a u now why = ok (b, u')) : b.link = a.link := by
  unfold Stack.ip_refused at ran
  rw [refused_eq, Std.bind_ok] at ran
  pop ran
  cases (Library.ok_pair_inj ran).1; rfl

private theorem deliver_frame_neighbour {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame upper a u octets = ok (b, u')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨arrival, l⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  have first : NeighbourTableReady l := arrive_preserves neighbourReadyKeeper ready arrived
  obtain ⟨⟨s1, _⟩, step, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  refine sync_due due ?_
  cases arrival with
  | Done =>
    unfold Stack.link_took at step
    pop step; pop step
    cases (Library.ok_pair_inj step).1; exact first
  | Up _ =>
    obtain ⟨⟨o, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases o with
    | none => cases (Library.ok_pair_inj step).1; exact first
    | some _ =>
      have same := refused_link step
      unfold StackNeighbourReady
      rw [same]; exact first
  | Held => pop step; cases (Library.ok_pair_inj step).1; exact first
  | Refused _ => cases (Library.ok_pair_inj step).1; exact first

private theorem packet_link {a b : Stack R MB} {u u' : V} {now answer}
    (ran : (match (generalizing := false) answer with
      | none => ok (a, u)
      | some why => Stack.ip_refused upper a u now why) = ok (b, u')) : b.link = a.link := by
  cases answer with
  | none => cases (Library.ok_pair_inj ran).1; rfl
  | some _ => exact refused_link ran

private theorem deliver_frame_ip_neighbour {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame_ip upper a u octets = ok (b, u')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold Stack.deliver_frame_ip Stack.deliver_frame_slow at ran
  pop ran
  split at ran
  · exact deliver_frame_neighbour ran ready
  · pop ran
    split at ran
    · pop ran; pop ran
      split at ran
      · obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
        cases (Library.ok_pair_inj ran).1
        refine sync_due due ?_
        have same := packet_link told
        unfold StackNeighbourReady
        rw [same]; exact ready
      · exact deliver_frame_neighbour ran ready
    · exact deliver_frame_neighbour ran ready

private theorem deliver_frame_eth_neighbour {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame_eth upper a u octets = ok (b, u')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold Stack.deliver_frame_eth Stack.deliver_frame_slow at ran
  dsimp only at ran
  split at ran
  · split at ran
    · pop ran
      split at ran
      · iterate 20 pop ran
        split at ran
        · obtain ⟨l, advanced, ran⟩ := Library.bind_ok_inv ran
          have first : NeighbourTableReady l := NeighbourTableReady.unchanged ready (advance_arp_unchanged advanced)
          pop ran
          obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
          cases (Library.ok_pair_inj ran).1
          refine sync_due due ?_
          have same := packet_link told
          unfold StackNeighbourReady
          rw [same]; exact first
        · exact deliver_frame_neighbour ran ready
      · exact deliver_frame_neighbour ran ready
    · exact deliver_frame_neighbour ran ready
  · exact deliver_frame_neighbour ran ready

/-- The maintenance every poll runs, with or without transports. -/
theorem maintenance_now_neighbour {a b : Stack R MB} {u u' : V} {changed}
    (ran : Stack.poll_maintenance_now upper a u = ok (changed, b, u')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  have drain : ∀ {l i w r} {now : U64}, StackEffect.DrainRun (R := R) (MB := MB) upper now l i w r →
      NeighbourTableReady l → NeighbourTableReady r.1 := by
    intro l i w r now run
    induction run with
    | stop pull => exact fun h => pull_preserves neighbourReadyKeeper h pull
    | taken pull _ _ ih => exact fun h => ih (pull_preserves neighbourReadyKeeper h pull)
    | up pull _ _ _ _ _ ih => exact fun h => ih (pull_preserves neighbourReadyKeeper h pull)
  unfold Stack.poll_maintenance_now Stack.pull at ran
  obtain ⟨⟨_, s1, _⟩, pulled, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, synced, ran⟩ := Library.bind_ok_inv ran
  cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1
  have first : StackNeighbourReady s1 := by
    obtain ⟨⟨_, _⟩, branch, pulled⟩ := Library.bind_ok_inv pulled
    simp only [Std.uncurry_apply_pair] at pulled
    pop pulled
    cases (Prod.mk.inj (Library.ok_pair_inj pulled).2).1
    split at branch
    · unfold Stack.drain_link_up at branch
      obtain ⟨⟨_, _, _⟩, drained, branch⟩ := Library.bind_ok_inv branch
      simp only [Std.uncurry_apply_pair] at branch
      obtain ⟨_, due, branch⟩ := Library.bind_ok_inv branch
      cases (Library.ok_pair_inj branch).1
      exact sync_due due (drain ((StackEffect.drain_link_up_loop_iff upper _ _ _ _ _).1 drained) ready)
    · cases (Library.ok_pair_inj branch).1; exact ready
  unfold Stack.sync6 at synced
  pop synced
  split at synced
  · cases (Library.ok_pair_inj synced).2; exact first
  · obtain ⟨_, copied, synced⟩ := Library.bind_ok_inv synced
    cases (Library.ok_pair_inj synced).2
    unfold Stack.copied at copied
    iterate 8 pop copied
    cases Library.ok_inj copied
    exact first

end Upper

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem pull_phase_neighbour {s s' : iface.InterfaceOf R MB} {ss after : Socks} {quiet : Bool}
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (quiet, s', after)) (ready : IfaceNeighbourReady s) :
    IfaceNeighbourReady s' := by
  unfold iface.InterfaceOf.pull_phase at ran
  obtain ⟨⟨changed, stack, _⟩, maintained, ran⟩ := Library.bind_ok_inv ran
  have kept := maintenance_now_neighbour maintained ready
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · pop ran; pop ran
    split at ran
    · pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact kept
    · cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact kept
  · cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; exact kept

private theorem acquiring_link {a b : Stack R MB} {active : Bool} (ran : Stack.set_acquiring4 a active = ok b) :
    b.link = a.link := by
  unfold Stack.set_acquiring4 at ran
  split at ran <;> (pop ran; cases Library.ok_inj ran; rfl)

private theorem receive_frames_neighbour {isIp acquiring : Bool} {s next : iface.InterfaceOf R MB}
    {tick : time.Instant} {d d' : D} {before after : Socks} {received : Bool}
    (ran : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) (ready : IfaceNeighbourReady s) : IfaceNeighbourReady next := by
  have loop : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res → IfaceNeighbourReady s0 →
      IfaceNeighbourReady res.2.1 := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact id
    | step _ delivered _ _ ih =>
      refine fun h => ih ?_
      unfold deliverForBranch at delivered
      split at delivered
      · exact deliver_frame_neighbour delivered h
      · split at delivered
        · exact deliver_frame_ip_neighbour delivered h
        · exact deliver_frame_eth_neighbour delivered h
  exact loop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp ran) ready

private theorem lower_step_neighbour {a b : Stack R MB} {dev dev' : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver a now dev = ok (went, b, dev')) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, _⟩, prepared, step⟩ := Library.bind_ok_inv step
  have first := prepare_lower_neighbour prepared ready
  cases plan with
  | none => cases (Prod.mk.inj (Library.ok_pair_inj step).2).1; exact first
  | some _ =>
    simp only [Std.uncurry_apply_pair] at step
    unfold iface.egress.InterfaceOf.lower_send at step
    pop step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases lent with
    | none => cases (Prod.mk.inj (Library.ok_pair_inj step).2).1; exact first
    | some _ =>
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨⟨_, _⟩, emitted, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      pop step
      cases (Prod.mk.inj (Library.ok_pair_inj step).2).1
      exact emit_lower_neighbour emitted first

private theorem lower_drain_neighbour {a b : Stack R MB} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now a dev before b dev' continues marked) (ready : StackNeighbourReady a) :
    StackNeighbourReady b := by
  induction run with
  | idle step | retry step | blocked step => exact lower_step_neighbour step ready
  | sent step _ ih => exact ih (lower_step_neighbour step ready)

private theorem tcp_step_neighbour {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : IfaceNeighbourReady s) : IfaceNeighbourReady s' := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_tcp_ip_neighbour prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : StackNeighbourReady s1 := by
        unfold iface.egress.InterfaceOf.send_tcp_ip at sent
        obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
        cases lent with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq, Std.uncurry_apply_pair] at sent
          obtain ⟨-, rfl, -⟩ := sent; exact first
        | some _ =>
          simp only [Std.uncurry_apply_pair] at sent
          obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
          simp only [Std.uncurry_apply_pair] at sent
          pop sent
          simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, rfl, -⟩ := sent
          exact emit_tcp_ip_neighbour emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_tcp_eth_neighbour prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : StackNeighbourReady s1 := by
        unfold iface.egress.InterfaceOf.send_tcp_eth at sent
        obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
        cases lent with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq, Std.uncurry_apply_pair] at sent
          obtain ⟨-, rfl, -⟩ := sent; exact first
        | some _ =>
          simp only [Std.uncurry_apply_pair] at sent
          obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
          simp only [Std.uncurry_apply_pair] at sent
          pop sent
          simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, rfl, -⟩ := sent
          exact emit_tcp_eth_neighbour emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)

private theorem udp_step_neighbour {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : IfaceNeighbourReady s) : IfaceNeighbourReady s' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_udp_ip_neighbour prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : StackNeighbourReady s1 := by
        unfold iface.egress.InterfaceOf.send_udp_ip at sent
        obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
        cases lent with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq, Std.uncurry_apply_pair] at sent
          obtain ⟨-, rfl, -⟩ := sent; exact first
        | some _ =>
          simp only [Std.uncurry_apply_pair] at sent
          obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
          simp only [Std.uncurry_apply_pair] at sent
          pop sent
          simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, rfl, -⟩ := sent
          exact emit_udp_ip_neighbour emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_udp_eth_neighbour prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : StackNeighbourReady s1 := by
        unfold iface.egress.InterfaceOf.send_udp_eth at sent
        obtain ⟨⟨lent, _⟩, _, sent⟩ := Library.bind_ok_inv sent
        cases lent with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq, Std.uncurry_apply_pair] at sent
          obtain ⟨-, rfl, -⟩ := sent; exact first
        | some _ =>
          simp only [Std.uncurry_apply_pair] at sent
          obtain ⟨⟨_, _, _⟩, emitted, sent⟩ := Library.bind_ok_inv sent
          simp only [Std.uncurry_apply_pair] at sent
          pop sent
          simp only [ok.injEq, Prod.mk.injEq] at sent; obtain ⟨-, rfl, -⟩ := sent
          exact emit_udp_eth_neighbour emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)

private theorem tcp_turn_neighbour {isIp udpMay changed changed' : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) (ready : IfaceNeighbourReady s) : IfaceNeighbourReady s' := by
  have turns : ∀ {a b : iface.InterfaceOf R MB} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp now udpMay a x m sent b y n fin w → IfaceNeighbourReady a →
      IfaceNeighbourReady b := by
    intro a b x y m n sent fin w run
    induction run with
    | stop _ step | sentYield step _ _ | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
      exact tcp_step_neighbour step
    | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih => exact fun h => ih (tcp_step_neighbour step h)
  obtain ⟨_, _, _, ran, _, _, _⟩ := tcp_turn_to_run run
  exact turns ran ready

private theorem udp_turn_neighbour {isIp tcpDue changed changed' : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', changed')) (ready : IfaceNeighbourReady s) : IfaceNeighbourReady s' := by
  have turns : ∀ {a b : iface.InterfaceOf R MB} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp now tcpDue a x m sent b y n fin w → IfaceNeighbourReady a →
      IfaceNeighbourReady b := by
    intro a b x y m n sent fin w run
    induction run with
    | stop _ step | sentYield step _ => exact udp_step_neighbour step
    | sentMore step _ _ ih => exact fun h => ih (udp_step_neighbour step h)
  obtain ⟨_, ran, _⟩ := udp_turn_to_run run
  exact turns ran ready

private theorem turn_neighbour {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) (ready : IfaceNeighbourReady s) : IfaceNeighbourReady s' := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨firstTcp, _, run⟩ := Library.bind_ok_inv run
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨s1, _, _, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : IfaceNeighbourReady s1 := by
      split at first
      · obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first
        exact tcp_turn_neighbour turn ready
      · simp only [ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first; exact ready
    cases w1 with
    | Sent | Retry | Full => simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1
    | Nothing =>
      dsimp only at run
      split at run
      · exact udp_turn_neighbour run h1
      · simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨s1, _, _, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : IfaceNeighbourReady s1 := by
      split at first
      · obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first
        exact udp_turn_neighbour turn ready
      · simp only [ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first; exact ready
    cases w1 with
    | Sent | Retry | Full => simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1
    | Nothing =>
      dsimp only at run
      split at run
      · exact tcp_turn_neighbour run h1
      · simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1

private theorem egress_round_neighbour {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool}
    {adv : EgressAdvance State}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv)
    (ready : IfaceNeighbourReady s.ifaceState) :
    match adv with
    | .next out _ | .stop out _ _ => IfaceNeighbourReady out.ifaceState := by
  unfold egressRound egressRoundBody at round
  pop round; pop round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  split at round
  · obtain ⟨⟨went, iface1, _, _, _⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have h1 : IfaceNeighbourReady iface1 := turn_neighbour turn ready
    cases went with
    | Sent | Nothing | Full => cases Library.ok_inj round; exact h1
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, step, round⟩ := Library.bind_ok_inv round
      have h2 := lower_step_neighbour step h1
      simp only [uncurry_apply_pair] at round
      cases lower with
      | Retry | Nothing | Full => cases Library.ok_inj round; exact h2
      | Sent =>
        obtain ⟨⟨continues, iface3, _, _⟩, drain, round⟩ := Library.bind_ok_inv round
        have h3 : IfaceNeighbourReady iface3 := lower_drain_neighbour (lower_drain_to_run drain) h2
        simp only [uncurry_apply_pair] at round
        split at round
        · pop round
          split at round
          · pop round; pop round; cases Library.ok_inj round; exact h3
          · cases Library.ok_inj round; exact h3
        · cases Library.ok_inj round; exact h3
  · cases Library.ok_inj round; exact ready

private theorem until_blocked_neighbour {isIp udpEmpty tcpIdle : Bool} {start out : State}
    {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (ready : IfaceNeighbourReady start.ifaceState) : IfaceNeighbourReady out.ifaceState := by
  have rounds {a b : State} {x y z : Bool}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      IfaceNeighbourReady a.ifaceState → IfaceNeighbourReady b.ifaceState := by
    induction run with
    | stop ran => exact egress_round_neighbour ran
    | next ran _ ih => exact fun h => ih (egress_round_neighbour ran h)
  cases run with
  | full lower => exact lower_drain_neighbour lower ready
  | ready lower turns => exact rounds turns (lower_drain_neighbour lower ready)

private theorem egress_loop_neighbour {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (ready : IfaceNeighbourReady start.ifaceState) : IfaceNeighbourReady out.ifaceState := by
  obtain ⟨tcpIdle, mid, resume, _, blocking, tail⟩ := run
  have first := until_blocked_neighbour blocking ready
  have again {a b : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle a b) :
      IfaceNeighbourReady a.ifaceState → IfaceNeighbourReady b.ifaceState := by
    induction run with
    | @stop st _ again _ _ phase =>
      exact fun h => until_blocked_neighbour (egress_phase_to_run (start := { st with sockets := again }) phase) h
    | @again st _ _ again _ _ phase _ ih =>
      exact fun h => ih (until_blocked_neighbour (egress_phase_to_run (start := { st with sockets := again }) phase) h)
  cases resume with
  | false => cases tail; exact first
  | true => exact again tail first

private theorem cfg_ready {s timed cfg : iface.InterfaceOf R MB} {timestamp eff}
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg)
    (ready : IfaceNeighbourReady s) : IfaceNeighbourReady cfg := by
  refine routes_due_neighbour routes ?_
  rw [advance_time_link advance]
  exact ready

/-- The public poll. -/
theorem poll_neighbour {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : IfaceNeighbourReady start.ifaceState) :
    IfaceNeighbourReady out.ifaceState := by
  obtain ⟨input, mid, _, _, prepared, egress, _, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  rw [← same]
  refine egress_loop_neighbour egress ?_
  obtain ⟨_, _, cfg, _, advance, routes, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have configured := cfg_ready advance routes ready
  cases rest with
  | regular firstPull rx pull =>
    exact pull_phase_neighbour pull (receive_frames_neighbour rx (pull_phase_neighbour firstPull configured))
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    have first := pull_phase_neighbour firstPull configured
    refine pull_phase_neighbour lastPull ?_
    change NeighbourTableReady _
    rw [acquiring_link clear]
    refine receive_frames_neighbour rx ?_
    change NeighbourTableReady _
    rw [acquiring_link acquire]
    exact first

theorem poll_egress_neighbour {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : IfaceNeighbourReady start.ifaceState) :
    IfaceNeighbourReady out.ifaceState := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, routes, entered, _, _, loop, _, _, final⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  rw [final]
  dsimp only
  refine egress_loop_neighbour loop ?_
  have configured := cfg_ready advance routes ready
  cases entered with
  | matched _ pull => exact pull_phase_neighbour pull configured
  | regular _ _ _ pull => exact pull_phase_neighbour pull configured
  | acquiring _ _ _ _ _ pull _ => exact pull_phase_neighbour pull configured

theorem poll_ingress_single_neighbour {start out : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (ready : IfaceNeighbourReady start.ifaceState) :
    IfaceNeighbourReady out.ifaceState := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have configured := cfg_ready advance routes ready
  have first : IfaceNeighbourReady asked.ifaceState := by
    cases entry with
    | matched _ pull => exact pull_phase_neighbour pull configured
    | regular _ _ _ pull => exact pull_phase_neighbour pull configured
    | acquiring _ _ _ pull _ => exact pull_phase_neighbour pull configured
  cases receive with
  | empty _ => exact first
  | @frame _ _ _ entered delivered cleared _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull _ _ =>
    refine pull_phase_neighbour pull ?_
    change NeighbourTableReady cleared.link
    have into : StackNeighbourReady entered := by
      split at enter
      · unfold StackNeighbourReady; rw [acquiring_link enter]; exact first
      · cases Library.ok_inj enter; exact first
    have got := deliver_frame_neighbour deliver into
    split at leave
    · rw [acquiring_link leave]; exact got
    · cases Library.ok_inj leave; exact got

theorem poll_maintenance_neighbour {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    (run : iface.InterfaceOf.poll_maintenance before timestamp = ok after) (ready : IfaceNeighbourReady before) :
    IfaceNeighbourReady after := by
  unfold iface.InterfaceOf.poll_maintenance at run
  obtain ⟨⟨_, _⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, maintained, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact maintenance_now_neighbour maintained (cfg_ready advance routes ready)

#print axioms poll_neighbour
#print axioms poll_egress_neighbour
#print axioms poll_ingress_single_neighbour
#print axioms poll_maintenance_neighbour

end StackGlue.Poll
