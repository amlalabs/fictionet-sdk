import StackProofs.Top.Glue.PollPublicReachedSettingsLinkConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsIpReceive
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkSend
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Effect.Stack.DrainLinkUpLoop
import LinkLayer.Effect.Refused
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # Every public poll is a sequence of link calls

The phases of a poll keep whatever the calls keep (`LinkKeeps`). A whole poll may configure the link first, so it is
stated for `LinkCalled` alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {Kept : ArrayLink → Prop} {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Calls lead to the interface's link. -/
abbrev IfaceLinkCalled (s : iface.InterfaceOf R MB) : Prop := LinkCalled 4#usize False s.stack.link

section Upper

variable {V : Type} {upper : Upper V}

private theorem sync_due {a b : Stack R MB} (ran : Stack.sync_link_due a = ok b) (ready : Kept a.link) :
    Kept b.link := by
  rw [(sync_link_due_frame ran).1]
  exact ready

private theorem refused_link {a b : Stack R MB} {u u' : V} {now why}
    (ran : Stack.ip_refused upper a u now why = ok (b, u')) : b.link = a.link := by
  unfold Stack.ip_refused at ran
  rw [refused_eq, Std.bind_ok] at ran
  pop ran
  cases (Library.ok_pair_inj ran).1; rfl

/-- A frame arrives at Link. Where Link takes it, IP offers again what it put off. -/
theorem deliver_frame_link {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame upper a u octets = ok (b, u')) :
    ∃ answer, linkTakes.arrive a.link a.last_now { bytes := octets } = ok (answer, b.link) ∧
      (answer = .Done → (StackDriven.Prepare.ipTakes R MB).LayerInst.unblocked a.ip = ok b.ip) := by
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨arrival, l⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨s1, _⟩, step, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  suffices s1.link = l ∧ (arrival = .Done → (StackDriven.Prepare.ipTakes R MB).LayerInst.unblocked a.ip = ok s1.ip) by
    rw [← this.1, ← (sync_link_due_frame due).1] at arrived
    exact ⟨_, arrived, sync_link_due_keeps_ip_state due ▸ this.2⟩
  cases arrival with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨_, unblocked, step⟩ := Library.bind_ok_inv step
    pop step
    cases (Library.ok_pair_inj step).1; exact ⟨rfl, fun _ => unblocked⟩
  | Up _ =>
    refine ⟨?_, nofun⟩
    obtain ⟨⟨o, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases o with
    | none => cases (Library.ok_pair_inj step).1; rfl
    | some _ => exact refused_link step
  | Held => pop step; cases (Library.ok_pair_inj step).1; exact ⟨rfl, nofun⟩
  | Refused _ => cases (Library.ok_pair_inj step).1; exact ⟨rfl, nofun⟩

theorem deliver_frame_keeps_link (K : LinkKeeps Kept) {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame upper a u octets = ok (b, u')) (ready : Kept a.link) : Kept b.link :=
  have ⟨_, arrived, _⟩ := deliver_frame_link ran
  K.arrive ready arrived

private theorem packet_link {a b : Stack R MB} {u u' : V} {now answer}
    (ran : (match (generalizing := false) answer with
      | none => ok (a, u)
      | some why => Stack.ip_refused upper a u now why) = ok (b, u')) : b.link = a.link := by
  cases answer with
  | none => cases (Library.ok_pair_inj ran).1; rfl
  | some _ => exact refused_link ran

theorem deliver_frame_ip_keeps_link (K : LinkKeeps Kept) {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame_ip upper a u octets = ok (b, u')) (ready : Kept a.link) :
    Kept b.link := by
  unfold Stack.deliver_frame_ip Stack.deliver_frame_slow at ran
  pop ran
  split at ran
  · exact deliver_frame_keeps_link K ran ready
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
        rw [same]; exact ready
      · exact deliver_frame_keeps_link K ran ready
    · exact deliver_frame_keeps_link K ran ready

theorem deliver_frame_eth_keeps_link (K : LinkKeeps Kept) {a b : Stack R MB} {u u' : V} {octets}
    (ran : Stack.deliver_frame_eth upper a u octets = ok (b, u')) (ready : Kept a.link) :
    Kept b.link := by
  unfold Stack.deliver_frame_eth Stack.deliver_frame_slow at ran
  dsimp only at ran
  split at ran
  · split at ran
    · pop ran
      split at ran
      · iterate 20 pop ran
        split at ran
        · obtain ⟨l, advanced, ran⟩ := Library.bind_ok_inv ran
          have first : Kept l := K.advance ready advanced
          pop ran
          obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
          cases (Library.ok_pair_inj ran).1
          refine sync_due due ?_
          have same := packet_link told
          rw [same]; exact first
        · exact deliver_frame_keeps_link K ran ready
      · exact deliver_frame_keeps_link K ran ready
    · exact deliver_frame_keeps_link K ran ready
  · exact deliver_frame_keeps_link K ran ready

/-- Link's notices go to IP one by one. -/
theorem drain_link_up_drains {a b : Stack R MB} {u u' : V} (ran : Stack.drain_link_up upper a u = ok (b, u')) :
    ∃ told, StackEffect.DrainRun upper a.last_now a.link a.ip u (b.link, b.ip, told) := by
  unfold Stack.drain_link_up at ran
  obtain ⟨⟨_, _, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  rw [(sync_link_due_frame due).1, sync_link_due_keeps_ip_state due]
  exact ⟨_, (StackEffect.drain_link_up_loop_iff upper _ _ _ _ _).1 drained⟩

theorem drain_link_up_keeps_link (K : LinkKeeps Kept)
    {a b : Stack R MB} {u u' : V} (ran : Stack.drain_link_up upper a u = ok (b, u'))
    (ready : Kept a.link) : Kept b.link := by
  have drain : ∀ {l i w r} {now : U64}, StackEffect.DrainRun (R := R) (MB := MB) upper now l i w r →
      Kept l → Kept r.1 := by
    intro l i w r now run
    induction run with
    | stop pull => exact fun h => K.pull h pull
    | taken pull _ _ ih => exact fun h => ih (K.pull h pull)
    | up pull _ _ _ _ _ ih => exact fun h => ih (K.pull h pull)
  have ⟨_, drained⟩ := drain_link_up_drains ran
  exact drain drained ready

/-- A pull takes Link's notices to IP, or there is none. -/
theorem pull_drains {a b : Stack R MB} {u u' : V} {linked} (ran : Stack.pull upper a u = ok (linked, b, u')) :
    Stack.drain_link_up upper a u = ok (b, u') ∨ b = a := by
  unfold Stack.pull at ran
  obtain ⟨⟨_, _⟩, branch, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  pop ran
  cases (Library.ok_pair_inj ran).2
  split at branch
  · exact .inl branch
  · exact .inr (Library.ok_pair_inj branch).1.symm

theorem pull_keeps_link (K : LinkKeeps Kept) {a b : Stack R MB} {u u' : V} {linked}
    (ran : Stack.pull upper a u = ok (linked, b, u')) (ready : Kept a.link) : Kept b.link := by
  rcases pull_drains ran with drained | rfl
  · exact drain_link_up_keeps_link K drained ready
  · exact ready

/-- After its pull the maintenance leaves Link and IP alone. -/
theorem maintenance_now_pulls {a b : Stack R MB} {u u' : V} {changed}
    (ran : Stack.poll_maintenance_now upper a u = ok (changed, b, u')) :
    ∃ linked pulled told, Stack.pull upper a u = ok (linked, pulled, told) ∧ b.link = pulled.link ∧ b.ip = pulled.ip := by
  unfold Stack.poll_maintenance_now at ran
  obtain ⟨⟨_, s1, _⟩, pulled, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, synced, ran⟩ := Library.bind_ok_inv ran
  cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1
  refine ⟨_, s1, _, pulled, ?_⟩
  unfold Stack.sync6 at synced
  pop synced
  split at synced
  · cases (Library.ok_pair_inj synced).2; exact ⟨rfl, rfl⟩
  · obtain ⟨_, copied, synced⟩ := Library.bind_ok_inv synced
    cases (Library.ok_pair_inj synced).2
    have ⟨link, ip, _⟩ := copied_preserves_layers copied
    exact ⟨link, ip⟩

/-- The maintenance every poll runs, with or without transports. -/
theorem maintenance_now_keeps_link (K : LinkKeeps Kept) {a b : Stack R MB} {u u' : V} {changed}
    (ran : Stack.poll_maintenance_now upper a u = ok (changed, b, u')) (ready : Kept a.link) :
    Kept b.link := by
  obtain ⟨_, _, _, pulled, link, -⟩ := maintenance_now_pulls ran
  rw [link]
  exact pull_keeps_link K pulled ready

end Upper

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The part of a poll that pulls runs the maintenance; the rest of it is above the stack. -/
theorem pull_phase_maintained {s s' : iface.InterfaceOf R MB} {ss after : Socks} {quiet : Bool}
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (quiet, s', after)) :
    ∃ changed told, Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, s'.stack, told) := by
  unfold iface.InterfaceOf.pull_phase at ran
  obtain ⟨⟨changed, stack, _⟩, maintained, ran⟩ := Library.bind_ok_inv ran
  suffices same : s'.stack = stack from ⟨changed, _, same ▸ maintained⟩
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · pop ran; pop ran
    split at ran
    · pop ran; cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; rfl
    · cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; rfl
  · cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1; rfl

private theorem pull_phase_keeps_link (K : LinkKeeps Kept)
    {s s' : iface.InterfaceOf R MB} {ss after : Socks} {quiet : Bool}
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (quiet, s', after)) (ready : Kept s.stack.link) :
    Kept s'.stack.link :=
  have ⟨_, _, maintained⟩ := pull_phase_maintained ran
  maintenance_now_keeps_link K maintained ready

theorem acquiring_link {a b : Stack R MB} {active : Bool} (ran : Stack.set_acquiring4 a active = ok b) :
    b.link = a.link := by
  unfold Stack.set_acquiring4 at ran
  split at ran <;> (pop ran; cases Library.ok_inj ran; rfl)

private theorem receive_frames_keeps_link (K : LinkKeeps Kept) {isIp acquiring : Bool} {s next : iface.InterfaceOf R MB}
    {tick : time.Instant} {d d' : D} {before after : Socks} {received : Bool}
    (ran : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) (ready : Kept s.stack.link) : Kept next.stack.link := by
  have loop : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res → Kept s0.stack.link →
      Kept res.2.1.stack.link := by
    intro s0 d0 b0 rec0 res run
    induction run with
    | stop _ => exact id
    | step _ delivered _ _ ih =>
      refine fun h => ih ?_
      unfold deliverForBranch at delivered
      split at delivered
      · exact deliver_frame_keeps_link K delivered h
      · split at delivered
        · exact deliver_frame_ip_keeps_link K delivered h
        · exact deliver_frame_eth_keeps_link K delivered h
  exact loop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp ran) ready

theorem lower_step_keeps_link (K : LinkKeeps Kept) {a b : Stack R MB} {dev dev' : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver a now dev = ok (went, b, dev')) (ready : Kept a.link) :
    Kept b.link := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, _⟩, prepared, step⟩ := Library.bind_ok_inv step
  have first := prepare_lower_keeps_link K prepared ready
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
      exact emit_lower_keeps_link K emitted first

private theorem lower_drain_keeps_link (K : LinkKeeps Kept)
    {a b : Stack R MB} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now a dev before b dev' continues marked) (ready : Kept a.link) :
    Kept b.link := by
  induction run with
  | idle step | retry step | blocked step => exact lower_step_keeps_link K step ready
  | sent step _ ih => exact ih (lower_step_keeps_link K step ready)

theorem tcp_step_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : Kept s.stack.link) : Kept s'.stack.link := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_tcp_ip_keeps_link prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.link := by
        cases StackEffect.Tx.SendTcpIp.of_run sent with
        | refused _ =>
          exact first
        | sent _ emitted _ =>
          exact emit_tcp_ip_keeps_link emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_tcp_eth_keeps_link K prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.link := by
        cases StackEffect.Tx.SendTcpEth.of_run sent with
        | refused _ => exact first
        | sent _ emitted _ => exact emit_tcp_eth_keeps_link K emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)

theorem udp_step_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : Kept s.stack.link) : Kept s'.stack.link := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_udp_ip_keeps_link prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.link := by
        cases StackEffect.Tx.SendUdpIp.of_run sent with
        | refused _ =>
          exact first
        | sent _ emitted _ =>
          exact emit_udp_ip_keeps_link emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have first := prepare_udp_eth_keeps_link K prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact first
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.link := by
        cases StackEffect.Tx.SendUdpEth.of_run sent with
        | refused _ => exact first
        | sent _ emitted _ => exact emit_udp_eth_keeps_link K emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)

private theorem tcp_turn_keeps_link (K : LinkSendKeeps Kept)
    {isIp udpMay changed changed' : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed')) (ready : Kept s.stack.link) : Kept s'.stack.link := by
  have turns : ∀ {a b : iface.InterfaceOf R MB} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp now udpMay a x m sent b y n fin w → Kept a.stack.link →
      Kept b.stack.link := by
    intro a b x y m n sent fin w run
    induction run with
    | stop _ step | sentYield step _ _ | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
      exact tcp_step_keeps_link K step
    | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih => exact fun h => ih (tcp_step_keeps_link K step h)
  obtain ⟨_, _, _, ran, _, _, _⟩ := tcp_turn_to_run run
  exact turns ran ready

private theorem udp_turn_keeps_link (K : LinkSendKeeps Kept)
    {isIp tcpDue changed changed' : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', changed')) (ready : Kept s.stack.link) : Kept s'.stack.link := by
  have turns : ∀ {a b : iface.InterfaceOf R MB} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp now tcpDue a x m sent b y n fin w → Kept a.stack.link →
      Kept b.stack.link := by
    intro a b x y m n sent fin w run
    induction run with
    | stop _ step | sentYield step _ => exact udp_step_keeps_link K step
    | sentMore step _ _ ih => exact fun h => ih (udp_step_keeps_link K step h)
  obtain ⟨_, ran, _⟩ := udp_turn_to_run run
  exact turns ran ready

private theorem turn_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) (ready : Kept s.stack.link) : Kept s'.stack.link := by
  unfold iface.egress.InterfaceOf.turn at run
  obtain ⟨firstTcp, _, run⟩ := Library.bind_ok_inv run
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨s1, _, _, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : Kept s1.stack.link := by
      split at first
      · obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first
        exact tcp_turn_keeps_link K turn ready
      · simp only [ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first; exact ready
    cases w1 with
    | Sent | Retry | Full => simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1
    | Nothing =>
      dsimp only at run
      split at run
      · exact udp_turn_keeps_link K run h1
      · simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨s1, _, _, _, w1⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have h1 : Kept s1.stack.link := by
      split at first
      · obtain ⟨⟨_, _, _, _, _⟩, turn, first⟩ := Library.bind_ok_inv first
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first
        exact udp_turn_keeps_link K turn ready
      · simp only [ok.injEq, Prod.mk.injEq] at first
        obtain ⟨rfl, -⟩ := first; exact ready
    cases w1 with
    | Sent | Retry | Full => simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1
    | Nothing =>
      dsimp only at run
      split at run
      · exact tcp_turn_keeps_link K run h1
      · simp only [ok.injEq, Prod.mk.injEq] at run; obtain ⟨-, rfl, -⟩ := run; exact h1

private theorem egress_round_keeps_link (K : LinkKeeps Kept) {isIp udpEmpty tcpIdle : Bool} {s : State} {changed : Bool}
    {adv : EgressAdvance State}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv)
    (ready : Kept s.ifaceState.stack.link) :
    match adv with
    | .next out _ | .stop out _ _ => Kept out.ifaceState.stack.link := by
  unfold egressRound egressRoundBody at round
  pop round; pop round
  obtain ⟨⟨_, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  split at round
  · obtain ⟨⟨went, iface1, _, _, _⟩, turn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    have h1 : Kept iface1.stack.link := turn_keeps_link K.toLinkSendKeeps turn ready
    cases went with
    | Sent | Full => cases Library.ok_inj round; exact h1
    | Nothing =>
      obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
      cases Library.ok_inj round; exact h1
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, step, round⟩ := Library.bind_ok_inv round
      have h2 := lower_step_keeps_link K step h1
      simp only [uncurry_apply_pair] at round
      cases lower with
      | Retry | Nothing => cases Library.ok_inj round; exact h2
      | Full => pop round; cases Library.ok_inj round; exact h2
      | Sent =>
        obtain ⟨⟨continues, iface3, _, _⟩, drain, round⟩ := Library.bind_ok_inv round
        have h3 : Kept iface3.stack.link := lower_drain_keeps_link K (lower_drain_to_run drain) h2
        simp only [uncurry_apply_pair] at round
        pop round
        split at round <;> (cases Library.ok_inj round; exact h3)
  · cases Library.ok_inj round; exact ready

private theorem until_blocked_keeps_link (K : LinkKeeps Kept) {isIp udpEmpty tcpIdle : Bool} {start out : State}
    {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (ready : Kept start.ifaceState.stack.link) : Kept out.ifaceState.stack.link := by
  have rounds {a b : State} {x y z : Bool}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) :
      Kept a.ifaceState.stack.link → Kept b.ifaceState.stack.link := by
    induction run with
    | stop ran => exact egress_round_keeps_link K ran
    | next ran _ ih => exact fun h => ih (egress_round_keeps_link K ran h)
  cases run with
  | full lower => exact lower_drain_keeps_link K lower ready
  | ready lower turns => exact rounds turns (lower_drain_keeps_link K lower ready)

private theorem egress_loop_keeps_link (K : LinkKeeps Kept)
    {isIp udpEmpty : Bool} {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (ready : Kept start.ifaceState.stack.link) : Kept out.ifaceState.stack.link := by
  obtain ⟨tcpIdle, mid, resume, _, blocking, tail⟩ := run
  have first := until_blocked_keeps_link K blocking ready
  have again {a b : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle a b) :
      Kept a.ifaceState.stack.link → Kept b.ifaceState.stack.link := by
    induction run with
    | @stop st _ again _ _ phase =>
      exact fun h => until_blocked_keeps_link K (egress_phase_to_run (start := { st with sockets := again }) phase) h
    | @again st _ _ again _ _ phase _ ih =>
      exact fun h => ih (until_blocked_keeps_link K (egress_phase_to_run (start := { st with sockets := again }) phase) h)
  cases resume with
  | false => cases tail; exact first
  | true => exact again tail first

private theorem cfg_ready {s timed cfg : iface.InterfaceOf R MB} {timestamp eff}
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg)
    (ready : IfaceLinkCalled s) : IfaceLinkCalled cfg := by
  refine routes_due_linkCalled routes ?_
  rw [advance_time_link advance]
  exact ready

/-- The public poll. -/
theorem poll_linkCalled {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : IfaceLinkCalled start.ifaceState) :
    IfaceLinkCalled out.ifaceState := by
  obtain ⟨input, mid, _, _, prepared, egress, _, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  rw [← same]
  refine egress_loop_keeps_link linkCalled_keeps egress ?_
  obtain ⟨_, _, cfg, _, advance, routes, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have configured := cfg_ready advance routes ready
  cases rest with
  | regular firstPull rx pull =>
    exact pull_phase_keeps_link linkCalled_keeps pull (receive_frames_keeps_link linkCalled_keeps rx
      (pull_phase_keeps_link linkCalled_keeps firstPull configured))
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    have first := pull_phase_keeps_link linkCalled_keeps firstPull configured
    refine pull_phase_keeps_link linkCalled_keeps lastPull ?_
    rw [acquiring_link clear]
    refine receive_frames_keeps_link linkCalled_keeps rx ?_
    rw [acquiring_link acquire]
    exact first

theorem poll_egress_linkCalled {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : IfaceLinkCalled start.ifaceState) :
    IfaceLinkCalled out.ifaceState := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, routes, entered, _, _, loop, _, _, final⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  rw [final]
  dsimp only
  refine egress_loop_keeps_link linkCalled_keeps loop ?_
  have configured := cfg_ready advance routes ready
  cases entered with
  | matched _ pull => exact pull_phase_keeps_link linkCalled_keeps pull configured
  | regular _ _ _ pull => exact pull_phase_keeps_link linkCalled_keeps pull configured
  | acquiring _ _ _ _ _ pull _ => exact pull_phase_keeps_link linkCalled_keeps pull configured

theorem poll_ingress_single_linkCalled {start out : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (ready : IfaceLinkCalled start.ifaceState) :
    IfaceLinkCalled out.ifaceState := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have configured := cfg_ready advance routes ready
  have first : IfaceLinkCalled asked.ifaceState := by
    cases entry with
    | matched _ pull => exact pull_phase_keeps_link linkCalled_keeps pull configured
    | regular _ _ _ pull => exact pull_phase_keeps_link linkCalled_keeps pull configured
    | acquiring _ _ _ pull _ => exact pull_phase_keeps_link linkCalled_keeps pull configured
  cases receive with
  | empty _ => exact first
  | @frame _ _ _ entered delivered cleared _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull _ _ =>
    refine pull_phase_keeps_link linkCalled_keeps pull ?_
    change LinkCalled 4#usize False cleared.link
    have into : LinkCalled 4#usize False entered.link := by
      split at enter
      · rw [acquiring_link enter]; exact first
      · cases Library.ok_inj enter; exact first
    have got := deliver_frame_keeps_link linkCalled_keeps deliver into
    split at leave
    · rw [acquiring_link leave]; exact got
    · cases Library.ok_inj leave; exact got

theorem poll_maintenance_linkCalled {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss ss' : Socks} (run : iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss'))
    (ready : IfaceLinkCalled before) : IfaceLinkCalled after := by
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨_, _⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, maintained, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact maintenance_now_keeps_link linkCalled_keeps maintained (cfg_ready advance routes ready)

#print axioms poll_linkCalled
#print axioms poll_egress_linkCalled
#print axioms poll_ingress_single_linkCalled
#print axioms poll_maintenance_linkCalled

end StackGlue.Poll
