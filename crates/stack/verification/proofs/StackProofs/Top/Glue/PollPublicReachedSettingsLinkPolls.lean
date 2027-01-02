import StackProofs.Effect.Tx.InsideRun
import StackProofs.Top.Glue.PollPublicReachedSettingsIpReceive
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkSend
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Effect.Stack.DrainLinkUpLoop
import LinkLayer.Effect.Refused
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # Every public poll is a sequence of link calls

The phases of a poll keep whatever the calls keep (`LinkKeeps`). A whole poll may configure the link first, so it is
stated for `LinkCalled` alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {Kept : U64 → lm.State → Prop} {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- Calls lead to the interface's link. -/
abbrev IfaceLinkCalled (s : ifaceOn! lm im) : Prop := LinkCalled .DEFAULT False s.stack.link

section Upper

variable {V : Type} {upper : Upper V}

private theorem refused_link {a b : stackOn! lm im} {u u' : V} {now why}
    (ran : Stack.ip_refused lm.mem im.mem upper a u now why = ok (b, u')) :
    b.last_now = a.last_now ∧ b.link = a.link := by
  unfold Stack.ip_refused at ran
  rw [refused_eq, Std.bind_ok] at ran
  pop ran
  cases (Library.ok_pair_inj ran).1; exact ⟨rfl, rfl⟩

/-- A frame arrives at Link. Where Link takes it, IP offers again what it put off. -/
theorem deliver_frame_link {a b : stackOn! lm im} {u u' : V} {octets}
    (ran : Stack.deliver_frame lm.mem im.mem upper a u octets = ok (b, u')) :
    ∃ answer, lm.takes.arrive a.link a.last_now { bytes := octets } = ok (answer, b.link) ∧ b.last_now = a.last_now ∧
      (answer = .Done → (StackDriven.Prepare.ipTakes im).LayerInst.unblocked a.ip = ok b.ip) := by
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨arrival, l⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨s1, _⟩, step, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  suffices s1.last_now = a.last_now ∧ s1.link = l ∧
      (arrival = .Done → (StackDriven.Prepare.ipTakes im).LayerInst.unblocked a.ip = ok s1.ip) by
    obtain ⟨clock, rfl, took⟩ := this
    obtain ⟨link, _, same⟩ := StackEffect.sync_link_due_frame due
    exact ⟨_, link ▸ arrived, same.trans clock, sync_link_due_keeps_ip_state due ▸ took⟩
  cases arrival with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨_, unblocked, step⟩ := Library.bind_ok_inv step
    pop step
    cases (Library.ok_pair_inj step).1; exact ⟨rfl, rfl, fun _ => unblocked⟩
  | Up _ =>
    obtain ⟨⟨o, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases o with
    | none => cases (Library.ok_pair_inj step).1; exact ⟨rfl, rfl, nofun⟩
    | some _ => exact have ⟨clock, link⟩ := refused_link step; ⟨clock, link, nofun⟩
  | Held => pop step; cases (Library.ok_pair_inj step).1; exact ⟨rfl, rfl, nofun⟩
  | Refused _ => cases (Library.ok_pair_inj step).1; exact ⟨rfl, rfl, nofun⟩

theorem deliver_frame_keeps_link (K : LinkKeeps Kept) {a b : stackOn! lm im} {u u' : V} {octets}
    (ran : Stack.deliver_frame lm.mem im.mem upper a u octets = ok (b, u')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  obtain ⟨_, arrived, clock, _⟩ := deliver_frame_link ran
  exact clock ▸ K.arrive ready arrived

private theorem packet_link {a b : stackOn! lm im} {u u' : V} {now answer}
    (ran : (match (generalizing := false) answer with
      | none => ok (a, u)
      | some why => Stack.ip_refused lm.mem im.mem upper a u now why) = ok (b, u')) :
    b.last_now = a.last_now ∧ b.link = a.link := by
  cases answer with
  | none => cases (Library.ok_pair_inj ran).1; exact ⟨rfl, rfl⟩
  | some _ => exact refused_link ran

theorem deliver_frame_ip_keeps_link (K : LinkKeeps Kept) {a b : stackOn! lm im} {u u' : V} {octets}
    (ran : Stack.deliver_frame_ip lm.mem im.mem upper a u octets = ok (b, u')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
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
        refine sync_link_due_keeps_link due ?_
        obtain ⟨clock, same⟩ := packet_link told
        rw [clock, same]; exact ready
      · exact deliver_frame_keeps_link K ran ready
    · exact deliver_frame_keeps_link K ran ready

theorem deliver_frame_eth_keeps_link (K : LinkKeeps Kept) {a b : stackOn! lm im} {u u' : V} {octets}
    (ran : Stack.deliver_frame_eth lm.mem im.mem upper a u octets = ok (b, u')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  unfold Stack.deliver_frame_eth Stack.deliver_frame_slow at ran
  dsimp only at ran
  split at ran
  · split at ran
    · pop ran
      split at ran
      · iterate 20 pop ran
        split at ran
        · obtain ⟨l, advanced, ran⟩ := Library.bind_ok_inv ran
          have first : Kept a.last_now l := K.advance ready advanced
          pop ran
          obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨_, _⟩, told, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
          cases (Library.ok_pair_inj ran).1
          refine sync_link_due_keeps_link due ?_
          obtain ⟨clock, same⟩ := packet_link told
          rw [clock, same]; exact first
        · exact deliver_frame_keeps_link K ran ready
      · exact deliver_frame_keeps_link K ran ready
    · exact deliver_frame_keeps_link K ran ready
  · exact deliver_frame_keeps_link K ran ready

/-- Link's notices go to IP one by one. -/
theorem drain_link_up_drains {a b : stackOn! lm im} {u u' : V} (ran : Stack.drain_link_up lm.mem im.mem upper a u = ok (b, u')) :
    b.last_now = a.last_now ∧
      ∃ told, StackEffect.DrainRun upper a.last_now a.link a.ip u (b.link, b.ip, told) := by
  unfold Stack.drain_link_up at ran
  obtain ⟨⟨_, _, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  obtain ⟨link, _, clock⟩ := StackEffect.sync_link_due_frame due
  rw [link, sync_link_due_keeps_ip_state due]
  exact ⟨clock, _, (StackEffect.drain_link_up_loop_iff upper _ _ _ _ _).1 drained⟩

theorem drain_link_up_keeps_link
    (pulls : ∀ {s now answer s'}, Kept now s → lm.takes.pull s now = ok (answer, s') → Kept now s')
    {a b : stackOn! lm im} {u u' : V} (ran : Stack.drain_link_up lm.mem im.mem upper a u = ok (b, u'))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  have drain : ∀ {l i w r} {now : U64}, StackEffect.DrainRun (lm := lm) (im := im) upper now l i w r →
      Kept now l → Kept now r.1 := by
    intro l i w r now run
    induction run with
    | stop pull => exact fun h => pulls h pull
    | taken pull _ _ ih => exact fun h => ih (pulls h pull)
    | up pull _ _ _ _ _ ih => exact fun h => ih (pulls h pull)
  obtain ⟨clock, _, drained⟩ := drain_link_up_drains ran
  exact clock ▸ drain drained ready

/-- A pull takes Link's notices to IP, or there is none and Link has no timer due. -/
theorem pull_drains {a b : stackOn! lm im} {u u' : V} {linked} (ran : Stack.pull lm.mem im.mem upper a u = ok (linked, b, u')) :
    (∃ told, Stack.drain_link_up lm.mem im.mem upper a u = ok (b, told)) ∨
      b = a ∧ a.link.owed_up_len = 0#usize ∧ a.last_now.val < a.link_due.val := by
  unfold Stack.pull at ran
  obtain ⟨⟨_, _⟩, branch, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  pop ran
  cases (Library.ok_pair_inj ran).2
  split at branch
  · exact .inl ⟨_, branch⟩
  · rename_i idle
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at idle
    exact .inr ⟨(Library.ok_pair_inj branch).1.symm, UScalar.eq_of_val_eq (by have := idle.1; scalar_tac),
      Nat.lt_of_not_le idle.2⟩

theorem pull_keeps_link
    (pulls : ∀ {s now answer s'}, Kept now s → lm.takes.pull s now = ok (answer, s') → Kept now s')
    {a b : stackOn! lm im} {u u' : V} {linked}
    (ran : Stack.pull lm.mem im.mem upper a u = ok (linked, b, u')) (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  rcases pull_drains ran with ⟨_, drained⟩ | ⟨rfl, -⟩
  · exact drain_link_up_keeps_link pulls drained ready
  · exact ready

/-- After its pull the maintenance leaves Link and IP alone. -/
theorem maintenance_now_pulls {a b : stackOn! lm im} {u u' : V} {changed}
    (ran : Stack.poll_maintenance_now lm.mem im.mem upper a u = ok (changed, b, u')) :
    ∃ linked pulled told, Stack.pull lm.mem im.mem upper a u = ok (linked, pulled, told) ∧ b.link = pulled.link ∧ b.ip = pulled.ip ∧
      b.last_now = pulled.last_now := by
  unfold Stack.poll_maintenance_now at ran
  obtain ⟨⟨_, s1, _⟩, pulled, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, synced, ran⟩ := Library.bind_ok_inv ran
  cases (Prod.mk.inj (Library.ok_pair_inj ran).2).1
  refine ⟨_, s1, _, pulled, ?_⟩
  unfold Stack.sync6 at synced
  pop synced
  split at synced
  · cases (Library.ok_pair_inj synced).2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, copied, synced⟩ := Library.bind_ok_inv synced
    cases (Library.ok_pair_inj synced).2
    have ⟨link, ip, _, clock, _⟩ := copied_preserves_layers copied
    exact ⟨link, ip, clock⟩

/-- The maintenance every poll runs, with or without transports. -/
theorem maintenance_now_keeps_link
    (pulls : ∀ {s now answer s'}, Kept now s → lm.takes.pull s now = ok (answer, s') → Kept now s')
    {a b : stackOn! lm im} {u u' : V} {changed}
    (ran : Stack.poll_maintenance_now lm.mem im.mem upper a u = ok (changed, b, u')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  obtain ⟨_, _, _, pulled, link, -, clock⟩ := maintenance_now_pulls ran
  rw [link, clock]
  exact pull_keeps_link pulls pulled ready

end Upper

variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The part of a poll that pulls runs the maintenance; the rest of it is above the stack. -/
theorem pull_phase_maintained {s s' : ifaceOn! lm im} {ss after : Socks} {quiet : Bool}
    (ran : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (quiet, s', after)) :
    ∃ changed told, Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) s.stack ss = ok (changed, s'.stack, told) := by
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

theorem pull_phase_keeps_link
    (pulls : ∀ {s now answer s'}, Kept now s → lm.takes.pull s now = ok (answer, s') → Kept now s')
    {s s' : ifaceOn! lm im} {ss after : Socks} {quiet : Bool}
    (ran : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (quiet, s', after)) (ready : Kept s.stack.last_now s.stack.link) :
    Kept s'.stack.last_now s'.stack.link :=
  have ⟨_, _, maintained⟩ := pull_phase_maintained ran
  maintenance_now_keeps_link pulls maintained ready

theorem acquiring_link {a b : stackOn! lm im} {active : Bool} (ran : Stack.set_acquiring4 lm.mem im.mem a active = ok b) :
    b.link = a.link := by
  unfold Stack.set_acquiring4 at ran
  split at ran <;> (pop ran; cases Library.ok_inj ran; rfl)

private theorem receive_frames_keeps_link (K : LinkKeeps Kept) {isIp acquiring : Bool} {s next : ifaceOn! lm im}
    {tick : fictionet_core.Time} {d d' : D} {before after : Socks} {received : Bool}
    (ran : iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem driver tcp udp s tick d before =
      ok (received, next, d', after)) (ready : Kept s.stack.last_now s.stack.link) : Kept next.stack.last_now next.stack.link := by
  have loop : ∀ {s0 : ifaceOn! lm im} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res → Kept s0.stack.last_now s0.stack.link →
      Kept res.2.1.stack.last_now res.2.1.stack.link := by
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

/-- What Link's calls keep, the steps of an egress loop keep. -/
theorem LinkSends.steps (K : LinkSends Kept) :
    EgressLoopKeep (fun (s : ifaceOn! lm im) _ => Kept s.stack.last_now s.stack.link) driver now tcp udp where
  tcp_step := tcp_step_keeps_link K.toLinkSendKeeps
  udp_step := udp_step_keeps_link K.toLinkSendKeeps
  lower_step := lower_step_keeps_link K.toLinkDrains
  clocks clocked kept := by obtain ⟨linked, -, -⟩ := clocked; exact K.advance kept linked
  between := id
  settle settles kept := by rw [settles.beside]; exact kept
  place := (·.keeps_link K.want)
  lookups := fun ⟨_, _, same, _⟩ kept => same ▸ kept

theorem egress_loop_keeps_link (K : LinkSends Kept) {isIp udpEmpty : Bool} {start out : State}
    {before changed : Bool} (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    Kept start.ifaceState.stack.last_now start.ifaceState.stack.link →
      Kept out.ifaceState.stack.last_now out.ifaceState.stack.link :=
  K.steps.loop (pull_phase_keeps_link K.pull) run

theorem resume_keeps_link (K : LinkSends Kept) {isIp : Bool} {start out : State}
    (run : ResumeRun driver now tcp udp isIp start out) :
    Kept start.ifaceState.stack.last_now start.ifaceState.stack.link →
      Kept out.ifaceState.stack.last_now out.ifaceState.stack.link :=
  K.steps.resume (pull_phase_keeps_link K.pull) run

variable {P : lm.State → Prop}

/-- The settings and the clock, with which a poll begins. -/
private theorem cfg_ready (K : LinkKeepsAll P) {s timed cfg : ifaceOn! lm im} {timestamp eff}
    (advance : iface.InterfaceOf.advance_time lm.mem im.mem s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg)
    (ready : P s.stack.link) : P cfg.stack.link := by
  refine routes_due_keeps_link K routes ?_
  rw [advance_time_link advance]
  exact ready

/-- The public poll. -/
theorem poll_keeps_link (K : LinkKeepsAll P) {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : P start.ifaceState.stack.link) :
    P out.ifaceState.stack.link := by
  obtain ⟨input, mid, _, _, prepared, egress, _, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  rw [← same]
  refine egress_loop_keeps_link K.toLinkSends egress ?_
  obtain ⟨_, _, cfg, _, advance, routes, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have configured := cfg_ready K advance routes ready
  cases rest with
  | regular firstPull rx pull =>
    exact pull_phase_keeps_link K.pull pull (receive_frames_keeps_link K.toLinkKeeps rx
      (pull_phase_keeps_link K.pull firstPull configured))
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    have first := pull_phase_keeps_link K.pull firstPull configured
    refine pull_phase_keeps_link K.pull lastPull ?_
    rw [acquiring_link clear]
    refine receive_frames_keeps_link K.toLinkKeeps rx ?_
    rw [acquiring_link acquire]
    exact first

theorem poll_egress_keeps_link (K : LinkKeepsAll P) {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : P start.ifaceState.stack.link) :
    P out.ifaceState.stack.link := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, routes, entered, _, _, loop, _, _, final⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  rw [final]
  dsimp only
  refine egress_loop_keeps_link K.toLinkSends loop ?_
  have configured := cfg_ready K advance routes ready
  cases entered with
  | matched _ pull => exact pull_phase_keeps_link K.pull pull configured
  | regular _ _ _ pull => exact pull_phase_keeps_link K.pull pull configured
  | acquiring _ _ _ _ _ pull _ => exact pull_phase_keeps_link K.pull pull configured

theorem poll_ingress_single_keeps_link (K : LinkKeepsAll P) {start out : State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (ready : P start.ifaceState.stack.link) :
    P out.ifaceState.stack.link := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have configured := cfg_ready K advance routes ready
  have first : P asked.ifaceState.stack.link := by
    cases entry with
    | matched _ pull => exact pull_phase_keeps_link K.pull pull configured
    | regular _ _ _ pull => exact pull_phase_keeps_link K.pull pull configured
    | acquiring _ _ _ pull _ => exact pull_phase_keeps_link K.pull pull configured
  cases receive with
  | empty _ => exact first
  | @frame _ _ _ entered delivered cleared _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull _ _ =>
    refine pull_phase_keeps_link K.pull pull ?_
    change P cleared.link
    have into : P entered.link := by
      split at enter
      · rw [acquiring_link enter]; exact first
      · cases Library.ok_inj enter; exact first
    have got := deliver_frame_keeps_link K.toLinkKeeps deliver into
    split at leave
    · rw [acquiring_link leave]; exact got
    · cases Library.ok_inj leave; exact got

theorem tell_ip_addrs_keeps_link (K : LinkKeepsAll P) {before after : ifaceOn! lm im}
    {ss ss' : Socks} (run : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp before ss = ok (after, ss'))
    (ready : P before.stack.link) : P after.stack.link := by
  obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran run
  exact pull_phase_keeps_link K.pull pull ready

#print axioms poll_keeps_link
#print axioms poll_egress_keeps_link
#print axioms poll_ingress_single_keeps_link
#print axioms tell_ip_addrs_keeps_link

end StackGlue.Poll
