import StackProofs.Top.Glue.PollLinkKeeps
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollEgressFrameLower
import FictionetStack
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # Sending is a sequence of link calls

Every transmit function of the stack, for TCP, UDP and the lower layers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize} {Kept : U64 → ArrayLink → Prop}

theorem sync_link_due_keeps_link {a b : Stack R MB} (ran : Stack.sync_link_due a = ok b) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  obtain ⟨link, _, clock⟩ := StackEffect.sync_link_due_frame ran
  rw [link, clock]
  exact ready

private theorem resolving {a b : ArrayLink} {request answer}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem a request = ok (answer, b)) :
    b = a := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at ran
  split at ran
  · exact (Library.ok_pair_inj ran).2.symm
  · pop ran; pop ran; exact (Library.ok_pair_inj ran).2.symm

theorem prepare_link_keeps_link (K : LinkDrains Kept)
    {a b : Stack R MB} {plan} (ran : tx.Stack.prepare_link a = ok (plan, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  unfold tx.Stack.prepare_link at ran
  obtain ⟨⟨next, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨mid, due, ran⟩ := Library.bind_ok_inv ran
  have kept : Kept mid.last_now mid.link := sync_link_due_keeps_link due (K.prepare ready prepared)
  cases next with
  | none => cases (Library.ok_pair_inj ran).2; exact kept
  | some _ => dsimp only at ran; split at ran <;> (cases (Library.ok_pair_inj ran).2; exact kept)

private theorem prepare_ip (K : LinkDrains Kept) {a b : Stack R MB} {step} (ran : tx.Stack.prepare_ip a = ok (step, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  rw [StackEffect.Tx.prepare_ip_eq] at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases unit with
  | none => cases (Library.ok_pair_inj ran).2; exact ready
  | some unit =>
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨s, l⟩, headed, ran⟩ := Library.bind_ok_inv ran
    have first := K.header ready headed
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, decided, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    refine sync_link_due_keeps_link due ?_
    cases s with
    | Now _ =>
      pop decided; pop decided
      cases (Prod.mk.inj (Library.ok_inj decided)).1; exact first
    | Later =>
      obtain ⟨_, asked, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      rcases StackEffect.Tx.askRetry_ran asked with ⟨_, want, rfl⟩ | ⟨rfl, _⟩
      · exact K.want_retry first want
      · exact first
    | Never _ =>
      pop decided
      cases (Prod.mk.inj (Library.ok_inj decided)).1; exact first

private theorem prepare_lower_ip (K : LinkDrains Kept)
    {a b : Stack R MB} {step} (ran : tx.Stack.prepare_lower_ip a = ok (step, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  unfold tx.Stack.prepare_lower_ip at ran
  obtain ⟨⟨o, s1⟩, ip, ran⟩ := Library.bind_ok_inv ran
  have first := prepare_ip K ip ready
  simp only [Std.uncurry_apply_pair] at ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).2; exact first
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj ran).2; exact first
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, link, ran⟩ := Library.bind_ok_inv ran
      have second := prepare_link_keeps_link K link first
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨s3, waits, ran⟩ := Library.bind_ok_inv ran
      have third : Kept s3.last_now s3.link := by
        cases retry with
        | none => cases Library.ok_inj waits; exact second
        | some retry1 =>
          obtain ⟨⟨s4, _⟩, woke, waits⟩ := Library.bind_ok_inv waits
          simp only [Std.uncurry_apply_pair] at waits
          have same : s4 = s2 := by
            split at woke
            · pop woke
              split at woke
              · pop woke; pop woke; exact (Library.ok_pair_inj woke).1.symm
              · exact (Library.ok_pair_inj woke).1.symm
            · exact (Library.ok_pair_inj woke).1.symm
          pop waits
          cases Library.ok_inj waits
          change Kept s4.last_now s4.link
          rw [same]
          exact second
      cases next <;> (cases (Library.ok_pair_inj ran).2; exact third)

theorem prepare_lower_keeps_link (K : LinkDrains Kept)
    {a b : Stack R MB} {step} (ran : tx.Stack.prepare_lower a = ok (step, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  unfold tx.Stack.prepare_lower at ran
  obtain ⟨drain, _, ran⟩ := Library.bind_ok_inv ran
  cases drain with
  | true =>
    simp only [↓reduceIte] at ran
    unfold tx.Stack.prepare_lower_link at ran
    obtain ⟨⟨o, _⟩, link, ran⟩ := Library.bind_ok_inv ran
    have first := prepare_link_keeps_link K link ready
    cases o with
    | none =>
      simp only [Std.uncurry_apply_pair] at ran
      pop ran
      split at ran
      · exact prepare_lower_ip K ran first
      · pop ran; cases (Library.ok_pair_inj ran).2; exact first
    | some _ => cases (Library.ok_pair_inj ran).2; exact first
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨l, advance, ran⟩ := Library.bind_ok_inv ran
    have first : Kept a.last_now l := K.advance ready advance
    pop ran
    split at ran
    · exact prepare_lower_ip K ran first
    · pop ran; cases (Library.ok_pair_inj ran).2; exact first

theorem emit_lower_keeps_link (K : LinkDrains Kept)
    {a b : Stack R MB} {step out out'} (ran : tx.Stack.emit_lower a step out = ok (b, out'))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  unfold tx.Stack.emit_lower at ran
  cases step with
  | Link plan =>
    unfold tx.Stack.emit_link at ran
    dsimp only at ran
    split at ran
    · pop2 ran
      obtain ⟨⟨_, _⟩, emitted, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      pop ran; pop ran
      obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).1
      exact sync_link_due_keeps_link due (K.emit ready emitted)
    · cases (Library.ok_pair_inj ran).1; exact ready
  | Ip plan =>
    unfold tx.Stack.emit_ip at ran
    dsimp only at ran
    split at ran
    · pop2 ran; pop2 ran; pop2 ran
      obtain ⟨⟨_, _⟩, wrapped, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      pop ran
      obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).1
      exact sync_link_due_keeps_link due (K.wrap ready wrapped)
    · cases (Library.ok_pair_inj ran).1; exact ready

theorem lower_step_keeps_link {D : Type} (K : LinkDrains Kept) {a b : Stack R MB} {driver : device.Device D} {now : time.Instant} {dev dev' : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver a now dev = ok (went, b, dev')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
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

/-- The clock of the calls is no matter of theirs. -/
private theorem clock_keeps (tick : U64) : LinkDrains fun now _ => now = tick :=
  ⟨fun same _ => same, fun same _ => same, fun same _ => same, fun same _ => same, fun same _ => same, fun same _ => same⟩

theorem prepare_lower_keeps_last_now {s mid : Stack R MB} {step : Option tx.LowerStep}
    (ran : tx.Stack.prepare_lower s = ok (step, mid)) : mid.last_now = s.last_now :=
  prepare_lower_keeps_link (clock_keeps _) ran rfl

theorem lower_step_keeps_last_now {D : Type} {driver : device.Device D} {now : time.Instant} {s next : Stack R MB}
    {dev nextDev : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, next, nextDev)) :
    next.last_now = s.last_now :=
  lower_step_keeps_link (clock_keeps _) step rfl

section Tcp

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}

theorem prepare_tcp_ip_keeps_link {a b : Stack R MB} {host host' step}
    (ran : tx.Stack.prepare_tcp_ip mem a host = ok (step, b, host')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareTcpIp.of_run ran <;> exact ready

theorem prepare_tcp_eth_keeps_link (K : LinkSendKeeps Kept) {a b : Stack R MB} {host host' step}
    (ran : tx.Stack.prepare_tcp_eth mem a host = ok (step, b, host')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareTcpEth.of_run ran with
  | idle _ | later _ _ _ _ | never _ _ _ => exact ready
  | @emit _ _ _ _ l _ _ _ _ sent _ _ =>
    have first : Kept a.last_now l := K.send_to ready sent
    exact first
  | @unresolved _ _ _ _ l _ _ _ sent waits =>
    have first : Kept a.last_now l := K.send_to ready sent
    cases waits with
    | waits want asked _ due _ =>
      have second := K.want first want
      rw [← resolving asked] at second
      have third := sync_link_due_keeps_link (Kept := Kept) due
      exact third second
  | @refused _ _ _ _ l _ _ _ _ sent _ _ =>
    have first : Kept a.last_now l := K.send_to ready sent
    exact first

theorem emit_tcp_ip_keeps_link {a b : Stack R MB} {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_ip mem a host plan out = ok (b, host', out')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  unfold tx.Stack.emit_tcp_ip at ran
  dsimp only at ran
  split at ran
  · pop2 ran
    split at ran
    · pop2 ran; pop2 ran; pop2 ran; pop2 ran
      cases (Library.ok_pair_inj ran).1; exact ready
    · cases (Library.ok_pair_inj ran).1; exact ready
  · cases (Library.ok_pair_inj ran).1; exact ready

theorem emit_tcp_eth_keeps_link (K : LinkSendKeeps Kept) {a b : Stack R MB} {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_eth mem a host plan out = ok (b, host', out')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  unfold tx.Stack.emit_tcp_eth at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨s1, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have first : Kept s1.last_now s1.link := by
      split at wrote
      · pop2 wrote; pop wrote; pop wrote; pop2 wrote; pop wrote; pop wrote; pop2 wrote; pop wrote; pop wrote
        cases (Library.ok_pair_inj wrote).1; exact ready
      · pop2 wrote
        obtain ⟨⟨_, _⟩, wrapped, wrote⟩ := Library.bind_ok_inv wrote
        simp only [Std.uncurry_apply_pair] at wrote
        obtain ⟨_, due, wrote⟩ := Library.bind_ok_inv wrote
        cases (Library.ok_pair_inj wrote).1
        exact sync_link_due_keeps_link due (K.wrap_resolved ready wrapped)
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact first
    · cases (Library.ok_pair_inj ran).1; exact first
  · cases (Library.ok_pair_inj ran).1; exact ready

end Tcp

section Udp

variable {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}

theorem prepare_udp_ip_keeps_link {a b : Stack R MB} {layer layer' step}
    (ran : tx.Stack.prepare_udp_ip mem a layer = ok (step, b, layer')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareUdpIp.of_run ran <;> exact ready

theorem prepare_udp_eth_keeps_link (K : LinkSendKeeps Kept) {a b : Stack R MB} {layer layer' step}
    (ran : tx.Stack.prepare_udp_eth mem a layer = ok (step, b, layer')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareUdpEth.of_run ran with
  | idle _ | later _ _ _ _ | never _ _ _ => exact ready
  | @emit _ _ _ _ _ l _ _ _ _ sent _ _ =>
    have first : Kept a.last_now l := K.send_to ready sent
    exact first
  | @unresolved _ _ _ _ _ l _ _ _ sent waits =>
    have first : Kept a.last_now l := K.send_to ready sent
    cases waits with
    | waits want asked _ due _ =>
      have second := K.want first want
      rw [← resolving asked] at second
      have third := sync_link_due_keeps_link (Kept := Kept) due
      exact third second
  | @refused _ _ _ _ _ l _ _ _ _ sent _ _ =>
    have first : Kept a.last_now l := K.send_to ready sent
    exact first

theorem emit_udp_ip_keeps_link {a b : Stack R MB} {layer layer' plan out out'}
    (ran : tx.Stack.emit_udp_ip mem a layer plan out = ok (b, layer', out')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  unfold tx.Stack.emit_udp_ip at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran
    cases (Library.ok_pair_inj ran).1; exact ready
  · cases (Library.ok_pair_inj ran).1; exact ready

theorem emit_udp_eth_keeps_link (K : LinkSendKeeps Kept) {a b : Stack R MB} {layer layer' plan out out'}
    (ran : tx.Stack.emit_udp_eth mem a layer plan out = ok (b, layer', out')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  unfold tx.Stack.emit_udp_eth at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨l, _⟩, wrapped, ran⟩ := Library.bind_ok_inv ran
    have first : Kept a.last_now l := K.wrap_resolved ready wrapped
    simp only [Std.uncurry_apply_pair] at ran
    pop2 ran
    obtain ⟨s1, due, ran⟩ := Library.bind_ok_inv ran
    have second : Kept s1.last_now s1.link := by
      split at due
      · exact sync_link_due_keeps_link due first
      · cases Library.ok_inj due; exact first
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact second
    · cases (Library.ok_pair_inj ran).1; exact second
  · cases (Library.ok_pair_inj ran).1; exact ready

end Udp

section Steps

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem tcp_step_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : Kept s.stack.last_now s.stack.link) : Kept s'.stack.last_now s'.stack.link := by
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
      have second : Kept s1.last_now s1.link := by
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
      have second : Kept s1.last_now s1.link := by
        cases StackEffect.Tx.SendTcpEth.of_run sent with
        | refused _ => exact first
        | sent _ emitted _ => exact emit_tcp_eth_keeps_link K emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)

theorem udp_step_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : Kept s.stack.last_now s.stack.link) : Kept s'.stack.last_now s'.stack.link := by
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
      have second : Kept s1.last_now s1.link := by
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
      have second : Kept s1.last_now s1.link := by
        cases StackEffect.Tx.SendUdpEth.of_run sent with
        | refused _ => exact first
        | sent _ emitted _ => exact emit_udp_eth_keeps_link K emitted first
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact second)

end Steps

end StackGlue.Poll
