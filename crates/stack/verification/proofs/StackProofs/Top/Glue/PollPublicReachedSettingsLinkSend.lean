import LinkLayer.Top.Resolving
import StackProofs.Top.Glue.PollLinkKeeps
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollEgressFrameLower
import FictionetStack
import StackProofs.Effect.Iface.TurnBack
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
open _root_.Ip.Calls (IpMemory)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {im : IpMemory} {first : Prop} {Kept Asked : U64 → lm.State → Prop}

theorem sync_link_due_keeps_link {a b : stackOn! lm im} (ran : Stack.sync_link_due lm.mem im.mem a = ok b) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  obtain ⟨link, _, clock⟩ := StackEffect.sync_link_due_frame ran
  rw [link, clock]
  exact ready

/-- A lookup put off may take its place: Link is asked as in a step of a transport. -/
theorem _root_.StackEffect.Tx.PlaceTaken.keeps_link {a b : stackOn! lm im} (taken : StackEffect.Tx.PlaceTaken a b)
    (asked : ∀ {link request next}, Kept a.last_now link → lm.layer.want link a.last_now request = ok next → Kept a.last_now next)
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  cases taken with
  | none => exact ready
  | @asked hop link lookup_at _ _ want due =>
    have kept := asked (request := ⟨.V6 hop, 0#u32, 0#u8⟩) ready want
    exact sync_link_due_keeps_link (a := { a with link, lookup_at }) due kept

private theorem asked_link (K : LinkSendLeads first Kept Asked) {a asked b : stackOn! lm im} {request answer link}
    (asks : StackEffect.Tx.ask a a.last_now request = ok asked) (turn : first → a.lookups ≠ .Now)
    (told : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem asked.link request =
      ok (answer, link))
    (due : Stack.sync_link_due lm.mem im.mem { asked with link } = ok b) (ready : Kept a.last_now a.link) :
    Asked b.last_now b.link := by
  refine sync_link_due_keeps_link due ?_
  change Asked asked.last_now link
  rw [resolving_v6_same told, show asked.last_now = a.last_now by rw [StackEffect.Tx.ask_frame asks]]
  exact StackEffect.Tx.ask_link asks (K.none ready) fun _ unknown => K.want ready (unknown ∘ turn)

theorem prepare_link_keeps_link (K : LinkDrains Kept)
    {a b : stackOn! lm im} {plan} (ran : tx.Stack.prepare_link lm.mem im.mem a = ok (plan, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  unfold tx.Stack.prepare_link at ran
  obtain ⟨⟨next, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨mid, due, ran⟩ := Library.bind_ok_inv ran
  have kept : Kept mid.last_now mid.link := sync_link_due_keeps_link due (K.prepare ready prepared)
  cases next with
  | none => cases (Library.ok_pair_inj ran).2; exact kept
  | some _ => dsimp only at ran; split at ran <;> (cases (Library.ok_pair_inj ran).2; exact kept)

theorem prepare_ip_keeps_link (K : LinkDrains Kept) {a b : stackOn! lm im} {step}
    (ran : tx.Stack.prepare_ip lm.mem im.mem a = ok (step, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  obtain ⟨kept, clock⟩ := StackEffect.Tx.prepare_ip_link (P := Kept a.last_now) ran ready (K.header ready) K.want_retry
  rw [clock]
  exact kept

private theorem prepare_lower_ip (K : LinkDrains Kept)
    {a b : stackOn! lm im} {step} (ran : tx.Stack.prepare_lower_ip lm.mem im.mem a = ok (step, b))
    (ready : Kept a.last_now a.link) : Kept b.last_now b.link := by
  unfold tx.Stack.prepare_lower_ip at ran
  obtain ⟨⟨o, s1⟩, ip, ran⟩ := Library.bind_ok_inv ran
  have first := prepare_ip_keeps_link K ip ready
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
    {a b : stackOn! lm im} {step} (ran : tx.Stack.prepare_lower lm.mem im.mem a = ok (step, b))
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
    {a b : stackOn! lm im} {step out out'} (ran : tx.Stack.emit_lower lm.mem im.mem a step out = ok (b, out'))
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

theorem lower_step_keeps_link {D : Type} (K : LinkDrains Kept) {a b : stackOn! lm im} {driver : device.Device D} {now : fictionet_core.Time} {dev dev' : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver a now dev = ok (went, b, dev')) (ready : Kept a.last_now a.link) :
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
      have sent := emit_lower_keeps_link K emitted first
      exact sent

/-- The clock of the calls is no matter of theirs. -/
private theorem clock_keeps (tick : U64) : LinkDrains (lm := lm) fun now _ => now = tick :=
  ⟨fun same _ => same, fun same _ => same, fun same _ => same, fun same _ => same, fun same _ => same, fun same _ => same⟩

theorem prepare_lower_keeps_last_now {s mid : stackOn! lm im} {step : Option tx.LowerStep}
    (ran : tx.Stack.prepare_lower lm.mem im.mem s = ok (step, mid)) : mid.last_now = s.last_now :=
  prepare_lower_keeps_link (clock_keeps _) ran rfl

theorem lower_step_keeps_last_now {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {s next : stackOn! lm im}
    {dev nextDev : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, nextDev)) :
    next.last_now = s.last_now :=
  lower_step_keeps_link (clock_keeps _) step rfl

section Tcp

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}

theorem prepare_tcp_ip_keeps_link {a b : stackOn! lm im} {host host' step}
    (ran : tx.Stack.prepare_tcp_ip lm.mem im.mem mem a host = ok (step, b, host')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareTcpIp.of_run ran <;> exact ready

/-- Where it has a frame to emit, no lookup was made. -/
theorem prepare_tcp_eth_leads_link (K : LinkSendLeads first Kept Asked) {a b : stackOn! lm im} {host host' step}
    (turn : first → a.lookups ≠ .Now) (ran : tx.Stack.prepare_tcp_eth lm.mem im.mem mem a host = ok (step, b, host'))
    (ready : Kept a.last_now a.link) :
    Asked b.last_now b.link ∧ ∀ plan, step = .Emit plan → Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareTcpEth.of_run ran with
  | idle _ | later _ _ _ _ | never _ _ _ | inside _ _ _ => exact ⟨K.none ready, nofun⟩
  | @emit _ _ _ _ l _ _ _ _ sent _ _ =>
    have sent : Kept a.last_now l := K.send_to ready sent
    exact ⟨K.none sent, fun _ _ => sent⟩
  | @unresolved _ _ _ _ l _ _ _ sent waits =>
    have sent : Kept a.last_now l := K.send_to ready sent
    cases waits with
    | waits asks told _ due _ => exact ⟨(asked_link K asks turn told due sent :), nofun⟩
  | @refused _ _ _ _ l _ _ _ _ sent _ _ =>
    have sent : Kept a.last_now l := K.send_to ready sent
    exact ⟨K.none sent, nofun⟩

theorem emit_tcp_ip_keeps_link {a b : stackOn! lm im} {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_ip lm.mem im.mem mem a host plan out = ok (b, host', out')) (ready : Kept a.last_now a.link) :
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

theorem emit_tcp_eth_keeps_link (K : LinkSendLeads first Kept Asked) {a b : stackOn! lm im} {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_eth lm.mem im.mem mem a host plan out = ok (b, host', out')) (ready : Kept a.last_now a.link) :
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

theorem prepare_udp_ip_keeps_link {a b : stackOn! lm im} {layer layer' step}
    (ran : tx.Stack.prepare_udp_ip lm.mem im.mem mem a layer = ok (step, b, layer')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareUdpIp.of_run ran <;> exact ready

/-- Where it has a frame to emit, no lookup was made. -/
theorem prepare_udp_eth_leads_link (K : LinkSendLeads first Kept Asked) {a b : stackOn! lm im} {layer layer' step}
    (turn : first → a.lookups ≠ .Now) (ran : tx.Stack.prepare_udp_eth lm.mem im.mem mem a layer = ok (step, b, layer'))
    (ready : Kept a.last_now a.link) :
    Asked b.last_now b.link ∧ ∀ plan, step = .Emit plan → Kept b.last_now b.link := by
  cases StackEffect.Tx.PrepareUdpEth.of_run ran with
  | idle _ | later _ _ _ _ | never _ _ _ | inside _ _ _ => exact ⟨K.none ready, nofun⟩
  | @emit _ _ _ _ _ l _ _ _ _ sent _ _ =>
    have sent : Kept a.last_now l := K.send_to ready sent
    exact ⟨K.none sent, fun _ _ => sent⟩
  | @unresolved _ _ _ _ _ l _ _ _ sent waits =>
    have sent : Kept a.last_now l := K.send_to ready sent
    cases waits with
    | waits asks told _ due _ => exact ⟨(asked_link K asks turn told due sent :), nofun⟩
  | @refused _ _ _ _ _ l _ _ _ _ sent _ _ =>
    have sent : Kept a.last_now l := K.send_to ready sent
    exact ⟨K.none sent, nofun⟩

theorem emit_udp_ip_keeps_link {a b : stackOn! lm im} {layer layer' plan out out'}
    (ran : tx.Stack.emit_udp_ip lm.mem im.mem mem a layer plan out = ok (b, layer', out')) (ready : Kept a.last_now a.link) :
    Kept b.last_now b.link := by
  unfold tx.Stack.emit_udp_ip at ran
  dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran
    cases (Library.ok_pair_inj ran).1; exact ready
  · cases (Library.ok_pair_inj ran).1; exact ready

theorem emit_udp_eth_keeps_link (K : LinkSendLeads first Kept Asked) {a b : stackOn! lm im} {layer layer' plan out out'}
    (ran : tx.Stack.emit_udp_eth lm.mem im.mem mem a layer plan out = ok (b, layer', out')) (ready : Kept a.last_now a.link) :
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

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : fictionet_core.Time}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem tcp_step_leads_link (K : LinkSendLeads first Kept Asked)
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (turn : first → s.stack.lookups ≠ .Now)
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : Kept s.stack.last_now s.stack.link) : Asked s'.stack.last_now s'.stack.link := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have before := prepare_tcp_ip_keeps_link prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact K.none before
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackTcp.of_run turned).beside
      exact K.none before
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.last_now s1.link := by
        cases StackEffect.Tx.SendTcpIp.of_run sent with
        | refused _ =>
          exact before
        | sent _ emitted _ =>
          exact (emit_tcp_ip_keeps_link emitted before :)
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact K.none second)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have before := prepare_tcp_eth_leads_link K turn prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact before.1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackTcp.of_run turned).beside
      exact before.1
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.last_now s1.link := by
        cases StackEffect.Tx.SendTcpEth.of_run sent with
        | refused _ => exact before.2 _ rfl
        | sent _ emitted _ => exact (emit_tcp_eth_keeps_link K emitted (before.2 _ rfl) :)
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact K.none second)

theorem udp_step_leads_link (K : LinkSendLeads first Kept Asked)
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (turn : first → s.stack.lookups ≠ .Now)
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set'))
    (ready : Kept s.stack.last_now s.stack.link) : Asked s'.stack.last_now s'.stack.link := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have before := prepare_udp_ip_keeps_link prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact K.none before
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackUdp.of_run turned).beside
      exact K.none before
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.last_now s1.link := by
        cases StackEffect.Tx.SendUdpIp.of_run sent with
        | refused _ =>
          exact before
        | sent _ emitted _ =>
          exact (emit_udp_ip_keeps_link emitted before :)
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact K.none second)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have before := prepare_udp_eth_leads_link K turn prepared ready
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact before.1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨_, _, _, rfl⟩ := (StackEffect.Iface.TurnBackUdp.of_run turned).beside
      exact before.1
    | Emit _ =>
      obtain ⟨⟨_, s1, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      have second : Kept s1.last_now s1.link := by
        cases StackEffect.Tx.SendUdpEth.of_run sent with
        | refused _ => exact before.2 _ rfl
        | sent _ emitted _ => exact (emit_udp_eth_keeps_link K emitted (before.2 _ rfl) :)
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact K.none second)

theorem tcp_step_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    Kept s.stack.last_now s.stack.link → Kept s'.stack.last_now s'.stack.link :=
  tcp_step_leads_link K.leads nofun step

theorem udp_step_keeps_link (K : LinkSendKeeps Kept)
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    Kept s.stack.last_now s.stack.link → Kept s'.stack.last_now s'.stack.link :=
  udp_step_leads_link K.leads nofun step

end Steps

end StackGlue.Poll
