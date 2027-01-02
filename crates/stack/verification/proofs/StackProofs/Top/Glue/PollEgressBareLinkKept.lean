import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_step
import StackProofs.Effect.Iface.TurnBack
import FictionetStack.Groups.iface_InterfaceOf
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpIp

/-! # A transport's step on bare IP does not touch Link -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

private theorem emit_tcp_ip_link {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s s' : stackOn! lm im}
    {host host' plan out out'} (ran : tx.Stack.emit_tcp_ip lm.mem im.mem mem s host plan out = ok (s', host', out')) :
    s'.link = s.link := by
  unfold tx.Stack.emit_tcp_ip at ran
  dsimp only at ran
  split at ran
  · pop2 ran
    split at ran
    · iterate 4 pop2 ran
      cases Library.ok_inj ran; rfl
    · cases Library.ok_inj ran; rfl
  · cases Library.ok_inj ran; rfl

private theorem emit_udp_ip_link {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {s s' : stackOn! lm im}
    {host host' plan out out'} (ran : tx.Stack.emit_udp_ip lm.mem im.mem mem s host plan out = ok (s', host', out')) :
    s'.link = s.link := by
  unfold tx.Stack.emit_udp_ip at ran
  dsimp only at ran
  split at ran
  · iterate 4 pop2 ran
    cases Library.ok_inj ran; rfl
  · cases Library.ok_inj ran; rfl

theorem tcp_step_bare_link {now : fictionet_core.Time} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (ran : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    s'.stack.link = s.stack.link := by
  unfold iface.egress.InterfaceOf.tcp_step at ran
  simp only [↓reduceIte] at ran
  obtain ⟨⟨plan, ready, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have same : ready.link = s.stack.link := by cases StackEffect.Tx.PrepareTcpIp.of_run prepared <;> rfl
  cases plan with
  | None | Retry => cases Library.ok_inj ran; exact same
  | Local _ =>
    obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    cases StackEffect.Iface.TurnBackTcp.of_run turned with
    | full => exact same
    | sent _ _ emitted => cases emitted; exact same
  | Emit _ =>
    obtain ⟨⟨sent, _, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
    refine Eq.trans ?_ same
    cases StackEffect.Tx.SendTcpIp.of_run send with
    | refused => cases Library.ok_inj ran; rfl
    | sent _ emitted => cases Library.ok_inj ran; exact (emit_tcp_ip_link emitted :)

theorem udp_step_bare_link {now : fictionet_core.Time} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (ran : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    s'.stack.link = s.stack.link := by
  unfold iface.egress.InterfaceOf.udp_step at ran
  simp only [↓reduceIte] at ran
  obtain ⟨⟨plan, ready, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have same : ready.link = s.stack.link := by cases StackEffect.Tx.PrepareUdpIp.of_run prepared <;> rfl
  cases plan with
  | None | Retry => cases Library.ok_inj ran; exact same
  | Local _ =>
    obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    cases StackEffect.Iface.TurnBackUdp.of_run turned with
    | full | waits => exact same
    | sent _ _ emitted => cases emitted; exact same
  | Emit _ =>
    obtain ⟨⟨sent, _, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
    refine Eq.trans ?_ same
    cases StackEffect.Tx.SendUdpIp.of_run send with
    | refused => cases Library.ok_inj ran; rfl
    | sent _ emitted => cases Library.ok_inj ran; exact (emit_udp_ip_link emitted :)

#print axioms tcp_step_bare_link
#print axioms udp_step_bare_link

end StackGlue.Poll
