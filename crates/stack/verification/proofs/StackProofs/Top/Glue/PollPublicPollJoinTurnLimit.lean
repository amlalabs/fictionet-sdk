import LinkLayer.Top.SendAnyLimit
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Iface.TurnBack

/-! # A transport turn reads neither the receive limit nor the generation

Each native function of a transport turn gives, with any receive limit and any
generation of the settings, the result it gives with others, and the stack it returns
has the two it came with. The model reads Link without the limit, so this moves a native
turn to the Link of the model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll.TurnLimit

variable {im : IpMemory}

/-- The stack `s` with the receive limit `d.1` on its link and the generation `d.2`. -/
def limited (d : Usize × U64) (s : stackOn! lm im) : stackOn! lm im :=
  { s with link := LinkLayerTop.limited d.1 s.link, config_gen := d.2 }

/-- To give a stack without a limit its own two settings again gives that stack. -/
theorem limited_back (s : stackOn! lm im) : limited (s.link.receive_limit, s.config_gen) (unlimitedStack s) = s := by
  rw [limited, limited_limited, limited_same (receive_limit_eq lm.mem s.link)]

/-- The two settings on a returned stack that comes first, or second. -/
def putFst {α : Type} (d : Usize × U64) (r : stackOn! lm im × α) : stackOn! lm im × α := (limited d r.1, r.2)
def putSnd {α β : Type} (d : Usize × U64) (r : α × stackOn! lm im × β) : α × stackOn! lm im × β := (r.1, limited d r.2.1, r.2.2)

/-- The two settings on the interface a step returns. -/
def putStep {α β : Type} (d : Usize × U64) (r : α × ifaceOn! lm im × β) : α × ifaceOn! lm im × β :=
  (r.1, { r.2.1 with stack := limited d r.2.1.stack }, r.2.2)

/-- Stated on the fields, so that it rewrites the call in any body. -/
theorem sync_link_due_free (a b c e : U64) (f : U32 × U128)
    (g : fictionet_layer_udp.memory.Addresses (Std.Array U32 4#usize) (Std.Array U128 4#usize)) (h : Usize × Usize)
    (link : lm.State) (ip : StackDriven.IpState im) (turn : layer.Turn) (own : Bool) (lookups : Lookups) (lookup_at : U64) (sent : Bool)
    (lim : Usize) (gen : U64) :
    Stack.sync_link_due lm.mem im.mem (Stack.mk a b gen e f g h (LinkLayerTop.limited lim link) ip turn own lookups lookup_at sent) =
      (Stack.sync_link_due lm.mem im.mem (Stack.mk a b c e f g h link ip turn own lookups lookup_at sent) >>= fun r => ok (limited (lim, gen) r)) := by
  unfold Stack.sync_link_due
  by_cases due : link.due < link.arp_due <;>
    simp only [due, ↓reduceIte, bind_tc_eq, Std.bind_ok, limited, limited_due, limited_arp_due]

/-- The equation for a function with the limit put on the stack it returns: the two
bodies are compared bind by bind and branch by branch. -/
local macro "turn_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, limited, putFst, putSnd, putStep, want_any_limit, resolving_v6_any_limit,
    wrap_resolved_any_limit, send_to_any_limit, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Counted.uncurry_proj]
  repeat' (first
    | rfl
    | (refine Library.bind_congr_of_ok (fun _ _ => ?_)
       try simp only [$ls,*, limited, putFst, putSnd, putStep, want_any_limit, resolving_v6_any_limit,
         wrap_resolved_any_limit, send_to_any_limit, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Counted.uncurry_proj])
    | (split <;> try simp only [$ls,*, limited, putFst, putSnd, putStep, want_any_limit, resolving_v6_any_limit,
         wrap_resolved_any_limit, send_to_any_limit, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Counted.uncurry_proj, *]))))

section Tcp

variable {M B G C O : Type} (mem : fictionet_layer_tcp.memory.Memory M B G C O)

theorem defer_tcp_eth_free (s : stackOn! lm im) (d : Usize × U64) (tcp : fictionet_layer_tcp.Tcp M B G C O) (now : U64)
    (request : fictionet_interface_packets.Frame U32) :
    tx.Stack.defer_tcp_eth lm.mem im.mem mem (limited d s) tcp now request =
      (tx.Stack.defer_tcp_eth lm.mem im.mem mem s tcp now request >>= fun r => ok (putFst d r)) := by
  exact StackEffect.Tx.defer_tcp_eth_link (LinkLayerTop.limited d.1) d.2 (takes_known_any_limit ..) (want_any_limit ..)
    (fun _ => resolving_v6_any_limit ..) fun s => sync_link_due_free (c := s.config_gen) ..

theorem prepare_tcp_eth_free (s : stackOn! lm im) (d : Usize × U64) (tcp : fictionet_layer_tcp.Tcp M B G C O) :
    tx.Stack.prepare_tcp_eth lm.mem im.mem mem (limited d s) tcp =
      (tx.Stack.prepare_tcp_eth lm.mem im.mem mem s tcp >>= fun r => ok (putSnd d r)) := by
  refine StackEffect.Tx.prepare_tcp_eth_link (LinkLayerTop.limited d.1) d.2 (limited_medium ..) (fun request => ?_)
    (fun _ => send_to_any_limit ..)
    fun link host request => defer_tcp_eth_free mem { s with link := link } d host s.last_now request
  unfold tx.Stack.tx_ip_header
  turn_free [supports_family_any_limit]

theorem prepare_tcp_ip_free (s : stackOn! lm im) (d : Usize × U64) (tcp : fictionet_layer_tcp.Tcp M B G C O) :
    tx.Stack.prepare_tcp_ip lm.mem im.mem mem (limited d s) tcp =
      (tx.Stack.prepare_tcp_ip lm.mem im.mem mem s tcp >>= fun r => ok (putSnd d r)) := by
  refine StackEffect.Tx.prepare_tcp_ip_link (LinkLayerTop.limited d.1) d.2 (limited_medium ..) fun request => ?_
  unfold tx.Stack.tx_ip_header
  turn_free [supports_family_any_limit]

theorem emit_tcp_eth_free (s : stackOn! lm im) (d : Usize × U64) (tcp : fictionet_layer_tcp.Tcp M B G C O) (plan : tx.EthPlan) (out : Slice U8) :
    tx.Stack.emit_tcp_eth lm.mem im.mem mem (limited d s) tcp plan out =
      (tx.Stack.emit_tcp_eth lm.mem im.mem mem s tcp plan out >>= fun r => ok (putFst d r)) := by
  unfold tx.Stack.emit_tcp_eth
  turn_free [sync_link_due_free (c := s.config_gen), limited_medium, limited_address]

theorem emit_tcp_ip_free (s : stackOn! lm im) (d : Usize × U64) (tcp : fictionet_layer_tcp.Tcp M B G C O) (plan : tx.IpPlan) (out : Slice U8) :
    tx.Stack.emit_tcp_ip lm.mem im.mem mem (limited d s) tcp plan out =
      (tx.Stack.emit_tcp_ip lm.mem im.mem mem s tcp plan out >>= fun r => ok (putFst d r)) := by
  unfold tx.Stack.emit_tcp_ip
  turn_free [Std.bind_ok]

end Tcp

section Udp

variable {M Me Pa Ro Ad : Type} (mem : fictionet_layer_udp.memory.Memory M Me Pa Ro Ad)

theorem prepare_udp_unresolved_eth_free (s : stackOn! lm im) (d : Usize × U64) (udp : fictionet_layer_udp.Udp M Me Pa Ro Ad) (now : U64)
    (request : fictionet_interface_packets.Frame U32) :
    tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem (limited d s) udp now request =
      (tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem s udp now request >>= fun r => ok (putFst d r)) := by
  exact StackEffect.Tx.prepare_udp_unresolved_eth_link (LinkLayerTop.limited d.1) d.2 (takes_known_any_limit ..)
    (want_any_limit ..)
    (fun _ => resolving_v6_any_limit ..) fun s => sync_link_due_free (c := s.config_gen) ..

theorem prepare_udp_eth_free (s : stackOn! lm im) (d : Usize × U64) (udp : fictionet_layer_udp.Udp M Me Pa Ro Ad) :
    tx.Stack.prepare_udp_eth lm.mem im.mem mem (limited d s) udp =
      (tx.Stack.prepare_udp_eth lm.mem im.mem mem s udp >>= fun r => ok (putSnd d r)) := by
  exact StackEffect.Tx.prepare_udp_eth_link (LinkLayerTop.limited d.1) d.2 (limited_medium ..) (fun _ => send_to_any_limit ..)
    fun link ip host request =>
      prepare_udp_unresolved_eth_free mem { s with link := link, ip := ip } d host s.last_now request

theorem prepare_udp_ip_free (s : stackOn! lm im) (d : Usize × U64) (udp : fictionet_layer_udp.Udp M Me Pa Ro Ad) :
    tx.Stack.prepare_udp_ip lm.mem im.mem mem (limited d s) udp =
      (tx.Stack.prepare_udp_ip lm.mem im.mem mem s udp >>= fun r => ok (putSnd d r)) := by
  refine StackEffect.Tx.prepare_udp_ip_link (LinkLayerTop.limited d.1) d.2 (limited_medium ..) fun request => ?_
  unfold tx.Stack.tx_ip_header
  turn_free [supports_family_any_limit]

theorem emit_udp_eth_free (s : stackOn! lm im) (d : Usize × U64) (udp : fictionet_layer_udp.Udp M Me Pa Ro Ad) (plan : tx.EthPlan) (out : Slice U8) :
    tx.Stack.emit_udp_eth lm.mem im.mem mem (limited d s) udp plan out =
      (tx.Stack.emit_udp_eth lm.mem im.mem mem s udp plan out >>= fun r => ok (putFst d r)) := by
  unfold tx.Stack.emit_udp_eth
  turn_free [sync_link_due_free (c := s.config_gen), limited_medium, limited_address]

theorem emit_udp_ip_free (s : stackOn! lm im) (d : Usize × U64) (udp : fictionet_layer_udp.Udp M Me Pa Ro Ad) (plan : tx.IpPlan) (out : Slice U8) :
    tx.Stack.emit_udp_ip lm.mem im.mem mem (limited d s) udp plan out =
      (tx.Stack.emit_udp_ip lm.mem im.mem mem s udp plan out >>= fun r => ok (putFst d r)) := by
  unfold tx.Stack.emit_udp_ip
  turn_free [Std.bind_ok]

end Udp

section Step

/-- The same for a body that only passes the stack on. -/
local macro "turn_passes" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, putFst, putSnd, putStep, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Counted.uncurry_proj]
  repeat' (first
    | rfl
    | (refine Library.bind_congr_of_ok (fun _ _ => ?_)
       try simp only [$ls,*, putFst, putSnd, putStep, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Counted.uncurry_proj])
    | (split <;> try simp only [$ls,*, putFst, putSnd, putStep, bind_tc_eq, Std.bind_assoc, Std.bind_ok,
         Counted.uncurry_proj, *]))))

variable {D TM UM TE UE B G C O U P Rows Addr : Type} (driver : device.Device D)
  (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem send_tcp_eth_free (s : stackOn! lm im) (d : Usize × U64) (set : Sockets) (plan : tx.EthPlan) (now : fictionet_core.Time) (dev : D) :
    iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem driver tcp udp (limited d s) set plan now dev =
      (iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem driver tcp udp s set plan now dev >>= fun r => ok (putSnd d r)) := by
  exact StackEffect.Tx.send_tcp_eth_change (limited d) (fun _ => rfl) fun _ => emit_tcp_eth_free ..

theorem send_tcp_ip_free (s : stackOn! lm im) (d : Usize × U64) (set : Sockets) (plan : tx.IpPlan) (now : fictionet_core.Time) (dev : D) :
    iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem driver tcp udp (limited d s) set plan now dev =
      (iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem driver tcp udp s set plan now dev >>= fun r => ok (putSnd d r)) := by
  exact StackEffect.Tx.send_tcp_ip_change (limited d) (fun _ => rfl) fun _ => emit_tcp_ip_free ..

theorem send_udp_eth_free (s : stackOn! lm im) (d : Usize × U64) (set : Sockets) (plan : tx.EthPlan) (now : fictionet_core.Time) (dev : D) :
    iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp (limited d s) set plan now dev =
      (iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s set plan now dev >>= fun r => ok (putSnd d r)) := by
  exact StackEffect.Tx.send_udp_eth_change (limited d) (fun _ => rfl) fun _ => emit_udp_eth_free ..

theorem send_udp_ip_free (s : stackOn! lm im) (d : Usize × U64) (set : Sockets) (plan : tx.IpPlan) (now : fictionet_core.Time) (dev : D) :
    iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp (limited d s) set plan now dev =
      (iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp s set plan now dev >>= fun r => ok (putSnd d r)) := by
  exact StackEffect.Tx.send_udp_ip_change (limited d) (fun _ => rfl) fun _ => emit_udp_ip_free ..

/-- Stated on the fields, so that it rewrites the call in any body. -/
theorem turn_back_tcp_free (at_ : fictionet_core.Time) (cx : iface.context.Context) (changed : Bool) (turns : U8)
    (s : stackOn! lm im)
    (d : Usize × U64) (set : Sockets) (plan : tx.IpPlan) :
    iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp ⟨at_, cx, changed, turns, limited d s⟩ set plan =
      (iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp ⟨at_, cx, changed, turns, s⟩ set plan >>= fun r =>
        ok (r.1, { r.2.1 with stack := limited d r.2.1.stack }, r.2.2)) :=
  StackEffect.Iface.turn_back_tcp_link (self := ⟨at_, cx, changed, turns, s⟩) (LinkLayerTop.limited d.1) d.2 fun _ =>
    limited_medium ..

theorem turn_back_udp_free (at_ : fictionet_core.Time) (cx : iface.context.Context) (changed : Bool) (turns : U8)
    (s : stackOn! lm im)
    (d : Usize × U64) (set : Sockets) (plan : tx.IpPlan) :
    iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp ⟨at_, cx, changed, turns, limited d s⟩ set plan =
      (iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp ⟨at_, cx, changed, turns, s⟩ set plan >>= fun r =>
        ok (r.1, { r.2.1 with stack := limited d r.2.1.stack }, r.2.2)) :=
  StackEffect.Iface.turn_back_udp_link (self := ⟨at_, cx, changed, turns, s⟩) (LinkLayerTop.limited d.1) d.2 fun _ =>
    limited_medium ..

/-- One TCP step with other settings. -/
theorem tcp_step_free (isIp : Bool) (s : ifaceOn! lm im) (d : Usize × U64) (now : fictionet_core.Time) (dev : D) (set : Sockets) :
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp { s with stack := limited d s.stack } now dev set =
      (iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set >>= fun r => ok (putStep d r)) := by
  unfold iface.egress.InterfaceOf.tcp_step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> turn_passes [prepare_tcp_eth_free, prepare_tcp_ip_free,
      send_tcp_eth_free,
    send_tcp_ip_free, turn_back_tcp_free]

/-- One UDP step with other settings. -/
theorem udp_step_free (isIp : Bool) (s : ifaceOn! lm im) (d : Usize × U64) (now : fictionet_core.Time) (dev : D) (set : Sockets) :
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp { s with stack := limited d s.stack } now dev set =
      (iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set >>= fun r => ok (putStep d r)) := by
  unfold iface.egress.InterfaceOf.udp_step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> turn_passes [prepare_udp_eth_free, prepare_udp_ip_free,
      send_udp_eth_free,
    send_udp_ip_free, turn_back_udp_free]

/-- What a step returns, on the Link without the limit; the two settings stay. -/
private theorem unlimited_of_free {went : iface.Went} {s s' : ifaceOn! lm im} {dev' : D} {set' : Sockets}
    {step : ifaceOn! lm im → Result (iface.Went × ifaceOn! lm im × D × Sockets)}
    (free : ∀ d, step { s with stack := limited d s.stack } = (step s >>= fun r => ok (putStep d r)))
    (ran : step s = ok (went, s', dev', set')) :
    step { s with stack := unlimitedStack s.stack } =
        ok (went, { s' with stack := unlimitedStack s'.stack }, dev', set') ∧
      s'.stack.link.receive_limit = s.stack.link.receive_limit ∧ s'.stack.config_gen = s.stack.config_gen := by
  have own := free (s.stack.link.receive_limit, s.stack.config_gen)
  rw [show limited (s.stack.link.receive_limit, s.stack.config_gen) s.stack = s.stack by
    rw [limited, limited_same (receive_limit_eq lm.mem s.stack.link)], ran, bind_tc_eq, Std.bind_ok] at own
  have same := congrArg (fun r : iface.Went × ifaceOn! lm im × D × Sockets => r.2.1.stack) (Library.ok_inj own)
  have generation : s'.stack.config_gen = s.stack.config_gen := congrArg (·.config_gen) same
  refine ⟨?_, (congrArg (·.link.receive_limit) same).trans
    (Library.ok_inj ((receive_limit_eq lm.mem _).symm.trans (limited_receive_limit _ _ lm.mem))), generation⟩
  have whole := free (core.num.Usize.MAX, s.stack.config_gen)
  rw [ran, bind_tc_eq, Std.bind_ok] at whole
  refine whole.trans ?_
  change ok (went, { s' with stack := limited (core.num.Usize.MAX, s.stack.config_gen) s'.stack }, dev', set') = _
  rw [← generation]
  rfl

theorem tcp_step_unlimited {isIp : Bool} {went : iface.Went} {s s' : ifaceOn! lm im} {now : fictionet_core.Time}
    {dev dev' : D} {set set' : Sockets}
    (ran : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp { s with stack := unlimitedStack s.stack } now dev set =
        ok (went, { s' with stack := unlimitedStack s'.stack }, dev', set') ∧
      s'.stack.link.receive_limit = s.stack.link.receive_limit ∧ s'.stack.config_gen = s.stack.config_gen :=
  unlimited_of_free (step := fun s => iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set)
    (fun d => tcp_step_free driver tcp udp isIp s d now dev set) ran

theorem udp_step_unlimited {isIp : Bool} {went : iface.Went} {s s' : ifaceOn! lm im} {now : fictionet_core.Time}
    {dev dev' : D} {set set' : Sockets}
    (ran : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp { s with stack := unlimitedStack s.stack } now dev set =
        ok (went, { s' with stack := unlimitedStack s'.stack }, dev', set') ∧
      s'.stack.link.receive_limit = s.stack.link.receive_limit ∧ s'.stack.config_gen = s.stack.config_gen :=
  unlimited_of_free (step := fun s => iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set)
    (fun d => udp_step_free driver tcp udp isIp s d now dev set) ran

end Step

#print axioms tcp_step_unlimited
#print axioms udp_step_unlimited

end StackGlue.Poll.TurnLimit
