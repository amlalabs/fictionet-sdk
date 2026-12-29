import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollNativeConfigureRefused
import StackProofs.Top.Glue.PollNativeHardwareSetterFrame
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import StackProofs.Top.Glue.PollPublicLearnNeighbourModel
import StackProofs.Top.Glue.Maintenance
import StackProofs.Effect.Stack.ClampedNow

/-! # Every public call on a stack is a sequence of link calls

`InterfaceOf::stack_mut` hands a program the stack. `StackStep` lists the calls it can make there: one constructor
for each that writes the link, and one for all that leave it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- One public call on a stack. -/
inductive StackStep (before : stackOn! lm R MB) : stackOn! lm R MB → Prop where
  /-- Any call that leaves the link: the clock, the other setters, the groups, the reads. -/
  | untouched {after : stackOn! lm R MB} (same : after.link = before.link) : StackStep before after
  | configure {v4 n4 v6 n6 routing applied} {after : stackOn! lm R MB}
      (ran : Stack.configure lm.mem before v4 n4 v6 n6 routing = ok (applied, after)) : StackStep before after
  | learn {V : Type} {upper : Upper V} {u u' : V} {address mac} {after : stackOn! lm R MB}
      (ran : Stack.learn_neighbour4 lm.mem upper before u address mac = ok (after, u')) : StackStep before after
  | set_receive_limit {limit} {after : stackOn! lm R MB}
      (ran : Stack.set_receive_limit lm.mem before limit = ok after) : StackStep before after
  | set_hardware_addr {address taken} {after : stackOn! lm R MB}
      (ran : Stack.set_hardware_addr lm.mem before address = ok (taken, after)) : StackStep before after
  | deliver_frame {V : Type} {upper : Upper V} {u u' : V} {octets} {after : stackOn! lm R MB}
      (ran : Stack.deliver_frame lm.mem upper before u octets = ok (after, u')) : StackStep before after
  | deliver_frame_ip {V : Type} {upper : Upper V} {u u' : V} {octets} {after : stackOn! lm R MB}
      (ran : Stack.deliver_frame_ip lm.mem upper before u octets = ok (after, u')) : StackStep before after
  | deliver_frame_eth {V : Type} {upper : Upper V} {u u' : V} {octets} {after : stackOn! lm R MB}
      (ran : Stack.deliver_frame_eth lm.mem upper before u octets = ok (after, u')) : StackStep before after
  | pull {V : Type} {upper : Upper V} {u u' : V} {linked} {after : stackOn! lm R MB}
      (ran : Stack.pull lm.mem upper before u = ok (linked, after, u')) : StackStep before after
  | poll_maintenance_now {V : Type} {upper : Upper V} {u u' : V} {changed} {after : stackOn! lm R MB}
      (ran : Stack.poll_maintenance_now lm.mem upper before u = ok (changed, after, u')) : StackStep before after
  | prepare_lower {step} {after : stackOn! lm R MB}
      (ran : tx.Stack.prepare_lower lm.mem before = ok (step, after)) : StackStep before after
  | emit_lower {step out out'} {after : stackOn! lm R MB}
      (ran : tx.Stack.emit_lower lm.mem before step out = ok (after, out')) : StackStep before after
  | prepare_tcp_ip {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
      {layer layer' step} {after : stackOn! lm R MB}
      (ran : tx.Stack.prepare_tcp_ip lm.mem mem before layer = ok (step, after, layer')) : StackStep before after
  | emit_tcp_ip {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
      {layer layer' plan out out'} {after : stackOn! lm R MB}
      (ran : tx.Stack.emit_tcp_ip lm.mem mem before layer plan out = ok (after, layer', out')) : StackStep before after
  | prepare_tcp_eth {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
      {layer layer' step} {after : stackOn! lm R MB}
      (ran : tx.Stack.prepare_tcp_eth lm.mem mem before layer = ok (step, after, layer')) : StackStep before after
  | emit_tcp_eth {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
      {layer layer' plan out out'} {after : stackOn! lm R MB}
      (ran : tx.Stack.emit_tcp_eth lm.mem mem before layer plan out = ok (after, layer', out')) : StackStep before after
  | prepare_udp_ip {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
      {layer layer' step} {after : stackOn! lm R MB}
      (ran : tx.Stack.prepare_udp_ip lm.mem mem before layer = ok (step, after, layer')) : StackStep before after
  | emit_udp_ip {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
      {layer layer' plan out out'} {after : stackOn! lm R MB}
      (ran : tx.Stack.emit_udp_ip lm.mem mem before layer plan out = ok (after, layer', out')) : StackStep before after
  | prepare_udp_eth {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
      {layer layer' step} {after : stackOn! lm R MB}
      (ran : tx.Stack.prepare_udp_eth lm.mem mem before layer = ok (step, after, layer')) : StackStep before after
  | emit_udp_eth {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
      {layer layer' plan out out'} {after : stackOn! lm R MB}
      (ran : tx.Stack.emit_udp_eth lm.mem mem before layer plan out = ok (after, layer', out')) : StackStep before after

theorem StackStep.keeps_linkCalled {before after : stackOn! lm R MB} (step : StackStep before after)
    (ready : LinkCalled .DEFAULT False before.link) : LinkCalled .DEFAULT False after.link := by
  cases step with
  | untouched same => rw [same]; exact ready
  | configure ran =>
    rename_i applied
    cases applied with
    | false => rw [stack_configure_false_eq ran]; exact ready
    | true => exact stack_configure_linkCalled ran ready
  | learn ran =>
    obtain ⟨_, learned⟩ := stack_learn_neighbour4_call ran
    exact LinkCalled.learn ready learned
  | set_receive_limit ran => exact LinkCalled.set_receive_limit ready (stack_set_receive_limit_call ran)
  | set_hardware_addr ran => exact LinkCalled.set_hardware_addr ready (stack_set_hardware_addr_call ran)
  | deliver_frame ran => exact deliver_frame_keeps_link linkCalled_keeps ran ready
  | deliver_frame_ip ran => exact deliver_frame_ip_keeps_link linkCalled_keeps ran ready
  | deliver_frame_eth ran => exact deliver_frame_eth_keeps_link linkCalled_keeps ran ready
  | pull ran => exact pull_keeps_link linkCalled_keeps.pull ran ready
  | poll_maintenance_now ran => exact maintenance_now_keeps_link linkCalled_keeps.pull ran ready
  | prepare_lower ran => exact prepare_lower_keeps_link linkCalled_keeps.toLinkDrains ran ready
  | emit_lower ran => exact emit_lower_keeps_link linkCalled_keeps.toLinkDrains ran ready
  | prepare_tcp_ip ran => exact prepare_tcp_ip_keeps_link (Kept := fun _ => LinkCalled .DEFAULT False) ran ready
  | emit_tcp_ip ran => exact emit_tcp_ip_keeps_link (Kept := fun _ => LinkCalled .DEFAULT False) ran ready
  | prepare_tcp_eth ran => exact (prepare_tcp_eth_leads_link linkCalled_keeps.leads nofun ran ready).1
  | emit_tcp_eth ran => exact emit_tcp_eth_keeps_link linkCalled_keeps.leads ran ready
  | prepare_udp_ip ran => exact prepare_udp_ip_keeps_link (Kept := fun _ => LinkCalled .DEFAULT False) ran ready
  | emit_udp_ip ran => exact emit_udp_ip_keeps_link (Kept := fun _ => LinkCalled .DEFAULT False) ran ready
  | prepare_udp_eth ran => exact (prepare_udp_eth_leads_link linkCalled_keeps.leads nofun ran ready).1
  | emit_udp_eth ran => exact emit_udp_eth_keeps_link linkCalled_keeps.leads ran ready

#print axioms StackStep.keeps_linkCalled

end StackGlue.Poll
