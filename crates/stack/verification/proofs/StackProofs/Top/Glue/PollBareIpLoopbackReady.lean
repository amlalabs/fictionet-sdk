import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollBareIpLoopbackLowerIdle

/-! # An interface on the bare-IP loopback between two polls

`LoopbackReady s stamp`: the interface has its one address, its clock is at `stamp`, and no layer below the sockets
has work. The configured interface is so, and a poll that sends one datagram leaves it so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

structure LoopbackReady (s : ifaceOn! lm im) (stamp : fictionet_core.Time) : Prop where
  now : s.now = stamp
  unchanged : s.changed = false
  medium : s.stack.link.medium = .Ip
  generation : StackConfigGenMarked s.stack.config_gen
  sixCurrent : s.stack.ip.host.six.changes = s.stack.generation
  turn : s.stack.turn = .First
  lower : BareIpLoopbackLowerIdle s.stack
  limit : s.stack.link.receive_limit = core.num.Usize.MAX
  due : Stack.sync_link_due lm.mem im.mem s.stack = ok s.stack
  one : s.stack.ip.host.v4_len = 1#usize
  head : s.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  loopback : s.stack.ip.host.config.loopback = true

/-- The constructor and the first addresses make such an interface. -/
theorem bare_ip_loopback_ready (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : fictionet_core.Time) :
    ∃ fresh s : ifaceOn! lm im,
      iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize ⟨[],
          none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.give_ip_addrs lm.mem im.mem fresh bareIpLoopbackCidrs = ok (true, s) ∧
      s.stack.sources = (bareIpLoopbackCidr.address, 0#u128) ∧ s.stack.sizes = (1480#usize, 1460#usize) ∧
      BareIpLoopbackIpv4Ready s.stack.ip.host ∧ LoopbackReady s stamp := by
  obtain ⟨fresh, s, make, gives, _, _, sources, medium, one, head, _, sizes, now, unchanged, generation, _, _, sixCurrent,
    ip, turn, lower, limit, due⟩ := bare_ip_loopback_interface_configure room ipRoom sources ports ipv4Ids stamp
  exact ⟨fresh, s, make, gives, sources, sizes, ip,
    { now, unchanged, medium, generation, sixCurrent, turn, lower, limit, due, one, head
      loopback := by rw [ip.config]; rfl }⟩

#print axioms bare_ip_loopback_ready

end StackGlue.Poll
