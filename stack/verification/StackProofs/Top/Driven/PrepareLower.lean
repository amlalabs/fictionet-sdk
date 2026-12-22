import StackProofs.Top.Driven.IfaceChain
import StackProofs.Effect.Tx.PrepareLower
import FictionetStack.Groups.Upper

/-! # The stack's lower preparation and the full four-layer `Chain` preparation -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
set_option autoImplicit false

namespace StackDriven.Prepare

variable {R MB : Usize}

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- Network refusals already use the same units at the Stack boundary. -/
theorem network_forward_refusal (R MB : Usize) (network : _) (why : _) :
    (networkTakes R MB).LayerInst.forward_refusal network why = ok why := by
  simp [layer.Chain.Insts.Fictionet_coreLayerLayer.forward_refusal, layer.Layer.forward_refusal.default]

/-- The transport pair passes the IP refusal through unchanged. -/
theorem transports_forward_refusal (transports : _) (why : _) :
    (transportsTakes tcp udp).LayerInst.forward_refusal transports why = ok why := rfl

/-- The outer prepare stops at an offer from the network chain. -/
theorem prepare_network_first (R MB : Usize) (network next transports pending : _)
    (now : U64) (header : layer.Header fictionet_interface_frames.Device)
    (ready : chainPrepare R MB network now = ok (some header, next)) :
    ifacePrepare tcp udp R MB ⟨network, transports, pending⟩ now =
      ok (some header, ⟨next, transports, .Lower⟩) := by
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
  unfold layer.prepare_through
  change (networkTakes R MB).LayerInst.prepare network now = ok (some header, next) at ready
  rw [ready, Std.bind_ok, uncurry_apply_pair, Std.bind_ok]
  rfl

/-- The actual lower call and the full four layer prepare select the same
Link frame without changing either transport, its turn or its holder. -/
theorem iface_link_ready (s : Stack R MB)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (pending : _) (outer : _)
    (header : layer.Header fictionet_interface_frames.Device) (l : _)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (prepared : linkTakes.LayerInst.prepare s.link s.last_now = ok (some header, l))
    (fits : ¬ header.len < header.least) :
    tx.Stack.prepare_lower s =
      ok (some (.Link {len := header.len, frame_len := header.len}),
          {s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due}) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, pending⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩
      s.last_now =
    ok (some header,
      ⟨⟨l, s.ip, .Lower⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Lower⟩) := by
  obtain ⟨fast, lower⟩ := prepare_lower_link_now s header l pending drain prepared
  rw [ite_eq_right fits] at fast
  exact ⟨fast, prepare_network_first tcp udp R MB _ _ _ outer _ _ lower⟩

/-- The full four layer prepare agrees with the actual IP offer on wire
length and both pending headers, preserving the complete transport pair. -/
theorem iface_ip_ready (s : Stack R MB)
    (t : fictionet_layer_tcp.Tcp T B G C O) (u : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (pending : _) (outer : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (header : layer.Header fictionet_interface_frames.Device)
    (l : _) (ip : _) (total : Usize)
    (drain : tx.Stack.needs_link_drain s = ok true)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (due : tx.Stack.needs_ip_drain {s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due} = ok true)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (headed : _)
    (resolved : linkTakes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    let len := if total < header.least then header.least else total
    tx.Stack.prepare_lower s =
      ok (some (.Ip {link_len := header.len, total, frame_len := len, request := unit.requested}),
          {s with link := headed, ip := ip, link_due := if headed.due < headed.arp_due then headed.due else headed.arp_due}) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, pending⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, outer⟩
      s.last_now =
    ok (some {header with len := len, least := 0#usize},
      ⟨⟨headed, ip, .Upper header.len unit.requested total⟩,
       ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩, .Lower⟩) := by
  obtain ⟨fast, lower⟩ := prepare_lower_ip_now s unit header l ip pending total drain idle due prepared headed resolved added
  exact ⟨fast, prepare_network_first tcp udp R MB _ _ _ outer _ _ lower⟩

end StackDriven.Prepare

#print axioms StackDriven.Prepare.network_forward_refusal
#print axioms StackDriven.Prepare.transports_forward_refusal
#print axioms StackDriven.Prepare.prepare_network_first
#print axioms StackDriven.Prepare.iface_link_ready
#print axioms StackDriven.Prepare.iface_ip_ready
