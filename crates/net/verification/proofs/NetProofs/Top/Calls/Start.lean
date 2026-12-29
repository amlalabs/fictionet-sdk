import NetProofs.Acceptance.HeapProfile
import NetProofs.Lemmas.Calls.Interface
import NetProofs.Lemmas.Calls.SetOf
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network is a start of the stack's theorem

Take an interface `Builder::interface` gave and a socket set `build::set_of` gave.
Whatever memory the set is on, and at whatever time the interface was made, the
two together are a state the stack's public trace may start from, on the
settings the user gave.

That `Builder::build` and `Builder::build_in` join the two is in
`NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The settings of `start` are those of the builder `b`, the sizes `cfg` and the arenas and memory given, at the time `now`. -/
structure Asked {p : PublicProfile} {A : Type} {acquire : Bool}
    (b : fictionet_net.net.builder.Builder A acquire) (link : p.link.Arenas) (ip : p.ip.Arenas)
    (cfg : sockets.layout.SocketConfig) (memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr)
    (device : p.D) (now : time.Instant) {state : p.State} (start : PublicNetStart p state) : Prop where
  linkArenas : start.linkArenas = link
  ipArenas : start.ipArenas = ip
  packetBytes : start.packetBytes = b.limits.packet_bytes
  address : start.address = macOf b.hardware
  linkSources : start.linkSources = (configOf b).link_sources
  ports : start.ports = (configOf b).ports
  ipv4Ids : start.ipv4Ids = (configOf b).ipv4_ids
  device : start.device = device
  now : start.now = now
  receiveLimit : start.receiveLimit = b.receive_limit
  id : start.id = cfg.id
  tcpCfg : start.tcpCfg = cfg.tcp
  tcpArenas : start.tcpArenas = { rows := memory.tcp_rows, owed := memory.tcp_owed }
  tcpKey : start.tcpKey = b.secrets.tcp_sequence_numbers
  cookieKey : start.cookieKey = b.cookie_key.map (·.seed)
  tcpEntries : start.tcpEntries = memory.tcp_entries
  udpCfg : start.udpCfg = cfg.udp
  udpHost : start.udpHost = udpHostOf b.secrets.udp_ports
  udpArenas : start.udpArenas = { rows := memory.udp_rows, addresses := memory.udp_addresses }
  udpEntries : start.udpEntries = memory.udp_entries
  caps : start.caps = capacitiesOf cfg

/-- **The interface and the socket set of a new network are a start of the stack's theorem**, at any time `now`,
on any memory with four places for ICMP messages at least, with the user's settings. -/
theorem made_is_start {p : PublicProfile} {A : Type} {acquire : Bool}
    {b : fictionet_net.net.builder.Builder A acquire} {device dev : p.D} {now : time.Instant}
    {link : p.link.Arenas} {ip : p.ip.Arenas} {on : InterfaceOn p.link p.ip} {keys : fictionet_net.iface.build.SetKeys}
    {cfg : sockets.layout.SocketConfig}
    {memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr} {set}
    (interfaced : fictionet_net.net.builder.Builder.interface p.link.mem p.ip.mem p.driver b link ip device now = ok (.Ok (on, keys), dev))
    (waiting : 4 ≤ (_root_.Link.Calls.placesOf p.ip.messagesRef ip.messages).length)
    (setMade : fictionet_net.iface.build.set_of p.tcp p.udp cfg memory keys = ok (some set)) :
    ∃ start : PublicNetStart p (stateOf { iface := on, sockets := set } dev),
      Asked b link ip cfg memory device now start := by
  obtain ⟨fresh, ifaceNew, limited, rfl⟩ := interface_ok interfaced
  obtain ⟨tcpFresh, tcpHost, udp, tcpNew, installed, udpNew, socketsNew⟩ := set_of_ok setMade
  exact ⟨{
      linkArenas := link, ipArenas := ip, packetBytes := _, waiting := waiting, address := _, linkSources := _, ports := _, ipv4Ids := _, device := device, now := now, fresh := fresh
      receiveLimit := _, id := _, tcpCfg := _, tcpArenas := _, tcpKey := _, cookieKey := _
      tcpFresh := tcpFresh, tcpHost := tcpHost, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
      udp := udp, udpEntries := _, caps := _
      ifaceNew := ifaceNew, limited := limited, tcpNew := tcpNew, installed := installed
      udpNew := udpNew, socketsNew := socketsNew }, by constructor <;> rfl⟩

end NetCalls
