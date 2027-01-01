import NetProofs.Acceptance.NewNetwork
import NetProofs.Lemmas.Calls.Interface
import NetProofs.Lemmas.Calls.SetOf
import UdpLayer.Top.Limits
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network is a start of the stack's theorem

Take an interface `Builder::interface` gave and a socket set `build::set_of` gave.
Whatever memory the set is on, and at whatever time the interface was made, the
two together are a state the stack's public trace may start from, on the
settings the user gave.

That `Builder::build` and `Builder::build_in` join the two is in
`NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (NetLimits OnSettings eachOf sizesOf)
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The address asked for is the one the interface gets. -/
private theorem ether_of (hardware : fictionet_net.address.HardwareAddress) : macOf hardware = NetAccept.etherOf hardware := by
  cases hardware <;> rfl

/-- **The interface and the socket set of a new network are a start of the stack's theorem**, at any time `now`,
on any memory with four places for ICMP messages at least, with the user's settings. -/
theorem made_is_start {p : PublicProfile} {A : Type} {acquire : Bool}
    {b : fictionet_net.net.builder.Builder A acquire} {device dev : p.D} {now : fictionet_core.Time}
    {link : p.link.Arenas} {ip : p.ip.Arenas} {on : InterfaceOn p.link p.ip} {keys : fictionet_net.iface.build.SetKeys}
    {limits : NetLimits} {need : sockets.layout.SocketLayout} (tcpPlaces : need.tcp.val = (eachOf limits.tcp).length)
    (udpPlaces : need.udp.val = (eachOf limits.udp).length)
    {memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr} {set}
    (interfaced : fictionet_net.net.builder.Builder.interface p.link.mem p.ip.mem p.driver b limits.packet_bytes (link, ip)
      device now = ok (.Ok (on, keys), dev))
    (waiting : 8 ≤ (_root_.Link.Calls.placesOf p.ip.messagesRef ip.messages).length)
    (setMade : fictionet_net.iface.build.set_of p.tcp p.udp (sizesOf limits) need memory keys = ok (some set)) :
    ∃ start : PublicNetStart p (stateOf { iface := on, sockets := set } dev),
      OnSettings b limits link ip memory device now start := by
  obtain ⟨fresh, ifaceNew, limited, rfl⟩ := interface_ok interfaced
  obtain ⟨tcpFresh, tcpHost, udp, tcpNew, installed, udpNew, socketsNew⟩ := set_of_ok setMade
  exact ⟨{
      linkArenas := link, ipArenas := ip, packetBytes := _, waiting := waiting, address := _, linkSources := _, ports := _, ipv4Ids := _, device := device, now := now, fresh := fresh
      receiveLimit := _, id := _, tcpCfg := _, tcpArenas := _, tcpKey := _, cookieKey := _
      tcpFresh := tcpFresh, tcpHost := tcpHost, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
      udp := udp, udpEntries := _
      ifaceNew := ifaceNew, limited := limited, tcpNew := tcpNew, installed := installed
      udpNew := udpNew, socketsNew := socketsNew }, {
      now := rfl, device := rfl, address := ether_of b.hardware, receiveLimit := rfl, linkSources := rfl, ports := rfl
      ipv4Ids := rfl, isnKey := rfl, cookieKey := rfl, udpHost := UdpLayerTop.zero_host _, id := rfl, linkArenas := rfl
      ipArenas := rfl, packetBytes := rfl, tcpPlaces, resets := rfl, udpPlaces, tcpRows := rfl, tcpEntries := rfl
      udpRows := rfl, udpEntries := rfl }⟩

end NetCalls
