import NetProofs.Lemmas.Calls.Interface
import NetProofs.Top.Calls.Interface
import NetProofs.Top.Calls.SetOf
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network is a start of the stack's theorem

Take an interface `net::interface` gave and a socket set `build::set_of` gave.
Whatever memory the set is on, and at whatever time the interface was made, the
two together are a state the stack's public trace may start from, on the
settings the user gave.

That `Builder::build` joins the two is in `NetProofs/Top/Calls/Build.lean`. That
`Builder::build_in` does is not proved: it is not translated. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The settings of `start` are the user's `config`, the sizes `cfg` and the memory given, at the time `now`. -/
structure Asked {p : PublicProfile} (config : fictionet_net.net.config.Config) (cfg : sockets.layout.SocketConfig)
    (memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr)
    (device : p.D) (now : time.Instant) {state : p.State} (start : PublicNetStart p state) : Prop where
  address : start.address = macOf config.hardware
  linkSources : start.linkSources = config.link
  ports : start.ports = config.ports
  ipv4Ids : start.ipv4Ids = config.ipv4_ids
  device : start.device = device
  now : start.now = now
  receiveLimit : start.receiveLimit = config.receive_limit
  id : start.id = cfg.id
  tcpCfg : start.tcpCfg = cfg.tcp
  tcpArenas : start.tcpArenas = { rows := memory.tcp_rows, owed := memory.tcp_owed }
  tcpKey : start.tcpKey = config.isn_key.seed
  cookieKey : start.cookieKey = config.cookie_key.map (·.seed)
  tcpEntries : start.tcpEntries = memory.tcp_entries
  udpCfg : start.udpCfg = cfg.udp
  udpHost : start.udpHost = udpHostOf (udpKeyOf config)
  udpArenas : start.udpArenas = { rows := memory.udp_rows, addresses := memory.udp_addresses }
  udpEntries : start.udpEntries = memory.udp_entries
  caps : start.caps = capacitiesOf cfg

/-- **The interface and the socket set of a new network are a start of the stack's theorem**, at any time `now`,
on any memory, with the user's settings. -/
theorem made_is_start {p : PublicProfile} {config : fictionet_net.net.config.Config}
    {limits : fictionet_net.net.limits.Limits} {device dev : p.D} {now : time.Instant}
    {on : fictionet_net.iface.InterfaceOf p.R p.MB} {keys : fictionet_net.iface.build.SetKeys}
    {cfg : sockets.layout.SocketConfig}
    {memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr} {set}
    (interfaced : fictionet_net.net.interface p.R p.MB p.driver config limits device now = ok (.Ok (on, keys), dev))
    (setMade : fictionet_net.iface.build.set_of p.tcp p.udp cfg memory keys = ok (some set)) :
    ∃ start : PublicNetStart p (stateOf { iface := on, sockets := set } dev),
      Asked config cfg memory device now start := by
  obtain ⟨fresh, ifaceNew, limited, same, rfl, _⟩ := interface_ok interfaced
  obtain ⟨tcpFresh, tcpHost, udp, tcpNew, installed, udpNew, socketsNew⟩ := set_of_ok setMade
  exact ⟨{
      address := _, linkSources := _, ports := _, ipv4Ids := _, device := device, now := now, fresh := fresh
      receiveLimit := _, id := _, tcpCfg := _, tcpArenas := _, tcpKey := _, cookieKey := _
      tcpFresh := tcpFresh, tcpHost := tcpHost, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
      udp := udp, udpEntries := _, caps := _
      ifaceNew := ifaceNew, limited := limited, iface := same, tcpNew := tcpNew, installed := installed
      udpNew := udpNew, socketsNew := socketsNew }, by constructor <;> rfl⟩

/-- On new heap memory both answer, for every device, setting and time that suit each other: the start of
`made_is_start` is there. -/
theorem heap_starts {D : Type} (acquire : Bool) {R MB : Usize} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    {config : fictionet_net.net.config.Config} {limits : fictionet_net.net.limits.Limits}
    {cfg : sockets.layout.SocketConfig} {memory : HeapMemory} (now : time.Instant)
    (ports : HasPorts config limits) (suits : DeviceSuits R MB caps (macOf config.hardware))
    (fresh : FreshMemory cfg memory) (fits : StackTop.SocketLayout.Fits cfg) (valid : StackTop.SocketLayout.Valid cfg)
    (numbered : Numbered cfg) :
    ∃ (n : NetOf (heap acquire R MB driver)) (start : PublicNetStart (heap acquire R MB driver) (stateOf n dev)),
      Asked (p := heap acquire R MB driver) config cfg memory dev now start := by
  obtain ⟨⟨on, keys⟩, interfaced⟩ := (interface_succeeds capable config limits now).mpr ⟨ports, suits⟩
  obtain ⟨made, run, some⟩ := set_of_answers acquire fresh fits keys
  obtain ⟨set, rfl⟩ := Option.isSome_iff_exists.mp (some.mpr ⟨valid, numbered⟩)
  rw [← heap_tcp acquire R MB driver, ← heap_udp acquire R MB driver] at run
  obtain ⟨start, asked⟩ := made_is_start (p := heap acquire R MB driver) interfaced run
  exact ⟨_, start, asked⟩

end NetCalls
