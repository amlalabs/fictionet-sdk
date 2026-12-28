import NetProofs.Lemmas.Calls.Interface
import NetProofs.Top.Calls.Interface
import NetProofs.Top.Calls.SetOf
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A new network is a start of the stack's theorem

Take an interface `Builder::interface` gave and a socket set `build::set_of` gave.
Whatever memory the set is on, and at whatever time the interface was made, the
two together are a state the stack's public trace may start from, on the
settings the user gave.

That `Builder::build` joins the two is in `NetProofs/Top/Calls/Build.lean`. That
`Builder::build_in` does is not proved: it is not translated. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (HeapMemory)
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The settings of `start` are those of the builder `b`, the sizes `cfg` and the memory given, at the time `now`. -/
structure Asked {p : PublicProfile} {A : Type} {acquire : Bool} {R MB : Usize}
    (b : fictionet_net.net.builder.Builder A acquire R MB) (cfg : sockets.layout.SocketConfig)
    (memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr)
    (device : p.D) (now : time.Instant) {state : p.State} (start : PublicNetStart p state) : Prop where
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
on any memory, with the user's settings. -/
theorem made_is_start {p : PublicProfile} {A : Type} {acquire : Bool}
    {b : fictionet_net.net.builder.Builder A acquire p.R p.MB} {device dev : p.D} {now : time.Instant}
    {on : fictionet_net.iface.InterfaceOf p.R p.MB} {keys : fictionet_net.iface.build.SetKeys}
    {cfg : sockets.layout.SocketConfig}
    {memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr} {set}
    (interfaced : fictionet_net.net.builder.Builder.interface p.driver b device now = ok (.Ok (on, keys), dev))
    (setMade : fictionet_net.iface.build.set_of p.tcp p.udp cfg memory keys = ok (some set)) :
    ∃ start : PublicNetStart p (stateOf { iface := on, sockets := set } dev),
      Asked b cfg memory device now start := by
  obtain ⟨fresh, ifaceNew, limited, rfl⟩ := interface_ok interfaced
  obtain ⟨tcpFresh, tcpHost, udp, tcpNew, installed, udpNew, socketsNew⟩ := set_of_ok setMade
  exact ⟨{
      address := _, linkSources := _, ports := _, ipv4Ids := _, device := device, now := now, fresh := fresh
      receiveLimit := _, id := _, tcpCfg := _, tcpArenas := _, tcpKey := _, cookieKey := _
      tcpFresh := tcpFresh, tcpHost := tcpHost, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
      udp := udp, udpEntries := _, caps := _
      ifaceNew := ifaceNew, limited := limited, tcpNew := tcpNew, installed := installed
      udpNew := udpNew, socketsNew := socketsNew }, by constructor <;> rfl⟩

/-- On new heap memory both answer, for every device, setting and time that suit each other: the start of
`made_is_start` is there. -/
theorem heap_starts {A D : Type} (acquire : Bool) {R MB : Usize} {driver : device.Device D} {dev : D}
    {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    {b : fictionet_net.net.builder.Builder A acquire R MB}
    {cfg : sockets.layout.SocketConfig} {memory : HeapMemory} (now : time.Instant)
    (suits : DeviceSuits R MB caps (macOf b.hardware))
    (fresh : FreshMemory cfg memory) (fits : StackTop.SocketLayout.Fits cfg) (valid : StackTop.SocketLayout.Valid cfg)
    (numbered : Numbered cfg) :
    ∃ (n : NetOf (heap acquire R MB driver)) (start : PublicNetStart (heap acquire R MB driver) (stateOf n dev)),
      Asked (p := heap acquire R MB driver) b cfg memory dev now start := by
  obtain ⟨⟨on, keys⟩, interfaced⟩ := (interface_succeeds capable b now).mpr suits
  obtain ⟨made, run, some⟩ := set_of_answers A acquire fresh fits keys
  obtain ⟨set, rfl⟩ := Option.isSome_iff_exists.mp (some.mpr ⟨valid, numbered⟩)
  rw [← heap_tcp A acquire R MB driver, ← heap_udp A acquire R MB driver] at run
  obtain ⟨start, asked⟩ := made_is_start (p := heap acquire R MB driver) interfaced run
  exact ⟨_, start, asked⟩

end NetCalls
