import FictionetNet
import StackProofs.Top.Glue.PollNetTraceConcreteProfile

/-! # The calls that make a network

`Makers` has every public call from `Config::new` and `Net::builder` to `Builder::build`, so that a
wrong one is another instance. `native` has the ones that run: each field is the translated public
function itself, `Builder::build` too, and nothing is written by hand over them.

`Builder::build_in` is not among them. It is not translated (Aeneas has no rows of borrowed buffers
inside a borrow), so no theorem is about it: it is tested, not proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

abbrev NetConfig := fictionet_net.net.config.Config
abbrev NetLimits := fictionet_net.net.limits.Limits
abbrev NetError := fictionet_net.net.error.Error
abbrev Builder := fictionet_net.net.builder.Builder

/-- The memory of a socket set. -/
abbrev MemoryOf (p : PublicProfile) : Type :=
  fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr

/-- A network. -/
abbrev Network (p : PublicProfile) : Type :=
  fictionet_net.net.Net p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr p.R p.MB

/-- What a builder answers. -/
abbrev Answer (p : PublicProfile) : Type := core.result.Result (Network p) NetError

/-- A network on the heap; `acquire` is whether its UDP sockets may acquire an address. -/
abbrev heapOf {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) : PublicProfile :=
  .owned R MB driver (if acquire then .Acquiring else .Off)

/-- The sizes of the socket set that `limits` asks for. -/
abbrev sizesOf (limits : NetLimits) : sockets.layout.SocketConfig := ⟨0#u32, limits.tcp, limits.udp⟩

/-- All the calls. -/
structure Makers where
  config : fictionet_net.wire.HardwareAddress → entropy.IsnKey → entropy.PortSource → fictionet_layer_link.Sources →
    entropy.Ipv4IdKey → Result NetConfig
  udpPorts : NetConfig → entropy.UdpPortSource → Result NetConfig
  cookieKey : NetConfig → entropy.CookieKey → Result NetConfig
  receiveLimit : NetConfig → Usize → Result NetConfig
  builder : NetConfig → Result (Builder false 7172#usize 6000#usize)
  tcp : ∀ {acquire R MB}, Builder acquire R MB → Usize → Usize → Usize → Result (Builder acquire R MB)
  udp : ∀ {acquire R MB}, Builder acquire R MB → Usize → Usize → Usize → Result (Builder acquire R MB)
  limits : ∀ {acquire R MB}, Builder acquire R MB → NetLimits → Result (Builder acquire R MB)
  acquiring : ∀ {acquire R MB}, Builder acquire R MB → Result (Builder true R MB)
  ipArenas : ∀ {acquire R MB} (R2 MB2 : Usize), Builder acquire R MB → Result (Builder acquire R2 MB2)
  /-- `Builder::build`: the builder, the device and the time, and nothing else. -/
  build : ∀ {D : Type} {acquire : Bool} {R MB : Usize} (driver : device.Device D), Builder acquire R MB → D →
    time.Instant → Result (Answer (heapOf acquire R MB driver) × D)

/-- The calls that run, as translated. -/
def native : Makers where
  config := fictionet_net.net.config.Config.new
  udpPorts := fictionet_net.net.config.Config.impl.udp_ports
  cookieKey := fictionet_net.net.config.Config.impl.cookie_key
  receiveLimit := fictionet_net.net.config.Config.impl.receive_limit
  builder := fictionet_net.net.NetBorrowTcpBorrowUdp0FalseMutSliceTcpEntryMutSliceU8MutSliceRunMutSliceConnMutSliceU8MutSliceRunMutSliceOwedMutSliceUdpEntryMutSliceMetaMutSliceU8MutSliceSocketMutSliceMetaMutSliceU8AddressesArrayU324ArrayU128471726000.builder
  tcp := fictionet_net.net.builder.Builder.tcp
  udp := fictionet_net.net.builder.Builder.udp
  limits := fictionet_net.net.builder.Builder.impl.limits
  acquiring := fictionet_net.net.builder.Builder.acquiring
  ipArenas := fictionet_net.net.builder.Builder.ip_arenas
  build := fun driver b device now => fictionet_net.net.builder.Builder.build driver b device now

end NetAccept
