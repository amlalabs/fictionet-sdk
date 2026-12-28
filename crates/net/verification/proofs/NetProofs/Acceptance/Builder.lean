import FictionetNet
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Lemmas.StandardMessages

/-! # The calls that make a network

`Makers` has every public call from `Limits::new` and `Net::builder` to `Builder::build`, so that a
wrong one is another instance. `native` has the ones that run: each field is the translated public
function itself, `Builder::build` too, and nothing is written by hand over them.

`Builder::build_in` is not among them. It is not translated (Aeneas has no rows of borrowed buffers
inside a borrow), so no theorem is about it: it is tested, not proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

abbrev NetSecrets := fictionet_net.net.secrets.Secrets
abbrev NetLimits := fictionet_net.net.limits.Limits
abbrev NetError := fictionet_net.error.BuildError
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
  /-- `Limits::new`. -/
  noSockets : Result NetLimits
  tcpSockets : NetLimits → Usize → Result NetLimits
  tcpReceiveBytes : NetLimits → Usize → Result NetLimits
  tcpSendBytes : NetLimits → Usize → Result NetLimits
  tcpEarlyRuns : NetLimits → Usize → Result NetLimits
  tcpResets : NetLimits → Usize → Result NetLimits
  udpSockets : NetLimits → Usize → Result NetLimits
  udpDatagrams : NetLimits → Usize → Result NetLimits
  udpQueueBytes : NetLimits → Usize → Result NetLimits
  builder : fictionet_net.wire.HardwareAddress → NetSecrets → NetLimits →
    Result (Builder false 7172#usize standardMessages)
  synCookies : ∀ {acquire R MB}, Builder acquire R MB → Std.Array U8 32#usize → Result (Builder acquire R MB)
  receiveLimit : ∀ {acquire R MB}, Builder acquire R MB → Usize → Result (Builder acquire R MB)
  acquiring : ∀ {acquire R MB}, Builder acquire R MB → Result (Builder true R MB)
  ipArenas : ∀ {acquire R MB} (R2 MB2 : Usize), Builder acquire R MB → Result (Builder acquire R2 MB2)
  /-- `Builder::build`: the builder, the device and the time, and nothing else. -/
  build : ∀ {D : Type} {acquire : Bool} {R MB : Usize} (driver : device.Device D), Builder acquire R MB → D →
    time.Instant → Result (Answer (heapOf acquire R MB driver) × D)

/-- The calls that run, as translated. -/
def native : Makers where
  noSockets := fictionet_net.net.limits.Limits.new
  tcpSockets := fictionet_net.net.limits.Limits.tcp_sockets
  tcpReceiveBytes := fictionet_net.net.limits.Limits.tcp_receive_bytes
  tcpSendBytes := fictionet_net.net.limits.Limits.tcp_send_bytes
  tcpEarlyRuns := fictionet_net.net.limits.Limits.tcp_early_runs
  tcpResets := fictionet_net.net.limits.Limits.tcp_resets
  udpSockets := fictionet_net.net.limits.Limits.udp_sockets
  udpDatagrams := fictionet_net.net.limits.Limits.udp_datagrams
  udpQueueBytes := fictionet_net.net.limits.Limits.udp_queue_bytes
  builder := fictionet_net.net.NetBorrowTcpBorrowUdp0FalseMutSliceTcpEntryMutSliceU8MutSliceRunMutSliceConnMutSliceU8MutSliceRunMutSliceOwedMutSliceUdpEntryMutSliceMetaMutSliceU8MutSliceSocketMutSliceMetaMutSliceU8AddressesArrayU324ArrayU128471726080.builder
  synCookies := fictionet_net.net.builder.Builder.syn_cookies
  receiveLimit := fictionet_net.net.builder.Builder.impl.receive_limit
  acquiring := fictionet_net.net.builder.Builder.acquiring
  ipArenas := fictionet_net.net.builder.Builder.ip_arenas
  build := fun driver b device now => fictionet_net.net.builder.Builder.build driver b device now

end NetAccept
