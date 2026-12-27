import Library
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Record.Build.ReceivePort
import FictionetInterfaceDatagramsWithPorts.Groups.BindOutcome
import FictionetInterfaceDatagramsWithPorts.Groups.BindRefusal
import FictionetInterfaceDatagramsWithPorts.Groups.BindRequest
import FictionetLayerUdp.Groups.Socket_bind

/-! # Effect of `Socket::bind`

Port zero is refused; any other port is written with the addresses asked for,
the sources unchecked and no bootstrap permission. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- `bind` returns. -/
theorem socket_bind_ok
    {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ o s', Socket.bind refM mutM refP mutP s req = ok (o, s') := by
  unfold Socket.bind
  split <;> simp [UdpEffect.socket_receive_port_eq]

/-- A bind to a port other than zero. -/
theorem socket_bind_bound
    {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (h0 : req.port ≠ 0#u16) :
    Socket.bind refM mutM refP mutP s req =
      ok (.Bound (UdpBuild.receivePort req.port (address := req.address) (remote := req.remote)),
        { s with
          port := req.port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off }) := by
  unfold Socket.bind
  simp [UdpEffect.socket_receive_port_eq, h0]

/-- A bind to port zero is refused and writes nothing. -/
theorem socket_bind_zero
    {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {s s' : Socket M P} {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {o : fictionet_interface_datagrams_with_ports.BindOutcome} (zero : req.port = 0#u16)
    (run : Socket.bind refM mutM refP mutP s req = ok (o, s')) : o = .Refused .PortZero ∧ s' = s := by
  unfold Socket.bind at run
  rw [ite_eq_left zero] at run
  cases Library.ok_inj run
  exact ⟨rfl, rfl⟩

/-- `bind` refuses port zero alone. -/
theorem socket_bind_refused
    {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {s s' : Socket M P} {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {why : fictionet_interface_datagrams_with_ports.BindRefusal}
    (run : Socket.bind refM mutM refP mutP s req = ok (.Refused why, s')) : why = .PortZero := by
  unfold Socket.bind at run
  split at run
  · cases Library.ok_inj run
    rfl
  · simp only [UdpEffect.socket_receive_port_eq, Std.bind_ok] at run
    cases Library.ok_inj run

end UdpLayerSim
