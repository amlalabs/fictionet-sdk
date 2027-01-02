import FictionetLayerTcp.Groups.Tcp_host_call
import TcpLayer.Top.Calls.AnyMtu
import TcpLayer.Top.DeviceMtu.Write

/-! # TCP's calls at the interface's device MTU

The stack reads TCP's host at the interface's device MTU (`tcpAtMtu`).
`TcpTop.AnyMtu` says with the public call `Tcp::set_device_mtu` that a call does not read the device MTU. Here is the same
for `tcpAtMtu`. This file and `tcpAtMtu` go when the stack's relation to TCP names the MTU by that call too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

/-- A fresh TCP host has the device MTU zero. The first sync with the interface, or an active open, writes the
interface's. -/
abbrev tcpAtMtu {TM B G C O : Type} (host : Tcp TM B G C O) (mtu : U32) : Tcp TM B G C O := { host with device_mtu := mtu }

variable {TM B G C O α : Type} {mem : memory.Memory TM B G C O} {host next : Tcp TM B G C O} {a : α}
  {run : Tcp TM B G C O → Result (α × Tcp TM B G C O)}

theorem set_device_mtu_at (host : Tcp TM B G C O) (mtu : U32) :
    Tcp.set_device_mtu mem host mtu = ok (tcpAtMtu host mtu) := TcpDeviceMtu.tcp_set_device_mtu_eq.mpr rfl

theorem any_mtu_same (any : TcpTop.AnyMtu mem run) (host : Tcp TM B G C O) (mtu : U32) :
    run (tcpAtMtu host mtu) = (do let (a, next) ← run host; ok (a, tcpAtMtu next mtu)) := by
  simpa only [set_device_mtu_at, bind_ok] using any host mtu

theorem any_mtu_ran (any : TcpTop.AnyMtu mem run) (ran : run host = ok (a, next)) (mtu : U32) :
    run (tcpAtMtu host mtu) = ok (a, tcpAtMtu next mtu) := by
  rw [any_mtu_same any, ran, bind_ok, uncurry_apply_pair]

private theorem mtu_of_set {mtu : U32} (has : Tcp.set_device_mtu mem next mtu = ok next) : next.device_mtu = mtu :=
  (congrArg (·.device_mtu) (Library.ok_inj ((set_device_mtu_at next mtu).symm.trans has))).symm

theorem any_mtu_keeps (any : TcpTop.AnyMtu mem run) (ran : run host = ok (a, next)) : next.device_mtu = host.device_mtu :=
  mtu_of_set (any.keeps (set_device_mtu_at host _) ran)

theorem tcp_host_call_keeps_mtu {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (ran : Tcp.host_call mem host now call = ok (answer, next)) :
    next.device_mtu = host.device_mtu := mtu_of_set (TcpTop.host_call_keeps_mtu (set_device_mtu_at host _) ran)

end StackGlue.Poll
