import IpLayer.Top.InsideCalls
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.InsideRun
import StackProofs.Lemmas.Driven.IpMemory

/-! # IP stays at rest while a packet stays inside the host -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerMoves IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory}

/-- `IpLayerTop.RestAt` at the clock of the stack. -/
def IpRest (s : stackOn! lm im) : Prop := RestAt (ipMem im) s.ip s.last_now

theorem IpRest.same {s s' : stackOn! lm im} (rest : IpRest s) (clock : s'.last_now = s.last_now) (ip : s'.ip = s.ip) :
    IpRest s' := by
  unfold IpRest at *
  rwa [clock, ip]

theorem IpRest.wrap {s s' : stackOn! lm im} {rq out out'} (rest : IpRest s) (clock : s'.last_now = s.last_now)
    (run : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap (ipMem im) s.ip s.last_now rq
        out =
      ok (s'.ip, out')) : IpRest s' := by
  unfold IpRest
  rw [clock]
  exact RestAt.wrap StackDriven.ipMem_laws rest run

/-- A call of the host for a packet that stays inside. -/
theorem restAt_inside {now : U64} {ip : StackEffect.StackIp im} {host memory}
    (call : LocalCall (ipMem im) now ip.host host) (rest : RestAt (ipMem im) ip now) :
    RestAt (ipMem im) { ip with host := host, reasm := { ip.reasm with memory := memory } } now :=
  rest.host StackDriven.ipMem_laws call.kept.toClockMoves rfl

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {went : iface.Went} {s s' : ifaceOn! lm im}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

theorem _root_.StackEffect.Iface.TcpStayed.rest (stayed : StackEffect.Iface.TcpStayed tcp udp s set went s' set')
    (rest : IpRest s.stack) : IpRest s'.stack := by
  unfold IpRest at *
  rw [stayed.link.2.2]
  obtain ⟨-, -, -, -, back⟩ := stayed
  exact back.keeps_ip restAt_inside rest

theorem _root_.StackEffect.Iface.UdpStayed.rest (stayed : StackEffect.Iface.UdpStayed tcp udp s set went s' set')
    (rest : IpRest s.stack) : IpRest s'.stack := by
  unfold IpRest at *
  rw [stayed.link.2.2]
  obtain ⟨-, -, -, -, back⟩ := stayed
  exact back.keeps_ip restAt_inside rest

end StackGlue.Poll
