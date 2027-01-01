import FictionetLayerIp.Groups.Host_wrap_inside
import IpLayer.Effect.Host.Wrap
import RfcFormIpReading

/-! # The header of a packet that stays inside the host

`Host::wrap_inside` writes it as `Host::wrap` does, for a request whose Don't Fragment bit no estimate of a path clears. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {rq : IpSend U32 Leading} {out : Slice U8}

/-- The request, with Don't Fragment set whatever is known of the path, unless it asks for none. -/
def wholeInside (rq : IpSend U32 Leading) : IpSend U32 Leading :=
  { rq with df_mode := match rq.df_mode with | .Dont => .Dont | .Want | .Do => .Do }

theorem wrap_inside_eq : Host.wrap_inside mem host now rq out = Host.wrap mem host now (wholeInside rq) out := by
  unfold Host.wrap_inside wholeInside
  cases rq.df_mode <;> simp

theorem wrap_of_inside {result} (run : Host.wrap_inside mem host now rq out = ok result) :
    Host.wrap mem host now (wholeInside rq) out = ok result := wrap_inside_eq.symm.trans run

/-- An IPv6 header has no such bit. -/
theorem wrap_inside_six {sa da} (source : rq.source = .V6 sa) (destination : rq.destination = .V6 da) :
    Host.wrap_inside mem host now rq out = Host.wrap mem host now rq out := by
  rw [wrap_inside_eq, IpEffect.host_wrap_eq, IpEffect.host_wrap_eq]
  unfold Host.wrap_bare wholeInside
  simp only [source, destination]

/-- A datagram for that request is one for `rq` on a path of which nothing is known. -/
theorem built_inside {cfg : HostConfig} {clock : Nat} {payload : List UInt8} {dg : FictionetSpec.Ip.Ipv4Datagram} {held : Bool}
    (built : Ipv4Built cfg clock (RfcFormIpReading.ipSendOf (wholeInside rq) payload) dg held) :
    Ipv4Built cfg clock (RfcFormIpReading.ipSendOf rq payload) dg := by
  obtain ⟨_, _, _, _, _, mode, _, _, _, _⟩ := rq
  cases mode <;> exact built

end IpLayerTop
