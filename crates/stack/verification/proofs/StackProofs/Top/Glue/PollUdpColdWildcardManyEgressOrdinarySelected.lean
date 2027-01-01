import StackProofs.Top.Glue.PollUdpEgressRuns
import StackProofs.Top.Glue.PollUdpNextDatagram
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySendable

/-! # The ordinary send native `Udp.prepare` chose, next to queued cold wildcards

The chosen row has no wildcard at index 0, so its first entry stands for the
row's first ordinary send. Other wildcards may be anywhere else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinarySelected

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
/-- The datagram of an ordinary send. -/
abbrev udpDatagramOf (packet : Udp.Host.PendingSend) : Udp.Datagram :=
  ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩

/-- The datagram row `s.chosen` sends next, at index `k`, is none of `entries`: it is the ordinary send `packet`, from `src`.
`header` asks IP for the send `out`, and so do the datagram's octets with the
checksum over `addrs`. -/
structure ColdWildcardOrdinarySelected (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (s : UdpState) (q : RunWithConfig) (tagged earlier later : List (Usize × Udp.Host.PendingSend))
    (entries : List PublicSourceEntry) (k : Nat)
        (packet : Udp.Host.PendingSend) (src : Udp.Host.Address) (addrs : Udp.IpAddrs)
    (out : Udp.Host.IpSend)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) : Prop where
  split : tagged = earlier ++ (s.chosen, packet) :: later
  source : packet.requestAndSource = (packet.request, some src)
  live : packet.ended = false
  notFailed : packet.resolution.isFailed = false
  allowed : RetainedSendAllowed (udpSendFactsAt c₀ q packet) packet.taken (.sent out (some src))
  len : header.len.val = 8 + ((Udp.Host.optionOctets packet.request).length + packet.request.data.length)
  sameIp : SameIp header.requested.source header.requested.destination addrs
  request : downRel (.request header.requested) (.send out)
  unit : ∀ raw : List U8, octs raw = Udp.Host.optionOctets packet.request ++ Udp.layout (udpDatagramOf packet)
      (Udp.transmittedChecksum (Udp.computedChecksum (Udp.sourceRouted addrs (Udp.Host.optionOctets packet.request))
        (Udp.layout (udpDatagramOf packet) 0))) →
    downRel (.unit header.requested raw) (.send out)
  /-- As many ordinary packets are queued before it on its row. -/
  before : (pendingAtRow s.chosen earlier).length = publicOrdinaryBefore entries s.chosen k
  ordinary : publicSourceAt entries s.chosen k = false
  entry : ∃ sock es met pay m, UdpNextAt mem s s.chosen k sock es met pay m ∧
    RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet

theorem ColdWildcardOrdinarySelected.sends {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {s : UdpState}
    {q : RunWithConfig} {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {k : Nat} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {out : Udp.Host.IpSend}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (selected : ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later entries k packet src addrs out header) :
    UdpSendsAt mem s s.chosen k :=
  let ⟨_, _, _, _, _, next, _⟩ := selected.entry; ⟨_, _, _, _, _, next⟩

end ColdWildcardOrdinarySelected

end StackGlue.Poll
