import UdpLayer.Inv.EveryUnicast
import UdpLayer.Top.AddressList
import UdpLayer.Top.HostAddress

/-! # UDP's settings, and the host `rfc/udp` reads from them

`Cfg` is the configuration of the layer. `hostViewOf` and `sendFactsOf` are what `rfc/udp` asks of
the host under it, and `hostAddressesOf` the addresses it has. -/

open Aeneas Aeneas.Std fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

/-- The configuration: the interface's addresses and sizes (`source4`,
`source6`, `MMS_S` of each family), the octets each receive/send queue holds
at least, the RFC 6056 ephemeral-port key, the populated socket slot count,
and the host's other addresses (`Udp.addresses`). -/
structure Cfg where
  s4 : U32
  s6 : U128
  z4 : Usize
  z6 : Usize
  cap : Nat
  ephemeralKey : Std.Array U8 32#usize
  slotCount : Nat
  addrs : UdpEffect.AddressLists
  boot : Bootstrap

/-- The addresses `c` names one by one: the interface's, and the host's
other addresses that are not `0`. -/
def listedAddressesOf (c : Cfg) : List Udp.Host.Address :=
  (if c.s4 = 0#u32 then [] else [toAddress (.V4 (core.num.U32.to_be_bytes c.s4))]) ++
  (if c.s6 = 0#u128 then [] else [toAddress (.V6 (core.num.U128.to_be_bytes c.s6))]) ++
  (c.addrs.v4.val.filter (· != 0#u32)).map (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) ++
  (c.addrs.v6.val.filter (· != 0#u128)).map (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x)))

/-- The host's addresses as UDP has them in its own copy: those `c` names
(`listedAddressesOf`), and with `any_ip` on in that copy every address that
is not zero and not a group address (`everyUnicast`). -/
def hostAddressesOf (c : Cfg) : List Udp.Host.Address :=
  match c.addrs.any_ip with
  | false => listedAddressesOf c
  | true => listedAddressesOf c ++ (everyUnicast ()).map toAddress

/-- The host view configured for `c`: `GET_SRCADDR` returns `c.s4` or `c.s6`
when nonzero; `GET_MAXSIZES` returns `(65515, c.z4)` for IPv4 and
`(65535, c.z6)` for IPv6. -/
def hostViewOf (c : Cfg) : Udp.Host.HostView where
  addresses := hostAddressesOf c
  services :=
    { getSrcAddr := fun remote _ =>
        if remote.isV4 then
          if c.s4 = 0#u32 then none else some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))
        else
          if c.s6 = 0#u128 then none else some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))
      getMaxSizes := fun _ remote _ =>
        if remote.isV4 then (Udp.Host.lengthLimit true 0, c.z4.val)
        else (Udp.Host.lengthLimit false 0, c.z6.val) }

/-- The send facts configured for `c`, with `boots` the receive ports that
hold the bootstrap permission: the host's addresses, whether a port of
`boots` is the send's source port, `GET_SRCADDR`'s choice, first-hop `MMS_S`
for the destination's family, and configured send-buffer and IP-options
limits. -/
def sendFactsOf (c : Cfg) (_ports : List Udp.Host.ReceivePort) (boots : List Udp.Host.ReceivePort)
    (req : Udp.Host.SendRequest) : Udp.Host.SendFacts where
  hostAddresses := hostAddressesOf c
  bootstrap := boots.any (fun p => p.port == req.srcPort)
  ownsSourcePort := true
  chosenSource :=
    if req.destination.isV4 then
      if c.s4 = 0#u32 then none else some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))
    else
      if c.s6 = 0#u128 then none else some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))
  mmsS := if req.destination.isV4 then c.z4.val else c.z6.val
  localFragmentation := false
  sendBuffer := some c.cap
  maxOptions := some 0

end UdpLayerSim
