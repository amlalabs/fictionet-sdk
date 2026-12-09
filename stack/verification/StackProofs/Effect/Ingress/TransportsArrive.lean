import FictionetStack.Groups.upper_Transports

/-! # TransportsArrive readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem transports_arrive_eq
  {TM : Type _} {UM : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
  {Clause0_Rows : Type _} {Clause0_Owed : Type _} {Clause1_Meta : Type _}
  {Clause1_Payload : Type _} {Clause1_Rows : Type _} {Clause1_Addresses :
  Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory TM Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory UM Clause1_Meta Clause1_Payload
  Clause1_Rows Clause1_Addresses)
  (self : upper.Transports TM UM Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed Clause1_Meta Clause1_Payload Clause1_Rows Clause1_Addresses)
  (now : Std.U64)
  (above : fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))
  (fictionet_interface_datagrams.Errored (Slice Std.U8))) :

  upper.Transports.Insts.Fictionet_stackUpper.arrive fictionet_layer_tcpmemoryMemoryInst fictionet_layer_udpmemoryMemoryInst self now above =
    ((do
      let number ←
        fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol
          above
      if number = fictionet_layer_tcp.PROTOCOL
      then
        let (a, t) ←
          fictionet_layer_tcp.Tcp.arrive_with_mtu
            fictionet_layer_tcpmemoryMemoryInst self.tcp now above
            self.device_ip_mtu
        match a with
        | fictionet_core.layer.Arrival.Done => ok (none, { self with tcp := t })
        | fictionet_core.layer.Arrival.Up _ => ok (none, { self with tcp := t })
        | fictionet_core.layer.Arrival.Held => ok (none, { self with tcp := t })
        | fictionet_core.layer.Arrival.Refused pu =>
          ok (some (fictionet_core.layer.PairRefusal.Refused pu),
            { self with tcp := t })
      else
        if number = fictionet_layer_udp.PROTOCOL
        then
          let (a, u) ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
              fictionet_layer_udpmemoryMemoryInst self.udp now above
          match a with
          | fictionet_core.layer.Arrival.Done => ok (none, { self with udp := u })
          | fictionet_core.layer.Arrival.Up fu =>
            match fu with
            | fictionet_interface_datagrams_with_ports.FromUdp.Bound _ _ =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.Closed _ =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.Sent _ =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.Reply _ =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.Received _ _ =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.Icmp _ _ te =>
              let v6 ←
                match te.control.source with
                | fictionet_core.addresses.Address.V4 _ => ok false
                | fictionet_core.addresses.Address.V6 _ => ok true
              let o ←
                fictionet_interface_datagrams.too_big_of te.message v6
                  te.original_header
              ok (none, { self with udp := u, too_big := o })
            | fictionet_interface_datagrams_with_ports.FromUdp.IpResult _ _ =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.ReceiveTooSmall _ _
              =>
              ok (none, { self with udp := u })
            | fictionet_interface_datagrams_with_ports.FromUdp.Bootstrap _ _ =>
              ok (none, { self with udp := u })
          | fictionet_core.layer.Arrival.Held => ok (none, { self with udp := u })
          | fictionet_core.layer.Arrival.Refused pu =>
            ok (some (fictionet_core.layer.PairRefusal.Refused pu),
              { self with udp := u })
        else ok (some (fictionet_core.layer.PairRefusal.Neither above), self)
    ) : Result ((Option (fictionet_core.layer.PairRefusal
    (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram
    (Slice Std.U8)) (fictionet_interface_datagrams.Errored (Slice Std.U8)))
    (fictionet_interface_datagrams.PortUnreachable
    (fictionet_interface_datagrams.Datagram (Slice Std.U8))))) ×
    (upper.Transports TM UM Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed Clause1_Meta Clause1_Payload Clause1_Rows Clause1_Addresses))) := rfl

end StackEffect
