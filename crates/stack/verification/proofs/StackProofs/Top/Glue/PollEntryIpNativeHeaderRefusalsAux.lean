import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay

/-! An IPv4 send of allowed arguments has a datagram, or is too long for any. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRefusalsAux

variable {im : IpMemory}

/-- An IPv4 send of allowed arguments has a datagram, or its payload is too long for any: what `SendResultUp4 ... .tooLarge` asks
for, at the host with the source among its own. -/
theorem SendSource4.built_or_long
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
    {g6 : List U128} {clock : U64} {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} (cfgOk : RoutedConfigOk c e4 e6 g4 g6)
    (sourceOk : SendSource4 c e4 r4 clock rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da) (ttl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (defined : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0) (notLoopback : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (floorHeld : Bool) (pay : List UInt8) :
    (∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) 0 (sendOf rq pay) dg (floorHeld := floorHeld)) ∨
      (20 + (sendOf rq pay).payload.length > 65535 ∧
        ∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) 0 { sendOf rq pay with payload := [] } dg (floorHeld := floorHeld)) := by
  have built (pay : List UInt8) (fits : 20 + pay.length ≤ 65535) :
      ∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) 0 (sendOf rq pay) dg (floorHeld := floorHeld) := by
    have bound : 20 + pay.length ≤ Usize.max := by
      have limit : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65535 ≤ Usize.max at limit
      omega
    obtain ⟨_, dg, wrote⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := clock) cfgOk rq sa da (mkBuf 20 pay bound) 0
      source destination (by rw [mkBuf_length]; omega) (by rw [mkBuf_length]; omega) ttl sourceOk defined notLoopback floorHeld
    have built := wrote.built
    rw [show wire ((mkBuf 20 pay bound).val.drop 20) = pay by rw [wire_drop]; exact mkBuf_drop 20 _ _] at built
    exact ⟨dg, built⟩
  by_cases fits : 20 + pay.length ≤ 65535
  · exact .inl (built pay fits)
  · exact .inr ⟨Nat.lt_of_not_le fits, built [] (by simp)⟩

end NativeHeaderRefusalsAux

end StackGlue.Poll
