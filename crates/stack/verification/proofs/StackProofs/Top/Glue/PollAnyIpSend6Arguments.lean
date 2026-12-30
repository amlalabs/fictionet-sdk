import IpLayer.Lemmas.Host.Arguments6
import StackProofs.Top.Glue.PollAnyIpSender6

/-! The argument checks an IPv6 send has passed once `route6_for` gives it a hop, from any source
the host sends from, and the packets those checks allow. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {clock : U64}
  {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit}

/-- What holds of an IPv6 request from `sa` to `da` that the host's argument checks let pass. -/
structure SendArguments6 (c : Config) (e6 : Addresses6) (r6 : List routes.Route6) (clock : U64)
    (rq : IpSend U32 Unit) (sa da : Std.Array U8 16#usize) : Prop extends IpLayerTop.Arguments6 c.loopback rq sa da where
  from_ : SendSource6 c e6 r6 clock rq (core.num.U128.from_be_bytes sa)

/-- A hop for an IPv6 send says the checks passed, from an address held or only taken in. -/
theorem IpNativeEvolvedInv.sendArguments6 (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {da : Std.Array U8 16#usize} (destination : rq.destination = .V6 da) {hop : Option addresses.Address}
    (route : Host.route6_for (ipMem im) s.host rq (core.num.U128.from_be_bytes da) = ok (.Ok hop)) :
    ∃ sa, SendArguments6 c e6 r6 s.host.now rq sa da := by
  obtain ⟨sa, args, from_ | ⟨set, next, stored⟩⟩ := inv.sender_reads.1.route6_arguments destination route <;> rw [inv.cfgEq] at args
  · exact ⟨sa, { args with from_ := inv.sendSource6 destination from_ }⟩
  · exact ⟨sa, { args with from_ := .inr ⟨fun zero => set (UScalar.eq_of_val_eq (by rw [zero]; rfl)),
      .inl (by simpa [beq_iff_eq] using (inv.routeCache.last6_valid _ _ next stored).1)⟩ }⟩

namespace SendArguments6

variable {sa da : Std.Array U8 16#usize} (args : SendArguments6 c e6 r6 clock rq sa da)
include args

/-- The packet written in a buffer of its size, which the host with the source among its own may
send. -/
theorem write (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (r4 : List routes.Route4) (nh : U128)
    (out : Slice U8) (header : 40 ≤ out.length) (fits : out.length - 40 ≤ 65535) :
    ∃ out', SenderWrote6 (sendHost c e4 e6 g4 g6 r4 r6 clock rq) c rq sa da nh out out' :=
  sender6_built_of_write c e4 e6 g4 g6 r4 r6 clock rq sa da nh out args.source args.destination header fits
    args.p0 args.p43 args.p44 args.p46 args.p50 args.p51 args.p59 args.p60 args.d0 args.d1 args.multicast
    args.s1 args.unicast args.from_

/-- For every payload IPv6 can carry there is such a packet, 40 bytes longer. -/
theorem packet (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (r4 : List routes.Route4) (nh : U128)
    (pay : List UInt8) (fits : pay.length ≤ 65535) :
    ∃ bytes, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) (sendOf rq pay)
        ⟨natBytes 16 nh.val, bytes, rq.tos.val⟩ ∧ bytes.length = 40 + pay.length := by
  have bound : 40 + pay.length ≤ Usize.max := by
    have limit : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
    change 65575 ≤ Usize.max at limit
    omega
  obtain ⟨out, wrote⟩ := args.write e4 g4 g6 r4 nh (mkBuf 40 pay bound)
    (by rw [mkBuf_length]; omega) (by rw [mkBuf_length]; omega)
  have built := wrote.built
  rw [show wire ((mkBuf 40 pay bound).val.drop 40) = pay by rw [wire_drop]; exact mkBuf_drop 40 pay bound] at built
  refine ⟨_, built, ?_⟩
  rw [wire_length, show out.val.length = out.length from rfl, wrote.length_eq, mkBuf_length]

theorem family (pay : List UInt8) : (sendOf rq pay).ipv6 = true := by
  simp [sendOf, RfcFormIpReading.ipSendOf, args.destination]

theorem key (pay : List UInt8) : sendKey (sendOf rq pay) =
    ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, args.source, args.destination,
    RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, ← u128_from_be_bytes_wire]

end SendArguments6

#print axioms IpNativeEvolvedInv.sendArguments6
#print axioms SendArguments6.write
#print axioms SendArguments6.packet

end StackGlue.Poll
