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
    (rq : IpSend U32 Unit) (sa da : Std.Array U8 16#usize) : Prop where
  source : rq.source = .V6 sa
  destination : rq.destination = .V6 da
  p0 : rq.protocol.val ≠ 0
  p43 : rq.protocol.val ≠ 43
  p44 : rq.protocol.val ≠ 44
  p46 : rq.protocol.val ≠ 46
  p50 : rq.protocol.val ≠ 50
  p51 : rq.protocol.val ≠ 51
  p59 : rq.protocol.val ≠ 59
  p60 : rq.protocol.val ≠ 60
  d0 : (core.num.U128.from_be_bytes da).val ≠ 0
  d1 : (core.num.U128.from_be_bytes da).val ≠ 1
  multicast : ¬ ((core.num.U128.from_be_bytes da).val / 2 ^ 120 = 255 ∧
    (((core.num.U128.from_be_bytes da).val / 2 ^ 112) % 16 = 0 ∨
      (((core.num.U128.from_be_bytes da).val / 2 ^ 112) % 16 = 1 ∧ c.loopback = false)))
  s1 : (core.num.U128.from_be_bytes sa).val ≠ 1
  unicast : (core.num.U128.from_be_bytes sa).val / 2 ^ 120 ≠ 255
  from_ : SendSource6 c e6 r6 clock rq (core.num.U128.from_be_bytes sa)

/-- A hop for an IPv6 send says the checks passed, from an address held or only taken in. -/
theorem IpNativeEvolvedInv.sendArguments6 (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {da : Std.Array U8 16#usize} (destination : rq.destination = .V6 da) {hop : Option addresses.Address}
    (route : Host.route6_for (ipMem im) s.host rq (core.num.U128.from_be_bytes da) = ok (.Ok hop)) :
    ∃ sa, SendArguments6 c e6 r6 s.host.now rq sa da := by
  set dst := core.num.U128.from_be_bytes da
  cases (IpEffect.route6_for_effect (ipMem im) s.host rq dst (.Ok hop)).mp route with
  | checked hse plain hd112 hd120 hd_ok hs120 hs_fine pick =>
    rename_i sa _ _ _
    set src := core.num.U128.from_be_bytes sa
    unfold IpEffect.extensionProtocol6 at plain
    push Not at plain
    obtain ⟨p0, p43, p44, p46, p50, p51, p59, p60⟩ := plain
    obtain ⟨d112, hd112', hd112v⟩ := ok_of_spec (show dst >>> 112#i32 ⦃ r => r.val = dst.val / 2 ^ 112 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨d120, hd120', hd120v⟩ := ok_of_spec (show dst >>> 120#i32 ⦃ r => r.val = dst.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s120, hs120', hs120v⟩ := ok_of_spec (show src >>> 120#i32 ⦃ r => r.val = src.val / 2 ^ 120 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain rfl := Library.ok_inj (hd112'.symm.trans hd112)
    obtain rfl := Library.ok_inj (hd120'.symm.trans hd120)
    obtain rfl := Library.ok_inj (hs120'.symm.trans hs120)
    have low4 : (UScalar.cast .U8 d112 &&& 15#u8).val = (dst.val / 2 ^ 112) % 16 := by
      simp only [UScalar.val_and, UScalar.cast_val_eq, hd112v]
      have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      change (dst.val / 2 ^ 112 % 256) % 16 = _
      omega
    refine ⟨sa, hse, destination, p0, p43, p44, p46, p50, p51, p59, p60, fun h => hd_ok ?_, fun h => hd_ok ?_,
      fun ⟨h1, h2⟩ => hd_ok ?_, fun h => hs_fine ?_, fun h => hs_fine ?_, inv.sendSource6_of_pick destination pick⟩
    · unfold IpEffect.destinationRefused6
      have h0 : dst = 0#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h0]
    · unfold IpEffect.destinationRefused6
      have h1 : dst = 1#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h1]
    · unfold IpEffect.destinationRefused6
      have top : d120 = 255#u128 := UScalar.eq_of_val_eq (by rw [hd120v, h1]; rfl)
      rcases h2 with h2 | ⟨h2, off⟩
      · have low : (UScalar.cast .U8 d112 &&& 15#u8) = 0#u8 := UScalar.eq_of_val_eq (by rw [low4, h2]; rfl)
        simp [top, low]
      · have low : (UScalar.cast .U8 d112 &&& 15#u8) = 1#u8 := UScalar.eq_of_val_eq (by rw [low4, h2]; rfl)
        rw [inv.cfgEq]
        simp [top, low, off]
    · unfold IpEffect.sourceRefused6
      have h1 : src = 1#u128 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [h1]
    · unfold IpEffect.sourceRefused6
      have top : s120 = 255#u128 := UScalar.eq_of_val_eq (by rw [hs120v, h]; rfl)
      simp [top]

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
