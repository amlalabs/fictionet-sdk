import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollAnyIpSend6Event

/-! An IPv6 send the host refuses as too large, from any source it sends from: the packet it may
send but for its size, and the one event of the relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im}
  {rq : IpSend U32 fictionet_interface_datagrams.Leading} {da : Std.Array U8 16#usize} {most6 : U32}

/-- An IPv6 send of allowed arguments whose packet would have more than `most` octets has a packet that is too long, or its
payload is too long for any packet: what `SendResultUp6 ... .tooLarge` asks for, at the host with the source among its own. -/
theorem SendArguments6.too_long {most : Nat} {sa : Std.Array U8 16#usize} {clock : U64}
    (args : SendArguments6 c e6 r6 clock rq sa da)
    (over : rq.payload.val ≤ 65535 → most < 40 + rq.payload.val) (pay : List UInt8) (length : pay.length = rq.payload.val) :
    ((∃ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) (sendOf rq pay) fr) ∧
      ∀ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) (sendOf rq pay) fr → most < fr.bytes.length) ∨
    ((sendOf rq pay).payload.length > 65535 ∧
      ∃ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 clock rq) { sendOf rq pay with payload := [] } fr) := by
  by_cases fits : rq.payload.val ≤ 65535
  · left
    obtain ⟨_, built, _⟩ := args.packet e4 g4 g6 r4 0#u128 pay (by omega)
    refine ⟨⟨_, built⟩, fun fr other => ?_⟩
    have least := ipv6_built_bytes_ge _ _ _ other
    rw [args.whole] at least; change 40 + pay.length ≤ _ at least
    have := over fits
    omega
  · right
    obtain ⟨_, built, _⟩ := args.packet e4 g4 g6 r4 0#u128 [] (by simp)
    rw [args.whole []] at built
    rw [args.whole pay]
    exact ⟨by change pay.length > 65535; omega, _, built⟩

#print axioms SendArguments6.too_long

end StackGlue.Poll
