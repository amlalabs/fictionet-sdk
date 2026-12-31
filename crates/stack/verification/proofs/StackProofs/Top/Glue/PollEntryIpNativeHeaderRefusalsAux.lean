import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay

/-! What a refusal of `Host.header_for` says, for every link MTU from 68 and every static route table:

* `ipNative_header_never_variant_cases`: it is `.Arguments`, `.NoRoute` or `.TooLarge`;
* `ipNative_send4_no_fit_of_tooLarge`: an IPv4 packet refused as too large does not fit. -/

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

/-- Only `.Arguments`, `.NoRoute`, and `.TooLarge` can be returned as
`Host.header_for = ok (.Never f)`. Both `.LocalNetwork` and
`.AddressUnreachable6` are unreachable from `Host.header_for`. -/
theorem ipNative_header_never_variant_cases
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit}
    {f : fictionet_interface_datagrams.SendRefusal}
    (post : IpNativeHeaderPost c e4 e6 r4 r6 g4 g6 s q rq (.Never f)) :
    (f = .Arguments ∨ f = .NoRoute ∨ ∃ most, f = .TooLarge most) ∧
      f ≠ .LocalNetwork ∧ f ≠ .AddressUnreachable6 := by
  have refused := post.never f rfl
  cases hdst : rq.destination with
  | V4 da =>
    simp only [NativeHeaderRefusal, hdst] at refused
    rcases refused with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨most, rfl, _⟩
    · exact ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inl rfl), (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inr ⟨most, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩
  | V6 da =>
    simp only [NativeHeaderRefusal, hdst] at refused
    rcases refused with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨most, rfl, _⟩
    · exact ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inl rfl), (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inr ⟨most, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩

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

/-- An IPv4 datagram has a header of 20 octets or more, and its data. -/
theorem built4_length {cfg : HostConfig} {clockMs : Nat} {req : Send} {dg : Ipv4Datagram} {floorHeld : Bool}
    (built : Ipv4Built cfg clockMs req dg floorHeld) : 20 + req.payload.length ≤ dg.header.totalLength.toNat := by
  obtain ⟨b, henc'⟩ := built.fields.encodes
  have hpay' := built.fields.payload_eq
  have hlen_ge : 20 + dg.payload.length ≤ dg.header.totalLength.toNat := by
    have hmd := henc'.fields.meaning
    unfold ipv4Meaning at hmd
    dsimp only at hmd
    split at hmd
    · split at hmd
      · cases hmd
        have hbl : v4TotalLength b < 65536 := by
          unfold v4TotalLength be16
          have := IpLayerWire.beNat_lt b 2 2
          omega
        have hpl : (slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b)).length ≤
            v4TotalLength b - v4HeaderLen b := by simp [slice]
        have hhl : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
        omega
      · cases hmd
    · cases hmd
  rwa [hpay'] at hlen_ge

/-- An IPv4 datagram with more payload than the path allows is longer than the limit of its send. -/
theorem ipNative_built4_over
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {st : HostPaths} {rq : IpSend U32 Unit} {da : Array U8 4#usize} {most4 : U32} {taken : TakenAddress}
    (hdst_eq : rq.destination = .V4 da) (hgt : most4.val < rq.payload.val)
    (hcap : q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes da).bv = most4.val + 20) {pay : List UInt8}
    (hpay : pay.length = rq.payload.val) {clockMs : Nat} {floorHeld : Bool} {dg' : Ipv4Datagram}
    (hbd' : Ipv4Built (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) clockMs (sendOf rq pay) dg' floorHeld) :
    Whole.sendLimit4 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) st q.pmtu4 (sendOf rq pay) < dg'.header.totalLength.toNat := by
  have hlimit : Whole.sendLimit4 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)
      st q.pmtu4 (sendOf rq pay) = most4.val + 20 := by
    have hsend : st.sendLimit (hostOf c e4 e6 g4 g6) (sendKey (sendOf rq pay)) = c.mtu.val := by
      rw [sendLimit_hostOf]
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
    have hdst : addr4 (sendOf rq pay).destination = (core.num.U32.from_be_bytes da).bv := by
      simp only [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
        IpLayerSend.ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) st q.pmtu4 (sendOf rq pay) = _
    unfold Whole.sendLimit4
    have hdisc : (hostOf c e4 e6 g4 g6).discover4 = false := rfl
    rw [hdisc, ite_eq_right (by decide), hsend, hdst, hcap]
  rw [hlimit]
  have length := built4_length hbd'
  rw [show (sendOf rq pay).payload.length = rq.payload.val from hpay] at length
  omega

end NativeHeaderRefusalsAux

#print axioms ipNative_header_never_variant_cases
/-- An IPv4 request exceeding the cached path payload limit cannot fit
`Whole.sendLimit4` for any static-route override `sg4` and any path state `st`
with the same PMTU records. -/
theorem ipNative_send4_no_fit_of_tooLarge
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {st : HostPaths} {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    {most4 : U32} {sg4 : Option U32} {taken : TakenAddress}
    (hdst_eq : rq.destination = .V4 da)
    (hgt : most4.val < rq.payload.val)
    (hcap : q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes da).bv = most4.val + 20) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) taken
    ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ nh' dg' st'',
        Ipv4Sendable cfg st 0 (sendOf rq pay) nh' dg' st'' ∧
        dg'.header.totalLength.toNat ≤ Whole.sendLimit4 cfg st q.pmtu4 (sendOf rq pay) := by
  dsimp only
  intro pay hpay
  rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
  exact absurd hfit (ipNative_built4_over (e6 := e6) (g6 := g6) (st := st) hdst_eq hgt hcap hpay hbd').not_ge

#print axioms ipNative_send4_no_fit_of_tooLarge

end StackGlue.Poll
