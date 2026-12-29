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
  have hlimit : Whole.sendLimit4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) taken)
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
  rw [hlimit] at hfit
  obtain ⟨b, henc'⟩ := hbd'.fields.encodes
  have hpay' := hbd'.fields.payload_eq
  have hlen_ge : 20 + dg'.payload.length ≤ dg'.header.totalLength.toNat := by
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
  have hpay_len : dg'.payload.length = rq.payload.val := by
    dsimp only [sendOf, RfcFormIpReading.ipSendOf] at hpay'
    rw [hpay', hpay]
  omega

end NativeHeaderRefusalsAux

#print axioms ipNative_header_never_variant_cases
#print axioms ipNative_send4_no_fit_of_tooLarge

end StackGlue.Poll
