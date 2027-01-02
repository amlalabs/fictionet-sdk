import IpLayer.Lemmas.RefusedCall
import IpLayer.Step.V4.Refused
import IpLayer.Step.V6.Icmp
import IpLayer.Top.Rfc.HandedBack

/-! # Datagrams the IP layer refuses (`Ip.refused`, IPv4 and IPv6)

This file: `RefusedPost`, `ip_refused_v4`, `ip_refused_v6`, and the helpers they use. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- `Ip.refused` takes the upper layer's refusal `why` of a record handed up, giving `s''`, related after
the events `es'` at the call's time, on time. -/
structure RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (now : U64)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es' : List Whole.Ev) : Prop where
  refused_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
    mem s now why = ok s''
  rel : IpRelCore mem H c e4 e6 g4 g6 ct s'' (l ++ es') (h ++ [.above (.refusal why)])
  at_clock : (Whole.wholeAnyIds4 H ipChoices).At
    ((Whole.wholeAnyIds4 H ipChoices).clock l now) es'
  on_time : Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es'
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)

/-- A record that no layer above took goes back to the host, which answers for a datagram by the call of its version. -/
private theorem ip_refused
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {now : U64}
    {u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (six : Bool) (packet : ∀ pr d, u = .Upward (.Transport pr d) →
      0 < d.packet.length ∧ (byteAt (wire d.packet.val) 0 / 16 = 6 ↔ six = true))
    (answers : ∀ pr d which (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State), u = .Upward (.Transport pr d) →
      IpInv mem c e4 e6 g4 g6 { s with host } q → ∃ h' es q',
        (if six then v6.refused mem host host.now d.link d.packet which
          else v4.refused mem host host.now d.link false d.packet which) = ok h' ∧
        GivenBack mem c e4 e6 g4 g6 { s with host } q host.now.val (wire d.packet.val) (castOf d.link) (handBackOf which) h' es q')
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    {why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))}
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' := by
  obtain ⟨q, hrq⟩ := hrel
  obtain ⟨eff, host, tick⟩ := host_tick_val mem s.host now
  obtain rfl := tick.host_eq
  have value := tick.eff_val
  have clock : (Whole.wholeAnyIds4 H ipChoices).clock l now = eff.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, ← hrq.now_eq]
    omega
  have later : s.host.now.val ≤ eff.val := by omega
  have inv := ipInv_with_now hrq.inv eff later (by have := hrq.inv.nowBelowMax; omega)
  obtain ⟨s', es, ends, rel, at_, onTime⟩ :=
    IpRelPre.handed_back (es₀ := []) (now := eff) hrq.runsInit (fun k r member _ => hrq.inv.sound k r member)
      (by rw [List.append_nil]; exact hrq.toIpRelPre) (fun _ member => absurd member List.not_mem_nil) hbu hupward later
      (fun pr e is => by have := herr_now pr e is; omega) (fun pr d which is => answers pr d which _ q is inv)
  refine ⟨s', es, { refused_eq := ?_, rel, at_clock := clock ▸ at_, on_time := clock ▸ onTime }⟩
  rcases ends with ⟨pr, e, rfl, rfl⟩ | ⟨pr, d, which, h', is, names, called, rfl⟩
  · exact refused_error ..
  · obtain ⟨some_, version⟩ := packet pr d is
    obtain ⟨b0, ver, read⟩ := ip_refused_version d.packet some_
    refine ip_refused_step mem s now eff _ h' _ d which b0 ver names tick.run read.not_empty read.first_eq read.shift_eq ?_
    have same : ver = 6#u8 ↔ six = true := by
      rw [← version, ← read.ver_val]
      exact ⟨fun is => by rw [is]; rfl, fun is => UScalar.eq_of_val_eq is⟩
    simpa only [same] using called

theorem ip_refused_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' :=
  ip_refused hrel false (fun pr d is => ⟨(htr pr d is).1, by rw [(htr pr d is).2]; decide⟩)
    (fun _ d which _ _ _ inv => v4_given_back inv _ d.link d.packet which) herr_now hupward hbu

theorem ip_refused_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
      (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
      limit6 (wire d.packet.val) ≤ U32.max)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' :=
  ip_refused hrel true (fun pr d is => ⟨by have := (htr pr d is).1; omega, by simp [(htr pr d is).2.1]⟩)
    (fun pr d which _ _ is inv => v6_given_back inv d.link d.packet which ⟨pr.val, (htr pr d is).2.2.1⟩) herr_now hupward hbu

end IpLayerTop
