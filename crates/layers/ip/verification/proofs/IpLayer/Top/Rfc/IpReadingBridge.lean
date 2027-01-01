import IpLayer.Lemmas.UnresolvedHop
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Step.Send
import IpLayer.Step.V4.Refused
import IpLayer.Step.V6.Icmp
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.StepPaths
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.SpecFields.StepSend

/-! # Bridge lemmas between `IpLayer*` and `RfcFormIpReading`

This file: `ipWire_eq_wire`, `ipAddrOf_eq`, `step_hopLost`, `ipCastOf_eq`, `ipSpecOf_eq`, `ipSendRefusalOf_eq`,
`ipSendOf_eq`, `readUp4_to_reading`, `readUp6_to_reading`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Bridge lemmas between `IpLayer*` and `RfcFormIpReading` -/

theorem ipWire_eq_wire (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl

theorem ipAddrOf_eq (a : fictionet_core.addresses.Address) :
    RfcFormIpReading.ipAddrOf a = addrOf a := by
  cases a <;> rfl

/-- A host that forgets the routes through a next hop its link gave up takes `linkUnreachable`. -/
theorem step_hopLost (cfg : HostConfig) (q : Whole.State) (hop : fictionet_core.addresses.Address)
    (silent : Bool) (way : SameWay q.owed) :
    Whole.Step cfg ipChoices q (.linkUnreachable (RfcFormIpReading.ipAddrOf hop) silent) (IpLayerDropTo.hopLost hop q) := by
  rw [ipAddrOf_eq]
  exact ⟨way, _, ⟨.inl rfl, fun _ => rfl⟩, rfl⟩

theorem ipCastOf_eq (c : fictionet_interface_packets.LinkCast) :
    RfcFormIpReading.ipCastOf c = castOf c := by
  cases c <;> rfl

private theorem ipSpecOf_eq (dst : List UInt8) (sp : fictionet_interface_datagrams.Specific) :
    RfcFormIpReading.ipSpecOf dst sp = specOf dst sp := by
  cases sp <;> rfl

theorem ipSendRefusalOf_eq (f : fictionet_interface_datagrams.SendRefusal) :
    RfcFormIpReading.ipSendRefusalOf f = sendRefusalOf f := by
  cases f <;> rfl

theorem ipSendOf_eq (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (pay : List UInt8) :
    RfcFormIpReading.ipSendOf rq pay = sendOf rq pay := rfl

/-- The unit of a request without options is all payload. -/
theorem ipSendOf_payload {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (bare : rq.options.len = 0#u8) (unit : List UInt8) : (RfcFormIpReading.ipSendOf rq unit).payload = unit :=
  congrArg (·.payload) (IpLayerSend.sendOf_bare (by simp [bare, Whole.optionsLength]))

theorem readUp4_to_reading
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (u' : Whole.Up) (h : ReadUp4 u u') :
    RfcFormIpReading.ipReading.up (.record u) u' := by
  cases u with
  | Upward up =>
    cases up with
    | Transport pr d =>
      cases u' with
      | upward up' =>
        cases up' with
        | transport pr' r =>
          obtain ⟨hpr, hd⟩ := h
          refine ⟨hpr, Or.inl ?_⟩
          simpa only [RfcFormIpReading.ipReadDg4, ReadDatagram4, ipWire_eq_wire, ipSpecOf_eq, ipCastOf_eq] using hd
        | _ => cases h
      | _ => cases h
    | Error pr e =>
      cases u' with
      | upward up' =>
        cases up' with
        | error pr' r =>
          obtain ⟨hpr, he⟩ := h
          refine ⟨hpr, Or.inl ?_⟩
          simpa only [RfcFormIpReading.ipReadErr4, ReadError4, ipWire_eq_wire, ipSpecOf_eq] using he
        | _ => cases h
      | _ => cases h
  | ProbeDue _ _ => cases h

theorem readUp6_to_reading
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (u' : Whole.Up) (h : ReadUp6 u u') :
    RfcFormIpReading.ipReading.up (.record u) u' := by
  cases u with
  | Upward up =>
    cases up with
    | Transport pr d =>
      cases u' with
      | upward up' =>
        cases up' with
        | transport pr' r =>
          obtain ⟨hpr, hd⟩ := h
          refine ⟨hpr, Or.inr ?_⟩
          unfold RfcFormIpReading.ipReadDg6
          simp only [ipWire_eq_wire, ipSpecOf_eq]
          rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11, h12, h13, h14, h15, h16⟩
          cases hdl : d.link <;> simp [hdl, bne] at h9 ⊢ <;> exact h9
        | _ => cases h
      | _ => cases h
    | Error pr e =>
      cases u' with
      | upward up' =>
        cases up' with
        | error pr' r =>
          obtain ⟨hpr, he⟩ := h
          refine ⟨hpr, Or.inr ?_⟩
          simpa only [RfcFormIpReading.ipReadErr6, ReadError6, ipWire_eq_wire, ipSpecOf_eq] using he
        | _ => cases h
      | _ => cases h
  | ProbeDue _ _ => cases h

end IpLayerTop
