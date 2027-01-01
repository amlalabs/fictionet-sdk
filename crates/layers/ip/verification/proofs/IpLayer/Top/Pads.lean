import FictionetLayerIp
import LayerRfc
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Effect.Constants
import IpLayer.Top.NotOwnAnswer6

/-! # IP asks the link for no padding

`pads_nothing`: every header IP answers for a transport's unit (`header`,
`Host::header_for`) asks the link below for a least length of zero, so the
frame is never padded for IP's sake (`Calls.PadsNothing`, the fact the
whole-stack joins take of each layer above the link). The link pads a frame
to its own minimum (Ethernet's 60 octets) by its own rule; IP's datagram
carries its length in its header (Total Length, Payload Length), so padding
after it is not IP's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerPads
variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
local notation "ipTakes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem

private theorem header_to_shape {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {len : Usize}
    {most : U32} {hop : Option fictionet_core.addresses.Address}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (bounded : len.val ≤ 40) (header : header_to send len most hop = ok (.Now hd)) :
    hd.len.val ≤ 40 ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + send.payload.val ∧
      hd.requested.tos = send.tos := by
  cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
  | now _ length sum =>
    have room : len.val ≤ U32.max := by
      have : 40 ≤ U32.max := by scalar_tac
      omega
    obtain ⟨cast, value⟩ := IpLayerQueue.length_u32_ok len room
    cases Library.ok_inj (length.symm.trans cast)
    have added := UScalar.add_equiv (UScalar.cast .U32 len) send.payload
    rw [sum] at added
    exact ⟨bounded, rfl, added.2.1.trans (by rw [value]), rfl⟩

/-- A ready IPv4 header is the header produced for its chosen hop. -/
private theorem header4_to_now {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {dst : U32}
    {hop : Option fictionet_core.addresses.Address}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (run : Host.header4 mem h rq dst hop = ok (.Now hd)) : ∃ most, header_to rq v4.HEADER most hop = ok (.Now hd) := by
  obtain ⟨most, _, made⟩ := IpEffect.header4_run mem run
  exact ⟨most, made⟩

private theorem header4_shape {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {dst : U32}
    {hop : Option fictionet_core.addresses.Address}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (run : Host.header4 mem h rq dst hop = ok (.Now hd)) :
    hd.len.val ≤ 40 ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
      hd.requested.tos = rq.tos := by
  obtain ⟨_, made⟩ := header4_to_now mem run
  exact header_to_shape (by rw [IpEffect.v4_HEADER_eq]; scalar_tac) made

private theorem header4_hop {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {dst : U32}
    {hop : Option fictionet_core.addresses.Address} {located : Option U32}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (run : Host.header4 mem h rq dst hop = ok (.Now hd))
    (address : IpEffect.Address4 located hop) : ∃ a, hd.requested.next_hop = .V4 a := by
  obtain ⟨_, made⟩ := header4_to_now mem run
  cases (IpEffect.header_to_effect _ _ _ _ _).mp made with
  | now _ _ _ =>
    cases address with
    | some read =>
      simp only [fictionet_core.addresses.Address.v4, lift, Std.bind_ok] at read
      obtain rfl := Library.ok_inj read
      exact ⟨_, rfl⟩

/-- An IPv4 transport request that IP can forward has an IPv4 next hop. -/
theorem header_for_ipv4_hop (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    {destination : Std.Array U8 4#usize} (ipv4 : request.destination = .V4 destination)
    (read : Host.header_for mem s.host request = ok (.Now hd)) :
    ∃ a, hd.requested.next_hop = .V4 a := by
  cases (IpEffect.header_for_effect mem _ _ _).mp read with
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ address header => exact header4_hop mem header address
  | anyIp _ _ _ _ _ _ _ header =>
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
    | routed _ _ _ _ address header => exact header4_hop mem header address
  | v6 wrong _ _ | v6Refused wrong _ =>
    rw [ipv4] at wrong
    cases wrong

/-- The translated layer's prepared header retains the destination family. -/
theorem ipv4_header_hop (s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    {destination : Std.Array U8 4#usize} (ipv4 : request.destination = .V4 destination)
    (read : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem s request =
      ok (.Now hd, next)) : ∃ a, hd.requested.next_hop = .V4 a := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header at read
  obtain ⟨_, ready, same⟩ := Library.bind_ok_inv read
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj same)
  exact header_for_ipv4_hop mem s request hd ipv4 ready

/-- A ready IP header gives the complete datagram length and the request’s traffic class, with no padding. -/
theorem header_frame_shape (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.header_for mem s.host rq = ok (.Now hd)) :
    hd.len.val ≤ 40 ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
      hd.requested.tos = rq.tos := by
  cases (IpEffect.header_for_effect mem _ _ _).mp h with
  | unspecified _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ _ header => exact header4_shape mem header
  | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ _ header => exact header4_shape mem header
  | anyIp _ _ _ _ _ _ _ header =>
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
    | routed _ _ _ _ _ header => exact header4_shape mem header
  | v6 _ _ header => exact header_to_shape (by rw [IpLayerTop.v6_header_eq]; scalar_tac) header
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup => cases lookup with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now

/-- A ready IP header describes the complete datagram length and requires no padding. -/
theorem header_shape (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.header_for mem s.host rq = ok (.Now hd)) :
    hd.len.val ≤ 40 ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val := by
  obtain ⟨len, least, bytes, _⟩ := header_frame_shape mem s rq hd h
  exact ⟨len, least, bytes⟩

/-- Every header IP answers has least length zero. -/
theorem header_least (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (h : Host.header_for mem s.host rq = ok (.Now hd)) : hd.least.val = 0 :=
  (header_shape mem s rq hd h).2.1

/-- A ready IP header retains the IP state and asks for no padding. -/
theorem ready_header_state (s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (ready : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem s rq =
      ok (.Now hd, next)) : next = s ∧ hd.least.val = 0 := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header at ready
  obtain ⟨_, read, same⟩ := Library.bind_ok_inv ready
  cases Library.ok_inj same
  exact ⟨rfl, header_least mem s rq hd read⟩

#print axioms header_shape
#print axioms ready_header_state

/-- IP pads nothing (`PadsNothing`), in every state. -/
theorem pads_nothing : Machines.Calls.PadsNothing (ipTakes) (fun _ => True) := by
  intro s prepared rq hd _ h
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem s rq = _ at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header at h
  obtain ⟨_, read, same⟩ := Library.bind_ok_inv h
  cases Result.ok_injective same
  rw [header_least mem s rq hd read]
  exact Nat.zero_le _


end IpLayerPads
