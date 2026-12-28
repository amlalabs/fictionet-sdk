module

public import CoreProofs.Lemmas.Copies
public import FictionetLayerIp
import all Aeneas.Std.Core.Core
import all FictionetLayerIp.Groups.Acquiring
import all FictionetLayerIp.Groups.Cidr4
import all FictionetLayerIp.Groups.Cidr6
import all FictionetLayerIp.Groups.PathMtu4_Insts_CoreCloneClone_clone
import all FictionetLayerIp.Groups.Pmtu6_Insts_CoreCloneClone_clone
import all FictionetLayerIp.Groups.given_GivenAddrs
import all FictionetLayerIp.Groups.given_GivenRoutes
import all FictionetLayerIp.Groups.icmp_Icmp
import all FictionetLayerIp.Groups.icmp_Message
import all FictionetLayerIp.Groups.id4_Identifications
import all FictionetLayerIp.Groups.id6_Identifications
import all FictionetLayerIp.Groups.reasm_Reassembly
import all FictionetLayerIp.Groups.reasm_Reassembly_Insts_CoreCloneClone_clone
import all FictionetLayerIp.Groups.reasm_Slot_Insts_CoreCloneClone_clone
import all FictionetLayerIp.Groups.routes_Route4_Insts_CoreCloneClone_clone
import all FictionetLayerIp.Groups.routes_Route6_Insts_CoreCloneClone_clone

public section

/-! # `clone` of the IP layer

A clone of the IP layer is the layer itself: its addresses and routes, the
datagrams in reassembly, the ICMP messages owed, the path MTUs and the IPv4
identifications.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines.Storage

namespace IpClone

theorem identifications_copies : Copies id4.Identifications.Insts.CoreCloneClone := by
  intro x
  have next : core.array.CloneArray.clone core.clone.CloneU16 x.next = ok x.next :=
    copies_array (c := core.clone.CloneU16) (fun _ => rfl) _ x.next
  have «until» : core.array.CloneArray.clone core.clone.CloneU64 x.until = ok x.until :=
    copies_array (c := core.clone.CloneU64) (fun _ => rfl) _ x.until
  have key : (BuiltinClone (U64 × U64)).clone x.key = ok x.key := rfl
  simp [id4.Identifications.Insts.CoreCloneClone.clone, key, next, «until», lift]

section

variable {M A4 A6 R4 R6 Slots Reassembly Messages Bytes P4 P6 : Type}
  (memory : memory.Memory M A4 A6 R4 R6 Slots Reassembly Messages Bytes P4 P6)

theorem icmp_copies {m : core.clone.Clone M} {messages : core.clone.Clone Messages}
    {bytes : core.clone.Clone Bytes} (hmessages : Copies messages) (hbytes : Copies bytes) :
    Copies (icmp.Icmp.Insts.CoreCloneClone m memory messages bytes) := by
  intro x
  have hmessages := hmessages x.queue
  have hbytes := hbytes x.bytes
  simp [icmp.Icmp.Insts.CoreCloneClone.clone, hmessages, hbytes, lift]

theorem reassembly_copies {m : core.clone.Clone M} {octets : core.clone.Clone Reassembly}
    {slots : core.clone.Clone Slots} (hoctets : Copies octets) (hslots : Copies slots) :
    Copies (reasm.Reassembly.Insts.CoreCloneClone m memory octets slots) := by
  intro x
  have hoctets := hoctets x.memory
  have hslots := hslots x.slots
  simp [reasm.Reassembly.Insts.CoreCloneClone.clone, hoctets, hslots, lift]

theorem host_copies
    {icmp : core.clone.Clone (icmp.Icmp M A4 A6 R4 R6 Slots Reassembly Messages Bytes P4 P6)}
    {a4 : core.clone.Clone A4} {a6 : core.clone.Clone A6} {r4 : core.clone.Clone R4}
    {r6 : core.clone.Clone R6} {p4 : core.clone.Clone P4} {p6 : core.clone.Clone P6}
    (hicmp : Copies icmp) (ha4 : Copies a4) (ha6 : Copies a6) (hr4 : Copies r4)
    (hr6 : Copies r6) (hp4 : Copies p4) (hp6 : Copies p6) :
    Copies (Host.Insts.CoreCloneClone memory icmp a4 a6 r4 r6 p4 p6) := by
  intro x
  have hicmp := hicmp x.icmp
  have ha4 := ha4 x.v4
  have ha6 := ha6 x.v6
  have hr4 := hr4 x.routes4
  have hr6 := hr6 x.routes6
  have hp4 := hp4 x.pmtu4
  have hp6 := hp6 x.pmtu6
  have hi : id4.Identifications.Insts.CoreCloneClone.clone x.ident4 = ok x.ident4 :=
    identifications_copies x.ident4
  have hi6 : id6.Identifications.Insts.CoreCloneClone.clone x.ident6 = ok x.ident6 := by
    have key : (BuiltinClone (U64 × U64)).clone x.ident6.key = ok x.ident6.key := rfl
    simp [id6.Identifications.Insts.CoreCloneClone.clone, key, lift]
  simp [Host.Insts.CoreCloneClone.clone, hicmp, ha4, ha6, hr4, hr6, hp4, hp6, hi, hi6]

/-- A clone of the IP layer is the layer, on any memory whose own `Clone`
copies. -/
theorem ip_copies {m : core.clone.Clone M} {a4 : core.clone.Clone A4} {a6 : core.clone.Clone A6}
    {r4 : core.clone.Clone R4} {r6 : core.clone.Clone R6} {slots : core.clone.Clone Slots}
    {octets : core.clone.Clone Reassembly} {messages : core.clone.Clone Messages}
    {bytes : core.clone.Clone Bytes} {p4 : core.clone.Clone P4} {p6 : core.clone.Clone P6}
    (ha4 : Copies a4) (ha6 : Copies a6) (hr4 : Copies r4) (hr6 : Copies r6)
    (hslots : Copies slots) (hoctets : Copies octets) (hmessages : Copies messages)
    (hbytes : Copies bytes) (hp4 : Copies p4) (hp6 : Copies p6) :
    Copies (Ip.Insts.CoreCloneClone memory
      (Host.Insts.CoreCloneClone memory
        (icmp.Icmp.Insts.CoreCloneClone m memory messages bytes) a4 a6 r4 r6 p4 p6)
      (reasm.Reassembly.Insts.CoreCloneClone m memory octets slots)) := by
  intro x
  have hh : Host.Insts.CoreCloneClone.clone memory
      (icmp.Icmp.Insts.CoreCloneClone m memory messages bytes) a4 a6 r4 r6 p4 p6 x.host =
        ok x.host :=
    host_copies memory (icmp_copies memory (m := m) hmessages hbytes) ha4 ha6 hr4 hr6 hp4 hp6
      x.host
  have hr : reasm.Reassembly.Insts.CoreCloneClone.clone m memory octets slots x.reasm =
      ok x.reasm :=
    reassembly_copies memory (m := m) hoctets hslots x.reasm
  simp [Ip.Insts.CoreCloneClone.clone, hh, hr]

end

/-- The same on arrays of any sizes, with no hypothesis. -/
theorem arrays_copies {M : Type} {m : core.clone.Clone M}
    {nA4 nA6 nR4 nR6 nSlots nOctets nMessages nBytes nP4 nP6 : Usize}
    (memory : memory.Memory M (Array Cidr4 nA4) (Array Cidr6 nA6) (Array routes.Route4 nR4)
      (Array routes.Route6 nR6) (Array reasm.Slot nSlots) (Array U8 nOctets)
      (Array icmp.Message nMessages) (Array U8 nBytes) (Array PathMtu4 nP4) (Array Pmtu6 nP6)) :
    Copies (Ip.Insts.CoreCloneClone memory
      (Host.Insts.CoreCloneClone memory
        (icmp.Icmp.Insts.CoreCloneClone m memory
          (core.clone.CloneArray nMessages icmp.Message.Insts.CoreCloneClone)
          (core.clone.CloneArray nBytes core.clone.CloneU8))
        (core.clone.CloneArray nA4 Cidr4.Insts.CoreCloneClone)
        (core.clone.CloneArray nA6 Cidr6.Insts.CoreCloneClone)
        (core.clone.CloneArray nR4 routes.Route4.Insts.CoreCloneClone)
        (core.clone.CloneArray nR6 routes.Route6.Insts.CoreCloneClone)
        (core.clone.CloneArray nP4 PathMtu4.Insts.CoreCloneClone)
        (core.clone.CloneArray nP6 Pmtu6.Insts.CoreCloneClone))
      (reasm.Reassembly.Insts.CoreCloneClone m memory
        (core.clone.CloneArray nOctets core.clone.CloneU8)
        (core.clone.CloneArray nSlots reasm.Slot.Insts.CoreCloneClone))) :=
  ip_copies memory (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)

theorem given_addrs_copies : Copies given.GivenAddrs.Insts.CoreCloneClone := fun _ => rfl

theorem given_routes_copies : Copies given.GivenRoutes.Insts.CoreCloneClone := fun _ => rfl

end IpClone
