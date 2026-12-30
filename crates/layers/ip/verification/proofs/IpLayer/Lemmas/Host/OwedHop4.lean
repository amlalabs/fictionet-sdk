import IpLayer.Inv.OwedOk
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.NativeOwedAnswers
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Effect.Constants

/-! # The IPv4 recheck of one owed message

With no static route, the recheck leaves a message for an IPv6 next hop as it is, and sends an IPv4 one from an address the
host holds to the first hop its path has now, or drops it when the path has none. The rest of a datagram that has begun to
leave keeps its hop, or is dropped when that is a router's address and a broadcast address now (`rechecked4`). -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The native IPv4 decision for a well-formed owed message from a source the host may send from
is the first hop the host's route gives its path now, or for the rest of a datagram that has `begun` to leave the `old` one, unless
that is a router's address and a broadcast address now. -/
private theorem owed_hop4_now (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {c0 : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true → staticOrDefault4 h.config e4 none = some h.redirect4_router)
    (now : U64) (packet : Slice U8) (begun : Bool) (old : Std.Array U8 4#usize)
    (formed : WellFormed4 (wire packet.val)) (clean : Clean4 (wire packet.val))
    (source : (hostOf c0 e4 e6 g4 g6).local4 (source4 (wire packet.val)) = true ∨
      (source4 (wire packet.val) = List.replicate 4 0 ∧
        FictionetSpec.Ip.v4Protocol (wire packet.val) = 2))
    (s d : U32) (t : U8)
    (key : Whole.key4 (wire packet.val) = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩) :
    nativeOwedPacketHop4 mem h packet begun (.V4 old) now =
      ok (if begun then
          if LinkBroadcastLegal (hostOf c0 e4 e6 g4 g6) (Whole.key4 (wire packet.val)) (addrOf (.V4 old)) then some (.V4 old) else
              none
        else (hop4For h.config e4 (redirOf h) s d t).map fun y => .V4 (core.num.U32.to_be_bytes y)) := by
  obtain ⟨decoded, parse, taken⟩ := IpLayerRoutes.ok_of_spec (IpLayerV4.taken_spec packet)
  cases decoded with
  | none => exact absurd ⟨formed, clean⟩ taken
  | some header =>
    have long : 20 ≤ (wire packet.val).length := formed.1
    have srcBytes : source4 (wire packet.val) = natBytes 4 s.val := congrArg PathKey.source key
    have dstBytes : destination4 (wire packet.val) = natBytes 4 d.val :=
      congrArg PathKey.destination key
    have tosVal : v4Tos (wire packet.val) = t.val := congrArg PathKey.tos key
    have srcEq : header.source = s := UScalar.eq_of_val_eq (by
      refine natBytes4_inj _ _ (u32_lt _) (u32_lt s) (Eq.trans ?_ srcBytes)
      rw [taken.source_eq]
      rw [source4, IpLayerOwedSource.slice_eq _ 12 4 (by omega)]
      rfl)
    have dstEq : header.destination = d := UScalar.eq_of_val_eq (by
      refine natBytes4_inj _ _ (u32_lt _) (u32_lt d) (Eq.trans ?_ dstBytes)
      rw [taken.destination_eq]
      rw [destination4, IpLayerOwedSource.slice_eq _ 16 4 (by omega)]
      rfl)
    have tosEq : header.tos = t := UScalar.eq_of_val_eq (by rw [taken.tos_eq, tosVal])
    have admitted : (if header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL then ok true
        else Host.sends_from4 mem h header.source) = ok true := by
      rcases source with own | ⟨zero, protocol⟩
      · split
        · rfl
        · rw [srcEq]
          refine IpLayerSendsFrom.sends_from4_local mem h read fits same ?_
          rw [srcBytes] at own
          exact (IpLayerV4.local4_hostOf_iff c0 e4 e6 g4 g6 s).mp own
      · have unspecified : header.source = 0#u32 := by
          rw [srcEq]
          refine UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt s) (u32_lt 0#u32) ?_)
          rw [← srcBytes, zero]
          decide
        have igmp_ : header.protocol = igmp.PROTOCOL :=
          UScalar.eq_of_val_eq (by rw [taken.protocol_eq, protocol, IpEffect.igmp_PROTOCOL_eq]; rfl)
        rw [ite_eq_left ⟨unspecified, igmp_⟩]
    obtain ⟨routed, run, routedEq⟩ := IpLayerRoutes.ok_of_spec (next_hop4_for_at_spec mem h s4 read
      fits empty (by rw [same]; exact routed) header.source header.destination header.tos now
      (IpLayerNoRoutes.ownSource4_noRoutes laws empty header.source))
    rw [srcEq, dstEq, tosEq, same] at routedEq
    unfold nativeOwedPacketHop4
    rw [parse, bind_ok]
    dsimp only
    rw [admitted, bind_ok]
    cases begun with
    | true =>
      have kept := kept_hop4_eq mem h read fits c0 e6 g4 g6 old header.destination (k := Whole.key4 (wire packet.val)) rfl
        (dstEq ▸ dstBytes)
      rw [same] at kept
      simpa only [↓reduceIte] using kept
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, run, routedEq, bind_ok]
      cases hop4For h.config e4 (redirOf h) s d t <;> simp [(addrOf_v4 _).1]

/-- What the IPv4 recheck makes of an owed message that goes from an address the host holds. -/
theorem rechecked4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {c0 : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true → staticOrDefault4 h.config e4 none = some h.redirect4_router)
    (now : U64) {f : StackBoundary.Frame} (form : ∃ (hop : Address) (packet : Slice U8), f = ⟨addrOf hop, wire packet.val, 0⟩)
    {mtu : Nat} (wire_ : OwedWire mtu f) (held : OwedSourceHeld (hostOf c0 e4 e6 g4 g6) f) :
    let recheck := fun begun => (nativeObservedHop mem h .V4 begun now f).map fun hop => { f with nextHop := addrOf hop }
    f.nextHop.length ≠ 4 ∧ (∀ begun, recheck begun = some f) ∨
    f.nextHop.length = 4 ∧ ∃ (s d : U32) (t : U8), Whole.key4 f.bytes = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ ∧
      ∀ begun, recheck begun =
        if begun then if LinkBroadcastLegal (hostOf c0 e4 e6 g4 g6) (Whole.frameKey f) f.nextHop then some f else none
        else (hop4For h.config e4 (redirOf h) s d t).map fun y => { f with nextHop := natBytes 4 y.val } := by
  obtain ⟨hop, packet, rfl⟩ := form
  cases hop with
  | V6 octets =>
    exact .inl ⟨by simp [addrOf, wire], fun begun => by
      dsimp only; rw [nativeObservedHop_eq (nativeOwedFrameDecision_form ..)]; rfl⟩
  | V4 octets =>
    have family : (addrOf (.V4 octets)).length = 4 := by simp [addrOf, wire]
    have four := wire_.family.mp family
    unfold OwedSourceHeld at held
    rw [ite_eq_right (of_decide_eq_false four)] at held
    obtain ⟨s, d, t, key⟩ := IpLayerRedirect.key4_form (wire packet.val) held.1.1
    refine .inr ⟨family, s, d, t, key, fun begun => ?_⟩
    have run := owed_hop4_now mem laws h read fits same empty routed now packet begun octets held.1 (wire_.four four).2.2 held.2
      s d t key
    dsimp only
    rw [nativeObservedHop_eq ((nativeOwedFrameDecision_form mem h .V4 begun now (.V4 octets) packet 0).trans (congrArg some run))]
    cases begun
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map, Function.comp_def, (addrOf_v4 _).2]
    · rw [show Whole.frameKey ⟨addrOf (.V4 octets), wire packet.val, 0⟩ = _ from ite_eq_right (Bool.eq_false_iff.mp four)]
      simp only [↓reduceIte, apply_ite (Option.map _), Option.map_some, Option.map_none]

end IpLayerDropTo
