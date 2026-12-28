import IpLayer.Lemmas.Host.OwedKept
import IpLayer.Lemmas.Setters.Gateway4Host
import IpLayer.Effect.Constants

/-! # The IPv4 recheck of the owed messages after the default gateway changed

With no static route, the native IPv4 recheck sends an owed IPv4 message from an address the host
holds to the first hop its path has now (`owed_hop4_now`), and drops it when the path has none. So
after `Ip::set_gateway4` the owed messages left are the formal host's (`Whole.Revalidated4`), and
each is ready for `Step.out` under the new gateway and Redirect (`recheck4_gateway`). -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The native IPv4 decision for a well-formed owed message from a source the host may send from
is the first hop the host's route gives its path now. -/
theorem owed_hop4_now (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {c0 : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true → staticOrDefault4 h.config e4 none = some h.redirect4_router)
    (now : U64) (packet : Slice U8)
    (formed : WellFormed4 (wire packet.val)) (clean : Clean4 (wire packet.val))
    (source : (hostOf c0 e4 e6 g4 g6).local4 (source4 (wire packet.val)) = true ∨
      (source4 (wire packet.val) = List.replicate 4 0 ∧
        FictionetSpec.Ip.v4Protocol (wire packet.val) = 2))
    (s d : U32) (t : U8)
    (key : Whole.key4 (wire packet.val) = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩) :
    nativeOwedPacketHop4 mem h packet now =
      ok ((hop4For h.config e4 (redirOf h) s d t).map
        fun y => Address.V4 (core.num.U32.to_be_bytes y)) := by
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
    cases chosen : hop4For h.config e4 (redirOf h) s d t with
    | none => simp only [↓reduceIte, run, routedEq, chosen, bind_ok, Option.map_none]
    | some y => simp only [↓reduceIte, run, routedEq, chosen, bind_ok, (addrOf_v4 y).1, Option.map_some]

/-- After the IPv4 default gateway changed, the native IPv4 recheck leaves the owed messages the
formal host keeps (`Whole.Revalidated4`), each ready for `Step.out` under the new gateway and
Redirect. -/
theorem recheck4_gateway (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (g : U32) (e4 : List Cidr4)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (st : HostPaths) (hp : PathsInv c redir st) (st' : HostPaths)
    (hp' : PathsInv h.config (redirOf h) st') (hc : h.config = { c with gateway4 := g })
    {s4 : Slice Cidr4} (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true → staticOrDefault4 h.config e4 none = some h.redirect4_router)
    (clock : U64) (fs : List StackBoundary.Frame)
    (form : ∀ f ∈ fs, ∃ (hop : Address) (packet : Slice U8), f = ⟨addrOf hop, wire packet.val, 0⟩)
    (ok_ : ∀ f ∈ fs, OwedFrameOk c e4 e6 g4 g6 redir f)
    (held : ∀ f ∈ fs, OwedSourceHeld (hostOf c e4 e6 g4 g6) f) :
    Whole.Revalidated4 (hostOf h.config e4 e6 g4 g6) st' fs (nativeRechecked mem h .V4 clock fs) ∧
      ∀ f ∈ nativeRechecked mem h .V4 clock fs, OwedFrameOk h.config e4 e6 g4 g6 (redirOf h) f := by
  induction fs with
  | nil => exact ⟨.nil, fun _ none_ => by cases none_⟩
  | cons f rest ih =>
    obtain ⟨tail, tailOk⟩ := ih (fun x m => form x (by simp [m])) (fun x m => ok_ x (by simp [m]))
      (fun x m => held x (by simp [m]))
    have cons_ : nativeRechecked mem h .V4 clock (f :: rest) =
        match (nativeObservedHop mem h .V4 clock f).map
          (fun hop => { f with nextHop := addrOf hop }) with
        | some f' => f' :: nativeRechecked mem h .V4 clock rest
        | none => nativeRechecked mem h .V4 clock rest := by
      unfold nativeRechecked
      rw [List.filterMap_cons]
      cases (nativeObservedHop mem h .V4 clock f).map (fun hop => { f with nextHop := addrOf hop }) <;> rfl
    rw [cons_]
    have good := ok_ f (by simp)
    have heldF := held f (by simp)
    obtain ⟨hop, packet, rfl⟩ := form f (by simp)
    cases hop with
    | V6 octets =>
      rw [nativeObservedHop_eq (nativeOwedFrameDecision_form _ _ _ _ _ _ _)]
      have family : (addrOf (.V6 octets)).length ≠ 4 := by simp [addrOf, wire]
      refine ⟨.keep6 family tail, fun x member => ?_⟩
      rcases List.mem_cons.mp member with rfl | later
      · rw [hc]
        exact owedFrameOk_gateway4_v6 c g e4 e6 g4 g6 redir _ st hp _
          (owed_ipv6_of_hop c e4 e6 g4 g6 redir st hp _ good family) good
      · exact tailOk x later
    | V4 octets =>
      have family : (addrOf (.V4 octets)).length = 4 := by simp [addrOf, wire]
      have ipv4 := IpLayerOwedKept.owed_ipv4_of_hop c e4 e6 g4 g6 redir st hp _ good family
      have is4 : decide ((wire packet.val).length ≥ 40 ∧ byteAt (wire packet.val) 0 / 16 = 6) =
          false := by simpa using ipv4
      unfold OwedSourceHeld at heldF
      rw [ite_eq_right ipv4] at heldF
      obtain ⟨formed, source⟩ := heldF
      have clean : Clean4 (wire packet.val) := (good.2.2.1 is4).2.2.1
      obtain ⟨s, d, t, key⟩ := IpLayerRedirect.key4_form (wire packet.val) formed.1
      have run := owed_hop4_now mem laws h read fits same empty routed clock packet formed clean source
        s d t key
      rw [nativeObservedHop_eq ((nativeOwedFrameDecision_form mem h .V4 clock (.V4 octets)
        packet 0).trans (congrArg some run))]
      have route := firstHop4_of_hop4For h.config e4 e6 g4 g6 (redirOf h) st' hp' s d t
      cases chosen : hop4For h.config e4 (redirOf h) s d t with
      | none =>
        rw [chosen] at route
        refine ⟨.drop4 family (.inr ?_) tail, tailOk⟩
        rw [key]
        exact route
      | some y =>
        rw [chosen] at route
        have hopEq : addrOf (Address.V4 (core.num.U32.to_be_bytes y)) = natBytes 4 y.val :=
          (addrOf_v4 y).2
        simp only [Option.map_some]
        rw [hopEq]
        refine ⟨.keep4 family ?_ (by rw [key]; exact route.1) tail, fun x member => ?_⟩
        · unfold Whole.SourceHeld4
          rcases source with own | unspecified
          · left
            rw [hostOf_local4] at own ⊢
            exact own
          · exact .inr unspecified
        · rcases List.mem_cons.mp member with rfl | later
          · have chosen' : hop4For { c with gateway4 := g } e4 (redirOf h) s d t = some y := by
              rw [← hc]; exact chosen
            rw [hc]
            exact owedFrameOk_gateway4_v4 c g e4 e6 g4 g6 redir (redirOf h) _ is4 good s d t key y
              chosen'
          · exact tailOk x later

end IpLayerSetters
