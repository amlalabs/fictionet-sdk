import IpLayer.Lemmas.Reconfig.Revalidated
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.NativeOwedAnswers
import IpLayer.Effect.Constants

/-! # The recheck of the owed messages keeps one that goes from an address held

`Ip::set_any_ip` rechecks the owed messages of both families. With no static route, an owed
message from an address the host holds (`OwedSourceHeld`) has the hop the host's route gives its
path now, so each pass leaves the queue as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerOwedKept

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An IPv6 path has one first hop. -/
theorem hop6_of_firstHop (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src : List UInt8) (dst : U128) (tos : Nat) (hop : List UInt8)
    (first : FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop) :
    ∃ y, hop6Of c.gateway6 e6 dst = some y ∧ hop = natBytes 16 y.val := by
  have found := firstHop6_of_hop6 c e4 e6 g4 g6 redir st hp src dst tos
  have hd := direct6_iff c e4 e6 g4 g6 dst
  have remoteGateway : ∀ g : List UInt8,
      direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false →
      c.gateway6 ≠ 0#u128 → g = natBytes 16 c.gateway6.val →
      ∃ y, hop6Of c.gateway6 e6 dst = some y ∧ g = natBytes 16 y.val := by
    intro g remote some_ eq
    have no : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
        e6.networks.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
          (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := fun yes => by
      have : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = true := by
        simpa [direct] using hd.mpr yes
      rw [this] at remote; cases remote
    exact ⟨c.gateway6, by unfold hop6Of; rw [ite_eq_right no, ite_eq_right some_], eq⟩
  cases first with
  | onLink here =>
    have yes := hd.mp (by simpa [direct] using here)
    exact ⟨dst, by unfold hop6Of; rw [ite_eq_left yes], rfl⟩
  | cached e remote foundE _ _ _ =>
    have member := List.mem_of_find?_eq_some foundE
    have key := List.find?_some foundE
    simp only [decide_eq_true_eq] at key
    obtain ⟨some_, eq, _⟩ := (hp.2.2.1 e member).1 (by rw [key])
    exact remoteGateway _ remote some_ eq
  | byDefault g remote _ listed _ _ =>
    by_cases hg : c.gateway6 = 0#u128
    · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
    · have : hop = natBytes 16 c.gateway6.val := by
        simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] using listed
      exact remoteGateway _ remote hg this

/-- The IPv6 recheck keeps an owed frame whose source is held, with its hop. -/
theorem revalidate_frame6_kept (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (f : StackBoundary.Frame)
    (ok : OwedFrameOk c e4 e6 g4 g6 redir f) (held : OwedSourceHeld (hostOf c e4 e6 g4 g6) f) :
    revalidate_frame6 c.gateway6 e6 f = some f := by
  have first := (ok.2.2.2 st hp).1
  by_cases family : f.nextHop.length = 4
  · simp only [revalidate_frame6, family, ↓reduceIte]
  · by_cases ipv6 : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6
    · have version : 40 ≤ f.bytes.length ∧ v6Version f.bytes = 6 := ipv6
      simp only [OwedSourceHeld, ipv6, and_self, ↓reduceIte] at held
      have src := (sourceHeld6_iff c e4 e6 g4 g6 f.bytes ipv6.1).mp held
      simp only [ge_iff_le, ipv6, and_self, decide_true, ↓reduceIte] at first
      set dst : U128 := ⟨BitVec.ofNat 128 (v6Dst f.bytes)⟩ with hdst
      have hdv : dst.val = v6Dst f.bytes := by
        change (BitVec.ofNat 128 (v6Dst f.bytes)).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (beNat_lt _ 24 16)
      have key : Whole.key6 f.bytes =
          ⟨true, source6 f.bytes, natBytes 16 dst.val, trafficClass6 f.bytes⟩ := by
        unfold Whole.key6
        rw [IpLayerV6.destination6_eq _ ipv6.1, hdv]
      rw [key] at first
      obtain ⟨y, hop, eq⟩ := hop6_of_firstHop c e4 e6 g4 g6 redir st hp _ dst _ _ first
      simp only [revalidate_frame6, family, version, and_self, ↓reduceIte]
      rw [ite_eq_left src, hop]
      simp only [Option.map_some, ← eq]
    · exfalso
      have v4 := (ok.2.2.1 (by simpa using ipv6))
      have no6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by
        simpa using ipv6
      simp only [no6, Bool.false_eq_true, ↓reduceIte] at first
      obtain ⟨⟨d, meaning, _⟩, _⟩ := v4
      obtain ⟨s, t, tos, key⟩ :=
        IpLayerRedirect.key4_form f.bytes (IpLayerRedirect.ipv4Meaning_len meaning)
      rw [key] at first
      obtain ⟨y, _, eq⟩ := (IpLayerV4.firstHop4_iff_hop4For c e4 e6 g4 g6 redir st hp s t tos _).mp first
      exact family (by rw [eq]; simp [natBytes])

/-- The hop an owed IPv4 frame has is the one the host's route gives its path now. -/
theorem owed4_hop (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (f : StackBoundary.Frame) (ok : OwedFrameOk c e4 e6 g4 g6 redir f)
    (ipv4 : ¬ (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6)) :
    ∃ (s d : U32) (t : U8) (y : U32),
      Whole.key4 f.bytes = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ ∧
        hop4For c e4 redir s d t = some y ∧ f.nextHop = natBytes 4 y.val := by
  have first := (ok.2.2.2 st hp).1
  have no6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by simpa using ipv4
  simp only [no6, Bool.false_eq_true, ↓reduceIte] at first
  obtain ⟨⟨_, meaning, _⟩, _⟩ := ok.2.2.1 no6
  obtain ⟨s, d, t, key⟩ :=
    IpLayerRedirect.key4_form f.bytes (IpLayerRedirect.ipv4Meaning_len meaning)
  rw [key] at first
  obtain ⟨y, hop, eq⟩ := (IpLayerV4.firstHop4_iff_hop4For c e4 e6 g4 g6 redir st hp s d t _).mp first
  exact ⟨s, d, t, y, key, hop, eq⟩

/-- The IPv6 pass of the recheck leaves the owed queue as it was. -/
theorem recheck6_same (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (fs : List StackBoundary.Frame)
    (ok : ∀ f ∈ fs, OwedFrameOk c e4 e6 g4 g6 redir f)
    (held : ∀ f ∈ fs, OwedSourceHeld (hostOf c e4 e6 g4 g6) f) :
    fs.filterMap (revalidate_frame6 c.gateway6 e6) = fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    rw [List.filterMap_cons, revalidate_frame6_kept c e4 e6 g4 g6 redir st hp f
      (ok f (by simp)) (held f (by simp))]
    simp only [ih (fun g h => ok g (by simp [h])) (fun g h => held g (by simp [h]))]

/-- The native IPv4 decision for an owed message whose source is held is the hop it has. -/
theorem owed_hop4_kept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths) (hp : PathsInv h.config (redirOf h) st)
    {s4 : Slice Cidr4} (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true → staticOrDefault4 h.config e4 none = some h.redirect4_router)
    (now : U64) (hop : Address) (packet : Slice U8) (tos : Nat)
    (ok_ : OwedFrameOk h.config e4 e6 g4 g6 (redirOf h) ⟨addrOf hop, wire packet.val, tos⟩)
    (held : OwedSourceHeld (hostOf h.config e4 e6 g4 g6) ⟨addrOf hop, wire packet.val, tos⟩)
    (ipv4 : ¬ (40 ≤ (wire packet.val).length ∧ byteAt (wire packet.val) 0 / 16 = 6)) :
    ∃ kept, nativeOwedPacketHop4 mem h packet now = ok (some kept) ∧ addrOf kept = addrOf hop := by
  obtain ⟨s, d, t, y, key, route, eq⟩ := owed4_hop h.config e4 e6 g4 g6 (redirOf h) st hp _ ok_ ipv4
  unfold OwedSourceHeld at held
  rw [ite_eq_right ipv4] at held
  obtain ⟨formed, source⟩ := held
  have clean : Clean4 (wire packet.val) := (ok_.2.2.1 (by simpa using ipv4)).2.2.1
  obtain ⟨decoded, parse, taken⟩ := ok_of_spec (IpLayerV4.taken_spec packet)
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
          exact (IpLayerV4.local4_hostOf_iff h.config e4 e6 g4 g6 s).mp own
      · have unspecified : header.source = 0#u32 := by
          rw [srcEq]
          refine UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt s) (u32_lt 0#u32) ?_)
          rw [← srcBytes, zero]
          decide
        have igmp_ : header.protocol = igmp.PROTOCOL :=
          UScalar.eq_of_val_eq (by rw [taken.protocol_eq, protocol, IpEffect.igmp_PROTOCOL_eq]; rfl)
        rw [ite_eq_left ⟨unspecified, igmp_⟩]
    obtain ⟨routed, run, routedEq⟩ := ok_of_spec (next_hop4_for_at_spec mem h s4 read fits empty
      (by rw [same]; exact routed) header.source header.destination header.tos now
      (IpLayerNoRoutes.ownSource4_noRoutes laws empty header.source))
    rw [srcEq, dstEq, tosEq, same, route] at routedEq
    refine ⟨.V4 (core.num.U32.to_be_bytes y), ?_, (addrOf_v4 y).2.trans eq.symm⟩
    unfold nativeOwedPacketHop4
    rw [parse, bind_ok]
    dsimp only
    rw [admitted, bind_ok]
    simp only [↓reduceIte, run, routedEq, bind_ok, (addrOf_v4 y).1]

/-- An owed message for a 4-octet next hop is an IPv4 one. -/
theorem owed_ipv4_of_hop (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (f : StackBoundary.Frame) (ok : OwedFrameOk c e4 e6 g4 g6 redir f)
    (family : f.nextHop.length = 4) : ¬ (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) := by
  intro ipv6
  have first := (ok.2.2.2 st hp).1
  simp only [ge_iff_le, ipv6, and_self, decide_true, ↓reduceIte] at first
  obtain ⟨d, key⟩ := IpLayerRedirect.key6_form f.bytes ipv6.1
  rw [key] at first
  obtain ⟨y, _, eq⟩ := hop6_of_firstHop c e4 e6 g4 g6 redir st hp _ d _ _ first
  rw [eq] at family
  simp [natBytes] at family

/-- When the IPv6 addresses or router change, the owed messages kept go from addresses held. -/
theorem revalidated_held {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c' : Config}
    {e4 : List Cidr4} {e6 e6' : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {st : HostPaths}
    {owed' : List StackBoundary.Frame} (inv : IpInv mem c e4 e6 g4 g6 s q)
    (held : ∀ f ∈ q.owed, OwedSourceHeld (hostOf c e4 e6 g4 g6) f)
    (kept : Whole.Revalidated6 (hostOf c' e4 e6' g4 g6) st q.owed owed') :
    ∀ f ∈ owed', OwedSourceHeld (hostOf c' e4 e6' g4 g6) f :=
  revalidated_owedSource (cfg := hostOf c e4 e6 g4 g6) rfl kept
    (fun f member => owed_ipv4_of_hop c e4 e6 g4 g6 _ q.paths inv.paths f (inv.owedOk f member)) held

/-- The IPv4 pass of the native recheck leaves the owed queue as it was. -/
theorem recheck4_same (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths) (hp : PathsInv h.config (redirOf h) st)
    {s4 : Slice Cidr4} (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true → staticOrDefault4 h.config e4 none = some h.redirect4_router)
    (now : U64) {fs : List StackBoundary.Frame}
    (owed : Owes mem h.icmp fs)
    (ok_ : ∀ f ∈ fs, OwedFrameOk h.config e4 e6 g4 g6 (redirOf h) f)
    (held : ∀ f ∈ fs, OwedSourceHeld (hostOf h.config e4 e6 g4 g6) f) :
    nativeRechecked mem h .V4 now fs = fs := by
  unfold nativeRechecked
  refine (List.filterMap_congr fun f member => ?_).trans (List.filterMap_some)
  obtain ⟨hop, packet, rfl⟩ := owed_frame_form owed member
  have good := ok_ _ member
  cases hop with
  | V6 _ => rw [nativeObservedHop_eq (nativeOwedFrameDecision_form _ _ _ _ _ _ _)]; rfl
  | V4 octets =>
    obtain ⟨kept, run, eq⟩ := owed_hop4_kept mem laws h e4 e6 g4 g6 st hp read fits same empty routed now _
      packet _ good (held _ member)
      (owed_ipv4_of_hop _ e4 e6 g4 g6 _ st hp _ good (by simp [addrOf, wire]))
    rw [nativeObservedHop_eq ((nativeOwedFrameDecision_form mem h .V4 now (.V4 octets) packet 0).trans
      (congrArg some run))]
    exact congrArg some (by dsimp only; rw [eq])

end IpLayerOwedKept
