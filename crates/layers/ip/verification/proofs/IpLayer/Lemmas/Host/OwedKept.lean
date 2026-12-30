import IpLayer.Lemmas.Reconfig.Revalidated
import IpLayer.Lemmas.Host.OwedHop4
import IpLayer.Top.Admission.RecheckAll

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

/-- The IPv6 recheck keeps an owed frame whose source is held, with its hop. -/
private theorem revalidate_frame6_kept (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) {f : StackBoundary.Frame} (begun : Bool) (wire_ : OwedWire c.mtu.val f)
    (ready : begun = false → OwedFrameOk c e4 e6 g4 g6 redir f) (held : OwedSourceHeld (hostOf c e4 e6 g4 g6) f) :
    revalidate_frame6 c.gateway6 e6 begun f = some f := by
  by_cases family : f.nextHop.length = 4
  · simp only [revalidate_frame6, family, ↓reduceIte]
  have six := Bool.not_eq_false _ ▸ wire_.family.not.mp family
  have ipv6 : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 := of_decide_eq_true six
  obtain ⟨dst, key, runs⟩ := revalidate_frame6_six c e4 e6 g4 g6 family ipv6
  rw [(runs begun).1 (by simpa only [OwedSourceHeld, ipv6, and_self, ↓reduceIte] using held)]
  cases begun with
  | true => rfl
  | false =>
    have first := ((ready rfl).2 st hp).1
    simp only [six, ↓reduceIte, key] at first
    obtain ⟨_, hop, eq⟩ := IpLayerRedirect.owedHop6 c e4 e6 g4 g6 redir st hp _ dst _ _ first
    simp only [Bool.false_eq_true, ↓reduceIte, hop, Option.map_some, ← eq]

/-- The IPv6 pass of the recheck leaves the owed queue as it was. -/
theorem recheck6_same (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (fs : List StackBoundary.Frame) (ok : OwedOk c e4 e6 g4 g6 redir fs)
    (held : ∀ f ∈ fs, OwedSourceHeld (hostOf c e4 e6 g4 g6) f) :
    IpLayerTop.recheckAll (revalidate_frame6 c.gateway6 e6) fs = fs :=
  IpLayerTop.recheckAll_same
    (fun f there => revalidate_frame6_kept c e4 e6 g4 g6 redir st hp true (ok.wire f there) nofun (held f there))
    fun f there => revalidate_frame6_kept c e4 e6 g4 g6 redir st hp false (ok.ready f there).1 (fun _ => ok.ready f there)
      (held f ((List.dropWhile_sublist _).subset there))

/-- When the IPv6 addresses or router change, the owed messages kept go from addresses held. -/
theorem revalidated_held {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c' : Config}
    {e4 : List Cidr4} {e6 e6' : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {st : HostPaths}
    {owed' : List StackBoundary.Frame} (inv : IpInv mem c e4 e6 g4 g6 s q)
    (held : ∀ f ∈ q.owed, OwedSourceHeld (hostOf c e4 e6 g4 g6) f)
    (kept : Whole.EachOwed (Whole.Revalidated6 (hostOf c' e4 e6' g4 g6) st) q.owed owed') :
    ∀ f ∈ owed', OwedSourceHeld (hostOf c' e4 e6' g4 g6) f := by
  have each {begun owed owed'} (some_ : owed ⊆ q.owed) (kept : Whole.Revalidated6 (hostOf c' e4 e6' g4 g6) st begun owed owed') :=
    revalidated_owedSource (cfg := hostOf c e4 e6 g4 g6) (cfg' := hostOf c' e4 e6' g4 g6) rfl kept
      (fun f member four => of_decide_eq_false ((inv.owedOk.wire f (some_ member)).family.mp four))
      fun f member => held f (some_ member)
  obtain ⟨_, _, _, rest, others, rfl⟩ := kept
  exact List.forall_mem_append.mpr
    ⟨each (List.takeWhile_sublist _).subset rest, each (List.dropWhile_sublist _).subset others⟩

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
    (ok_ : OwedOk h.config e4 e6 g4 g6 (redirOf h) fs)
    (held : ∀ f ∈ fs, OwedSourceHeld (hostOf h.config e4 e6 g4 g6) f) :
    nativeRechecked mem h .V4 now fs = fs := by
  have frame (f) (there : f ∈ fs) := rechecked4 mem laws h read fits same empty routed now (owed_frame_form owed there)
      (ok_.wire f there)
    (held f there)
  refine IpLayerTop.recheckAll_same (fun f there => ?_) fun f there => ?_
  · obtain ⟨-, runs⟩ | ⟨-, _, _, _, -, runs⟩ := frame f there
    · exact runs true
    · exact (runs true).trans (ite_eq_left (ok_.legal f there))
  · obtain ⟨-, runs⟩ | ⟨family, s, d, t, key, runs⟩ := frame f ((List.dropWhile_sublist _).subset there)
    · exact runs false
    have ready := ok_.ready f there
    have first := (ready.2 st hp).1
    simp only [ready.1.family.mp family, Bool.false_eq_true, ↓reduceIte, key] at first
    obtain ⟨y, chosen, eq⟩ := IpLayerRedirect.owedHop4 h.config e4 e6 g4 g6 (redirOf h) st hp s d t _ first
    refine (runs false).trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte, chosen, Option.map_some, ← eq]

end IpLayerOwedKept
