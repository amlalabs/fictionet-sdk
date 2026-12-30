import IpLayer.Lemmas.Host.OwedHop4
import IpLayer.Lemmas.Queue.EachOwed
import IpLayer.Lemmas.Queue.OwedRecheck
import IpLayer.Lemmas.Setters.Gateway4Host

/-! # The IPv4 recheck of the owed messages after the default gateway changed

The native IPv4 recheck sends an owed IPv4 message to the first hop its path has now, and drops it when the path
has none (`rechecked4`). So after `Ip::set_gateway4` the owed messages left are the formal host's (`Whole.Revalidated4`), and
each is ready for `Step.out` under the new gateway and Redirect (`recheck4_gateway`). -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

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
    (way : Whole.SameWay fs) (ok_ : OwedOk c e4 e6 g4 g6 redir fs)
    (held : ∀ f ∈ fs, OwedSourceHeld (hostOf c e4 e6 g4 g6) f) :
    Whole.EachOwed (Whole.Revalidated4 (hostOf h.config e4 e6 g4 g6) st') fs (nativeRechecked mem h .V4 clock fs) ∧
      OwedOk h.config e4 e6 g4 g6 (redirOf h) (nativeRechecked mem h .V4 clock fs) := by
  have legal (f) (there : f ∈ fs) : LinkBroadcastLegal (hostOf h.config e4 e6 g4 g6) (Whole.frameKey f) f.nextHop :=
    legal_hostOf.mp (ok_.legal f there)
  have frame (f) (there : f ∈ fs) := rechecked4 mem laws h read fits same empty routed clock (form f there) (ok_.wire f there)
      (held f there)
  dsimp only at frame
  refine ⟨IpLayerTop.recheckAll_each way fun begun o some_ => ?_, ok_.recheck (by rw [hc]) hp' (fun f there f' made => ?_) fun f
      there f' made => ?_⟩
  · induction o with
    | nil => exact .nil
    | cons f rest ih =>
      have tail := ih fun g there => some_ (.tail _ there)
      have there := some_ List.mem_cons_self
      rw [List.filterMap_cons]
      obtain ⟨family, runs⟩ | ⟨family, s, d, t, key, runs⟩ := frame f there
      · rw [runs begun]
        exact .keep6 family tail
      · have source : Whole.SourceHeld4 (hostOf h.config e4 e6 g4 g6) f.bytes := by
          have source := held f there
          unfold OwedSourceHeld at source
          rw [ite_eq_right (of_decide_eq_false ((ok_.wire f there).family.mp family))] at source
          simpa only [Whole.SourceHeld4, hostOf_local4] using source.2
        rw [runs begun]
        cases begun with
        | true =>
          simp only [↓reduceIte, LinkBroadcastLegal, ok_.legal f there]
          exact .keep4 (hop := f.nextHop) family source ⟨rfl, legal f there⟩ tail
        | false =>
          have route := firstHop4_of_hop4For h.config e4 e6 g4 g6 (redirOf h) st' hp' s d t
          rw [← key] at route
          cases chosen : hop4For h.config e4 (redirOf h) s d t with
          | none => rw [chosen] at route; exact .drop4 family (.inr (by simpa [Whole.OwedHop] using route)) tail
          | some y => rw [chosen] at route; exact .keep4 family source (by simpa [Whole.OwedHop] using route.1) tail
  · refine ⟨?_, legal f there⟩
    obtain ⟨-, runs⟩ | ⟨-, _, _, _, -, runs⟩ := frame f there
    · exact (Option.some.inj ((runs true).symm.trans made)).symm
    · simp only [↓reduceIte, LinkBroadcastLegal, ok_.legal f there] at runs
      exact (Option.some.inj ((runs true).symm.trans made)).symm
  · have good := ok_.ready f there
    obtain ⟨family, runs⟩ | ⟨family, s, d, t, key, runs⟩ := frame f ((List.dropWhile_sublist _).subset there)
    · obtain rfl := Option.some.inj ((runs false).symm.trans made)
      rw [hc]
      exact owedFrameOk_gateway4_v6 c g e4 e6 g4 g6 redir _ st hp _ (by simpa using good.1.family.not.mp family) good
    · obtain ⟨y, chosen, rfl⟩ := Option.map_eq_some_iff.mp ((runs false).symm.trans made)
      rw [hc] at chosen ⊢
      exact owedFrameOk_gateway4_v4 c g e4 e6 g4 g6 redir _ _ (good.1.family.mp family) good s d t key y chosen

end IpLayerSetters
