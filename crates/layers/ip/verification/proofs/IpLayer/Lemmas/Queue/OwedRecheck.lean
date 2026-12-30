import IpLayer.Inv.OwedOk
import IpLayer.Top.MoveOwed

/-! # The frames owed are ready to go after a check of each (`OwedOk`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerSend

variable {c c' : Config} {e4 e4' : List Cidr4} {e6 e6' : Addresses6} {g4 : List U32} {g6 : List U128}
  {redir redir' : Option (U32 × U32 × U8 × U32)} {owed : List StackBoundary.Frame}

/-- They are when the check keeps the rest of a begun datagram as it is, by a hop allowed now, or drops it, and leaves each other
frame ready. -/
theorem OwedOk.recheck {check : Bool → StackBoundary.Frame → Option StackBoundary.Frame}
    (ok : OwedOk c e4 e6 g4 g6 redir owed) (mtu : c'.mtu = c.mtu) {st : HostPaths} (paths : PathsInv c' redir' st)
    (stays : ∀ f ∈ owed, ∀ f', check true f = some f' →
      f' = f ∧ LinkBroadcastLegal (hostOf c' e4' e6' g4 g6) (frameKey f) f.nextHop)
    (goes : ∀ f ∈ owed.dropWhile laterFragment, ∀ f', check false f = some f' → OwedFrameOk c' e4' e6' g4 g6 redir' f') :
    OwedOk c' e4' e6' g4 g6 redir' (recheckAll check owed) := by
  have front : ∀ f ∈ (owed.takeWhile laterFragment).filterMap (check true), f ∈ owed.takeWhile laterFragment ∧
      LinkBroadcastLegal (hostOf c' e4' e6' g4 g6) (frameKey f) f.nextHop := fun f' left => by
    obtain ⟨f, there, made⟩ := List.mem_filterMap.mp left
    obtain ⟨rfl, legal⟩ := stays f ((List.takeWhile_sublist _).subset there) f' made
    exact ⟨there, legal⟩
  have back : ∀ f ∈ (owed.dropWhile laterFragment).filterMap (check false), OwedFrameOk c' e4' e6' g4 g6 redir' f :=
      fun f' left => by
    obtain ⟨f, there, made⟩ := List.mem_filterMap.mp left
    exact goes f there f' made
  refine ⟨List.forall_mem_append.mpr ⟨fun f there => mtu ▸ ok.wire f ((List.takeWhile_sublist _).subset (front f there).1),
    fun f there => (back f there).1⟩, List.forall_mem_append.mpr ⟨fun f there => (front f there).2,
    fun f there => (back f there).legal paths⟩, fun f there => back f ?_⟩
  unfold recheckAll at there
  rw [List.dropWhile_append_of_pos fun f there => List.all_eq_true.mp List.all_takeWhile _ (front f there).1] at there
  exact (List.dropWhile_sublist _).subset there

/-- They are when a Redirect moves each to where it is ready. -/
theorem OwedOk.moved {move : StackBoundary.Frame → StackBoundary.Frame} (ok : OwedOk c e4 e6 g4 g6 redir owed)
    {st : HostPaths} (paths : PathsInv c redir' st) (goes : ∀ f ∈ owed.dropWhile laterFragment, OwedFrameOk c e4 e6 g4 g6 redir'
        (move f)) :
    OwedOk c e4 e6 g4 g6 redir' (moveOwed move owed) := by
  rw [moveOwed_eq_recheckAll]
  exact ok.recheck rfl paths (fun f there f' made => ⟨(Option.some.inj made).symm, ok.legal f there⟩)
    fun f there f' made => Option.some.inj made ▸ goes f there

end IpLayerSend
