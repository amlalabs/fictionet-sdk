import IpLayer.Lemmas.Reroute
import IpLayer.Top.MoveOwed

/-! # `Icmp::reroute4` moves the messages owed on one path to a new gateway -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReroute

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `Icmp.reroute4` leaves: the ring `q'`, owing every frame on the path rerouted. -/
structure Reroute4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (src dst : U32) (tos : U8) (gw : U32) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop extends SameQueue mem [] q q' where
  run : icmp.Icmp.reroute4 mem q src dst tos gw = ok q'
  owes : Owes mem q' (moveOwed
    (rerouteFrame ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)) fs)

private theorem keep_oneWay : OwedMessage.OneWay fun f => some f.nextHop where
  fragment _ _ := rfl
  family _ _ _ kept := congrArg List.length (Option.some.inj kept).symm

/-- `Icmp::reroute4`: the ring owes the same frames in the same order, those on the path with the
gateway as next hop. -/
theorem reroute4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (src dst : U32) (tos : U8) (gw : U32) (hO : Owes mem q fs) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, Reroute4Post mem q fs src dst tos gw q' := by
  obtain ⟨held, holds, rfl⟩ := hO
  obtain ⟨queue, loop, moved⟩ := reroute4_loop_spec ml src dst tos gw held (older := []) (j := 0#usize) rfl holds
  refine ⟨{ q with queue := queue }, ⟨rfl, rfl, rfl, rfl, Written.rfl.later⟩, ?_, _, moved, ?_⟩
  · unfold icmp.Icmp.reroute4
    simp only [loop, bind_ok, uncurry_apply_pair]
  · let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have frames := OwedMessage.rehop_owed
      (pick := fun begun f => some (if begun then f.nextHop else reroutedHop k (natBytes 4 gw.val) f))
      (fun begun => by cases begun; exacts [reroute_oneWay k (length_natBytes 4 gw.val), keep_oneWay]) holds.sound holds.begun
    rw [moveOwed_eq_recheckAll]
    refine (IpLayerTop.recheckAll_congr fun begun f _ => ?_).trans (frames.trans (congrArg _ ?_))
    · cases begun <;> simp [rerouteFrame_eq, k]
    · rw [List.nil_append, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun m _ => ?_
      by_cases none_ : m.gone = 0 <;> simp [OwedMessage.rehop, rerouteMessage, none_, k]

end IpLayerReroute
