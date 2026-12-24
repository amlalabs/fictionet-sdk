import FictionetLayerIp.Groups.reasm_Reassembly_covers
import FictionetLayerIp.Groups.reasm_Reassembly_place_ipv4
import IpLayer.Lemmas.Arrive.SlotsMove
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc

/-! IPv4 placement keeps a covered range or attempts a write.

`place_ipv4_effect` is the only proof that unfolds the placement function. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

inductive PlaceIpv4Run
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (data : Slice U8) :
    reasm.Placed → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop where
  | repeated (nonempty : start < stop)
      (coverage : reasm.Reassembly.covers mem r idx start stop = ok true) :
      PlaceIpv4Run mem r idx start stop data .In r
  | uncovered {placed next} (nonempty : start < stop)
      (coverage : reasm.Reassembly.covers mem r idx start stop = ok false)
      (placement : reasm.Reassembly.place mem r idx start data .Refused = ok (placed, next)) :
      PlaceIpv4Run mem r idx start stop data placed next
  | empty {placed next} (noRange : ¬ start < stop)
      (placement : reasm.Reassembly.place mem r idx start data .Refused = ok (placed, next)) :
      PlaceIpv4Run mem r idx start stop data placed next

theorem place_ipv4_effect
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (data : Slice U8) (placed : reasm.Placed)
    (next : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    reasm.Reassembly.place_ipv4 mem r idx start stop data = ok (placed, next) ↔
      PlaceIpv4Run mem r idx start stop data placed next := by
  unfold reasm.Reassembly.place_ipv4
  constructor
  · intro run
    split at run
    · rename_i nonempty
      cases hc : reasm.Reassembly.covers mem r idx start stop with
      | ret covered =>
        cases covered with
        | true =>
          simp only [hc, bind_ok, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          exact .repeated nonempty hc
        | false =>
          exact .uncovered nonempty hc (by simpa only [hc, bind_ok, Bool.false_eq_true, ↓reduceIte] using run)
      | vis effect continuation =>
        have impossible := congrArg Result.match run
        simp only [hc, bind_vis, Result.match.vis, Result.match.ok] at impossible
        cases impossible
      | div =>
        have impossible := congrArg Result.match run
        simp only [hc, bind_div, Result.match.div, Result.match.ok] at impossible
        cases impossible
    · rename_i noRange
      exact .empty noRange run
  · intro run
    match run with
    | .repeated (nonempty := nonempty) (coverage := coverage) =>
      simp only [nonempty, coverage, bind_ok, ↓reduceIte]
    | .uncovered (nonempty := nonempty) (coverage := coverage) (placement := placement) =>
      simpa only [nonempty, coverage, bind_ok, Bool.false_eq_true, ↓reduceIte] using placement
    | .empty (noRange := noRange) (placement := placement) =>
      simpa only [noRange, ↓reduceIte] using placement

end IpEffect

/-! ### What these calls may do to the reassembly slots -/

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_place_ipv4_slots (laws : MemLaws mem) {i start last : Usize} {data : Slice U8}
    {b : reasm.Placed}
    (ran : reasm.Reassembly.place_ipv4 mem r i start last data = ok (b, r')) : SlotsEdited mem r.slots r'.slots := by
  suffices all : ∀ out, reasm.Reassembly.place_ipv4 mem r i start last data = ok out → SlotsEdited mem r.slots out.2.slots from
    all _ ran
  unfold reasm.Reassembly.place_ipv4
  answer_steps
  all_goals first
    | exact .refl _
    | exact fun _ ran => reasm_place_slots laws ran

end IpLayerMoves
