import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec

/-! # `Ring::write` in two steps

`write` copies the octets that fit into the free room, then counts them. The first step alone leaves
the octets held as they were. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataRing

variable {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}

/-- Rings of one size that hold the same octets read the same octet at each offset. -/
theorem ringByteAt_of_ringBytes (lw : PoolProofs.Lawful bR bM) {r r' : ring.Ring B}
    (size : (lw.view r'.storage).length = (lw.view r.storage).length) (len : r'.len = r.len)
    (octets : ringBytes lw r' = ringBytes lw r) {k : Nat} (inside : k < r.len.val) :
    ringByteAt lw r' k = ringByteAt lw r k := by
  have size' : (lw.view r'.storage).val.length = (lw.view r.storage).val.length := size
  by_cases none_ : (lw.view r.storage).val.length = 0
  · show (if (lw.view r'.storage).val.length = 0 then (0 : UInt8) else _) = if (lw.view r.storage).val.length = 0 then 0 else _
    rw [ite_eq_left none_, ite_eq_left (size'.trans none_)]
  · have octet := congrArg (fun L => L[k]?) octets
    simp only [ringBytes] at octet
    rw [ringSlice_getElem? (by omega) (by rw [len]; exact inside), ringSlice_getElem? (by omega) inside] at octet
    show (if (lw.view r'.storage).val.length = 0 then (0 : UInt8) else
        UInt8.ofNat ((lw.view r'.storage).val.getD ((r'.start.val + k) % (lw.view r'.storage).val.length) 0#u8).val) =
      if (lw.view r.storage).val.length = 0 then 0 else
        UInt8.ofNat ((lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).val.length) 0#u8).val
    rw [ite_eq_right none_, ite_eq_right (by rw [size']; exact none_), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, octet]

/-- `Ring::write`: how many octets it takes, and the ring with them written, before and after they
are counted. -/
theorem ring_write_steps (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (data : Slice U8) (wf : RingWf lw r) :
    ∃ count r', ring.Ring.write bR bM r data = ok (count, r') ∧
      count.val = min data.length (r.size.val - r.len.val) ∧
      r' = { r with storage := r'.storage, len := r'.len } ∧ r'.len.val = r.len.val + count.val ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      ringBytes lw r' = ringBytes lw r ++ data.val.take count.val ∧
      ringBytes lw { r with storage := r'.storage } = ringBytes lw r := by
  obtain ⟨count, r', run, wf', size, taken, start, len, octets, -⟩ := ring_write_spec lw r data wf
  have size' : (lw.view r'.storage).length = (lw.view r.storage).length := wf'.stored.trans (size.trans wf.stored.symm)
  refine ⟨count, r', run, taken, ?_, len, size', octets, ?_⟩
  · obtain ⟨_, _, _, _⟩ := r'
    obtain rfl : _ = r.size := UScalar.eq_of_val_eq size
    dsimp only at start
    subst start
    rfl
  · have before : (ringBytes lw r).length = r.len.val := by
      by_cases stored : 0 < r.size.val
      · exact ringSlice_length _ _ _ (by rw [← wf.stored] at stored; exact stored)
      · have zero := (wf.sized.2.2.2 (by omega)).2
        show (ringSlice _ _ r.len.val).length = _
        rw [zero, ringSlice_zero, List.length_nil]
    have cut : ringBytes lw { r with storage := r'.storage } = (ringBytes lw r').take r.len.val := by
      show ringSlice _ _ _ = (ringSlice _ _ _).take _
      rw [start]
      unfold ringSlice
      split
      · rw [List.take_nil]
      · rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    rw [cut, octets, ← before, List.take_left]

end TcpLayerTopDataRing
