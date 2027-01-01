import UdpLayer.Lemmas.QueueSend

/-! # When a send queue has no place

`place_none`: `Queue::place` finds no place for `len` octets only where the queue holds as many entries as it can, `len`
octets are more than it has, or it holds an entry and fewer than twice as many are free. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpEffect UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

theorem place_none {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {len : Usize}
    (view : View refM refP q es met pay) (packed : UdpRing.Packed pay.length (es.map run))
    (none_ : Queue.place refM mutM refP mutP q len = ok none) :
    es.length = met.length ∨ pay.length < len.val ∨
      (es ≠ [] ∧ pay.length < (es.map (·.len.val)).sum + 2 * len.val) := by
  obtain ⟨⟨payRead, metaRead⟩, body⟩ := queue_place_to_run none_
  obtain rfl := Library.ok_inj (view.hpay.symm.trans payRead)
  obtain rfl := Library.ok_inj (view.hmeta.symm.trans metaRead)
  have held := view.len
  have capacity := slice_len_val pay
  have entries := slice_len_val met
  cases body with
  | full whole => exact .inl (by rw [← held, whole, entries])
  | empty_full _ _ over => exact .inr (.inl (by scalar_tac))
  | nonempty _ some_ head decision =>
    cases es with
    | nil => exact absurd (UScalar.eq_of_val_eq (by simpa using held)) some_
    | cons first rest =>
      have at_ := view.slots 0 (by simp)
      rw [Nat.add_zero, Nat.mod_eq_of_lt (view.first (by simp))] at at_
      obtain ⟨_, again, is_⟩ := ok_of_spec (Slice.index_usize_spec met q.start (view.first (by simp)))
      obtain rfl := Library.ok_inj (head.symm.trans again)
      rw [List.getElem?_eq_getElem (view.first (by simp)), Option.some.injEq] at at_
      obtain rfl := is_.trans at_
      refine .inr (.inr ⟨by simp, ?_⟩)
      have room := UdpRing.packed_room (len := len.val) view.layout packed (by
        cases decision with
        | tail_ge_full ge _ over front =>
          rw [ite_eq_left (show (run _).1 ≤ _ from ge)]
          exact ⟨by omega, Nat.le_of_not_lt front⟩
        | tail_lt_full before past =>
          rw [ite_eq_right (show ¬ (run _).1 ≤ _ from before)]
          exact past)
      rwa [← List.map_cons, List.map_map] at room

/-- A refused push of a datagram that is not too long found no place. -/
theorem push_none {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry}
    {options data unit : Slice U8} (whole : unit.val = options.val ++ data.val) (allowed : LengthAllowed rem (Slice.len unit))
    (ran : Queue.push refM mutM refP mutP q loc rem port entry options data = ok (false, q')) :
    Queue.place refM mutM refP mutP q (Slice.len unit) = ok none := by
  unfold Queue.push at ran
  simp only [unit_len whole, Std.bind_ok] at ran
  obtain ⟨⟨place, _⟩, reserved, ran⟩ := Library.bind_ok_inv ran
  cases queue_reserve_effect.1 reserved with
  | too_long over => exact absurd allowed over
  | full _ found => exact found
  | placed =>
    simp only [uncurry_apply_pair] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran

#print axioms place_none
#print axioms push_none

end UdpLayerTop
