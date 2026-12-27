import FictionetEngineDhcp.Groups.Client_output_room
import DhcpEngine.Effect.Result
import Queue
import FictionetEngineDhcp.Groups.Client_room

/-! # `Client::output_room`, the one place proofs read it

Form: one equation lemma (`output_room_eq`), since the call always answers.

`output_room` answers whether the output queue has room for six more
outputs (`roomFor`): a queue of fewer than six slots never has.
`output_room_eq` is the only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- Room for six more outputs. -/
def roomFor (c : Client B M V D W S OFFERS OUT) : Bool :=
  decide (6 ≤ OUT.val ∧ c.outputs.len.val + 6 ≤ OUT.val)

/-- The effect lemma of `Client::output_room`. -/
theorem output_room_eq (c : Client B M V D W S OFFERS OUT) :
    Client.output_room asRef cl inst c = ok (roomFor c) := by
  have h6 : (6#usize).val = 6 := rfl
  unfold Client.output_room roomFor
  by_cases hge : OUT ≥ 6#usize
  · have hge' : 6 ≤ OUT.val := by have := (UScalar.le_equiv _ _).1 hge; omega
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize) (by omega))
    rw [ite_eq_left hge,
      show fictionet_core.queue.Queue.impl.len c.outputs = ok c.outputs.len from rfl,
      bind_ok, hr, bind_ok]
    congr 1
    apply decide_eq_decide.mpr
    rw [UScalar.le_equiv]
    constructor
    · intro h; exact ⟨hge', by omega⟩
    · intro h; omega
  · have hlt : ¬ 6 ≤ OUT.val := fun h => hge ((UScalar.le_equiv _ _).2 (by omega))
    rw [ite_eq_right hge]
    congr 1
    simp [hlt]

/-- An `output_room` that answered `true`: room for six more outputs. -/
theorem output_room_room {c : Client B M V D W S OFFERS OUT} {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (h : Client.output_room asRef cl inst c = ok true) :
    xs.length + 6 ≤ OUT.val := by
  rw [output_room_eq] at h
  have h' := of_decide_eq_true (ok_inj h)
  have hl : c.outputs.len.val = xs.length := hq.1
  omega

/-- With room for six more outputs, `output_room` answers `true`. -/
theorem output_room_of_room {c : Client B M V D W S OFFERS OUT} {xs : List (Output B)}
    (hq : QueueProofs.Holds c.outputs xs) (hlen : xs.length + 6 ≤ OUT.val) :
    Client.output_room asRef cl inst c = ok true := by
  rw [output_room_eq]
  have hl : c.outputs.len.val = xs.length := hq.1
  exact congrArg ok (decide_eq_true ⟨by omega, by omega⟩)

end DhcpEffect
