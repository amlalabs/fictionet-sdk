import FictionetEngineDhcp.Groups.Client_push
import DhcpEngine.Effect.Result

/-! # `Client::push`, the one place proofs read it

Form: iff (`push_effect`).

`push` pushes an output on the client's queue and writes the queue back;
nothing else changes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The effect lemma of `Client::push`. -/
theorem push_effect (c : Client B M V D W S OFFERS OUT) (item : Output B)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.push asRef cl inst c item = ok c' ↔
      ∃ r q, fictionet_core.queue.Queue.push c.outputs item = ok (r, q) ∧
        c' = { c with outputs := q } := by
  unfold Client.push
  constructor
  · intro h
    obtain ⟨⟨r, q⟩, hq, h⟩ := bind_eq_ok.mp h
    rw [uncurry_apply_pair] at h
    exact ⟨r, q, hq, (ok_inj h).symm⟩
  · rintro ⟨r, q, hq, rfl⟩
    simp only [hq, bind_ok, uncurry_apply_pair]

end DhcpEffect
