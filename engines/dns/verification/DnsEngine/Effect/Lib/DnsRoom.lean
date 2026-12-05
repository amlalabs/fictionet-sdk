import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::room`, the one place proofs read it

`room` says whether the output queue has a place for the result of every
lookup and one more output: fewer lookups than free places. It answers when
the queue holds no more than its capacity. `room_effect` states what it
answers; it is the only proof that unfolds `Dns.room`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- The queue has a place for each lookup's result and one more output. -/
def roomFor (s : Dns L S A C Q P X) : Prop :=
  s.lookups.count.val + s.output.len.val < Q.val

instance (s : Dns L S A C Q P X) : Decidable (roomFor s) := by
  unfold roomFor; infer_instance

/-- The effect lemma of `Dns::room`: it answers exactly when the queue holds
no more than its capacity, and then whether there is room. -/
theorem room_effect (s : Dns L S A C Q P X) (b : Bool) :
    Dns.room s = ok b ↔ s.output.len.val ≤ Q.val ∧ b = decide (roomFor s) := by
  unfold Dns.room fictionet_core.queue.Queue.impl.len
  simp only [bind_ok, bind_tc_ok]
  constructor
  · intro h
    obtain ⟨free, sub, h⟩ := bind_ok_inv h
    have hsub := UScalar.sub_equiv Q s.output.len
    rw [sub] at hsub
    simp only [Result.match.ok] at hsub
    obtain ⟨hle, hq, -⟩ := hsub
    refine ⟨hle, ?_⟩
    rw [← ok_inj h]
    unfold roomFor
    apply decide_eq_decide.mpr
    constructor <;> intro h' <;> scalar_tac
  · rintro ⟨hle, rfl⟩
    obtain ⟨free, sub, hv, -⟩ := ok_of_spec (UScalar.sub_spec (x := Q) (y := s.output.len) hle)
    simp only [sub, bind_ok, bind_tc_ok]
    congr 1
    unfold roomFor
    apply decide_eq_decide.mpr
    constructor <;> intro h' <;> scalar_tac

/-- `room` answers whether there is room, when the queue holds no more than
its capacity. -/
@[step] theorem room_spec (s : Dns L S A C Q P X) (h : s.output.len.val ≤ Q.val) :
    Dns.room s ⦃ b => b = decide (roomFor s) ⦄ := by
  rw [(room_effect s _).mpr ⟨h, rfl⟩, WP.spec_ok]

/-- A `room` that answered true: the queue has a place for each lookup and
one more output. -/
theorem room_true {s : Dns L S A C Q P X} (h : Dns.room s = ok true) : roomFor s := by
  obtain ⟨-, hb⟩ := (room_effect s true).mp h
  exact of_decide_eq_true hb.symm

/-- A `room` that answered false: there is no such place. -/
theorem room_false {s : Dns L S A C Q P X} (h : Dns.room s = ok false) : ¬ roomFor s := by
  obtain ⟨-, hb⟩ := (room_effect s false).mp h
  exact of_decide_eq_false hb.symm

end DnsEffect.Lib
