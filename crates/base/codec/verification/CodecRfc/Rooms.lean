module

public import CodecMeaning.Emit

@[expose] public section

/-! # Emitting into rooms, as the top theorems state it

The top theorems state what an emitter writes without codec's own
definitions: a fold over the rooms a caller offers, one `emit` call per
room, collecting the bytes each call writes. `CodecMeaning.Writes` gives
that fold. -/

open Aeneas Aeneas.Std Result
open fictionet_codec

namespace CodecRfc

/-- One `emit` call per room, the bytes each call writes appended to the
bytes so far. The top theorems write this step out in full. -/
def roomStep {S : Type} (emit : S → Slice U8 → Result ((Usize × Bool) × S × Slice U8))
    (acc : List U8 × S) (out : Slice U8) : Result (List U8 × S) := do
  let r ← emit acc.2 out
  ok (acc.1 ++ r.2.2.val.take r.1.1.val, r.2.1)

/-- What a state that writes `W` writes into any rooms, one call per room,
after the bytes `pre`: the first bytes of `W`, as many as the rooms hold
together. -/
theorem rooms_of_writes {S : Type} {I : emit.Emit S} (rooms : List (Slice U8)) :
    ∀ (pre : List U8) {e : S} {W : List U8}, CodecMeaning.Writes I e W →
      ∃ e', rooms.foldlM (roomStep I.emit) (pre, e) =
        ok (pre ++ W.take (rooms.map (·.val.length)).sum, e') := by
  induction rooms with
  | nil => intro pre e W _; exact ⟨e, by simp [pure_tc_eq]⟩
  | cons out rooms ih =>
    intro pre e W h
    obtain ⟨n, done, e1, out1, h1, h2, h3, -, h5⟩ := h.step out
    have ht : out1.val.take n.val = W.take n.val := by
      rw [h3, List.take_append_of_le_length (by simp; omega)]
      simp
    obtain ⟨e2, g⟩ := ih (pre ++ W.take n.val) h5
    obtain ⟨htake, -⟩ := CodecMeaning.take_drop_min W out.val.length
      (rooms.map (·.val.length)).sum
    rw [← h2] at htake
    refine ⟨e2, ?_⟩
    simp only [List.foldlM_cons, roomStep, h1, bind_tc_ok, bind_ok]
    rw [ht]
    rw [g, List.append_assoc, htake]
    simp [List.map_cons, List.sum_cons]

end CodecRfc
