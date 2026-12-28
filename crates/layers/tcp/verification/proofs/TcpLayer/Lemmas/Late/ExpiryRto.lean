import TcpLayer.Inv.TopInv.RowDefs.TimerStart
import TcpLayer.Lemmas.Late.SampleTime

/-! # What an expiry sets off measures nothing

A round-trip sample is part of what a received segment set off (`sample_within`), so the timeout after an expiry is still
the timeout after all that the expiry set off. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)}

/-- The timeout after an entry that is no segment is the one after what it set off. -/
theorem wholeRto_set_off (p : RtoProfile) (samples : RttSamplesOk a tr) {i : Nat} {e : Entry Message} (at_ : tr[i]? = some e)
    (own : e.isReaction = false) (unheard : ∀ x m, e ≠ .received x m) :
    wholeRto p a (tr.take (reactionEnd tr i)) = wholeRto p a (tr.take (i + 1)) := by
  have size : (tr.take (i + 1)).length = i + 1 :=
    List.length_take_of_le (List.getElem?_eq_some_iff.mp at_).1
  have noSample : ∀ x ∈ (tr.drop (i + 1)).takeWhile Entry.isReaction, x.isRtt = false := by
    intro x there
    obtain ⟨n, here⟩ := List.getElem?_of_mem there
    have within : i + 1 + n < reactionEnd tr i := Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp here).1 _
    obtain ⟨rest, split⟩ := List.takeWhile_prefix (l := tr.drop (i + 1)) Entry.isReaction
    have at_n : tr[i + 1 + n]? = some x := by
      rw [← List.getElem?_drop, ← split, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]
    cases x with
    | rtt t r =>
      obtain ⟨j, y, m, before, came, -, inside⟩ := sample_within samples at_n
      rcases Nat.lt_trichotomy i j with less | rfl | less
      · cases reaction_within came less (before.trans within)
      · exact absurd (Option.some.inj (at_.symm.trans came)) (unheard y m)
      · cases own.symm.trans (reaction_within at_ less (by omega))
    | _ => rfl
  have whole := TcpLayerTimerStart.wholeRto_reactionEnd_append (p := p) (a := a) (log := tr.take (i + 1)) (es := tr.drop (i + 1)) (k := i)
    (by rw [List.getElem?_take_of_lt (Nat.lt_succ_self i), at_]) noSample
  have all : (tr.take (i + 1)).length ≤ reactionEnd (tr.take (i + 1)) i := size.le.trans (Nat.le_add_right _ _)
  rwa [List.take_append_drop, List.take_of_length_le all] at whole

end TcpLayerLate
