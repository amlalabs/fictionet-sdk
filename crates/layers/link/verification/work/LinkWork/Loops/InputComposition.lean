import FictionetLayerLinkCounted.ndwire_envelope_loop
import CodecMeaning.CountedDriverWork
import FictionetLayerLinkCounted.ndwire_read_as_loop
import CoreProofs.Lemmas.CountedBound

/-! # Composition of finite input traversals

The caller supplies the work of each inner step and a decreasing rank. -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private theorem passed_work (next : U8) : Bounded (ndwire.passed next) 1 := by
  unfold ndwire.passed
  bound_done

theorem ndwire.envelope_loop_work (p : Slice U8) (limit : Usize)
    (next : U8) (at_ : Usize) (valid : U8 → Usize → Prop)
    (rank : U8 → Usize → Nat) (S : Nat)
    (skipCost : ∀ next at_, Bounded (ndwire.skip p limit next at_) S)
    (decreases : ∀ next at_ n a c d, valid next at_ →
      (ndwire.passed next).run = ok (true, c) →
      (ndwire.skip p limit next at_).run = ok ((n, a), d) →
      valid n a ∧ rank n a < rank next at_) (holds : valid next at_) :
    Bounded (ndwire.envelope_loop p next limit at_) ((rank next at_ + 1) * (2 + S)) := by
  generalize hk : rank next at_ = k
  induction k using Nat.strong_induction_on generalizing next at_ with
  | _ k ih =>
    subst hk
    rw [ndwire.envelope_loop]
    have budget : (rank next at_ + 1) * (2 + S) =
        1 + (1 + (S + rank next at_ * (2 + S))) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [budget]
    apply Bounded.bind_dep (passed_work next)
    intro active c check
    cases active
    · exact Bounded.pure_le _ _
    · simp only [↓reduceIte]
      apply Bounded.bind_tick
      apply Bounded.bind_dep (skipCost next at_)
      intro pair d run
      rcases pair with ⟨n, a⟩
      obtain ⟨held, dec⟩ := decreases next at_ n a c d holds check run
      apply (ih _ dec n a held rfl).mono
      exact Nat.mul_le_mul_right _ (by omega)

private abbrev Parser := fictionet_proto_link.ndp.Message ndwire.View
private abbrev Input := fictionet_core.piece.Piece fictionet_codec.parse.Borrowed
private abbrev emptyInput := fictionet_core.Counted.piece.Piece.is_empty
  fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8

private theorem empty_work (input : Input) : Bounded (emptyInput input) 1 := by
  unfold emptyInput fictionet_core.Counted.piece.Piece.is_empty
  bound_done

theorem ndwire.read_loop_work (parser : Parser) (input : Input)
    (got : ndwire.Gathered) (valid : Bool) (rank : Parser → Input → Bool → Nat) (S : Nat)
    (stepCost : ∀ parser input got, Bounded (ndwire.parse_step parser input got) S)
    (decreases : ∀ parser input got valid b c valid' parser' input' got' d,
      (valid && !b) = true → (emptyInput input).run = ok (b, c) →
      (ndwire.parse_step parser input got).run = ok ((valid', parser', input', got'), d) →
      rank parser' input' valid' < rank parser input valid) :
    Bounded (ndwire.read_as_loop parser input got valid)
      ((rank parser input valid + 1) * (2 + S)) := by
  generalize hk : rank parser input valid = k
  induction k using Nat.strong_induction_on generalizing parser input got valid with
  | _ k ih =>
    subst hk
    rw [ndwire.read_as_loop]
    have budget : (rank parser input valid + 1) * (2 + S) =
        1 + (1 + (S + rank parser input valid * (2 + S))) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [budget]
    apply Bounded.bind_dep (empty_work input)
    intro b c check
    bound_ite
    · rename_i active
      apply Bounded.bind_tick
      apply Bounded.bind_dep (stepCost parser input got)
      intro result d run
      rcases result with ⟨valid', parser', input', got'⟩
      have dec := decreases parser input got valid b c valid' parser' input' got' d active check run
      apply (ih _ dec parser' input' got' valid' rfl).mono
      exact Nat.mul_le_mul_right _ (by omega)
    · exact Bounded.pure_le _ _

end fictionet_layer_link.Counted
