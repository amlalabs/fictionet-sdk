import LinkWork.Loops.InputComposition
import LinkWork.Loops.OptionScan
import LinkLayer.Lemmas.Receive.Octets

/-! # Work of traversing a bounded header area -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private def extension (next : U8) : Bool :=
  (next == 0#u8) || (next == 60#u8) || (next == 43#u8)

private def headerRank (limit : Usize) (next : U8) (at_ : Usize) : Nat :=
  if extension next then limit.val - at_.val + 1 else 0

theorem ndwire.envelope_loop_input_rounds_le (p : Slice U8) (limit : Usize)
    (next : U8) (at_ : Usize) (within : at_.val ≤ limit.val)
    (header : 40 ≤ at_.val) (room : limit.val ≤ p.val.length) :
    Bounded (ndwire.envelope_loop p next limit at_)
      ((limit.val - at_.val + 2) * (2 + (1 + (1 + limit.val)))) := by
  let valid := fun (_ : U8) (at_ : Usize) => at_.val ≤ limit.val ∧ 40 ≤ at_.val
  have work : Bounded (ndwire.envelope_loop p next limit at_)
      ((headerRank limit next at_ + 1) * (2 + (1 + (1 + limit.val)))) := by
    apply ndwire.envelope_loop_work p limit next at_ valid (headerRank limit) _
      (fun next at_ => ndwire.skip_work p limit next at_) ?_ ⟨within, header⟩
    intro next at_ n a c d held check run
    have checked := (ndwire.passed.erase next true).mpr ⟨c, check⟩
    rw [LinkLayerReceive.passed_spec] at checked
    have active : extension next = true := Library.ok_inj checked
    have pass : next = 0#u8 ∨ next = 60#u8 ∨ next = 43#u8 := by
      simpa [extension, Bool.or_eq_true, or_assoc] using active
    have native := (ndwire.skip.erase p limit next at_ (n, a)).mpr ⟨d, run⟩
    obtain ⟨n', a', result, progress⟩ :=
      LinkLayerReceive.skip_spec p limit next at_ pass held.1 room held.2
    rw [result] at native
    obtain ⟨hn, ha⟩ := Library.ok_pair_inj native
    subst n'
    subst a'
    rcases progress with terminal | advancing
    · obtain ⟨rfl, rfl, _⟩ := terminal
      refine ⟨held, ?_⟩
      unfold headerRank
      rw [ite_eq_left active]
      simp [extension]
    · obtain ⟨advance, bound, _⟩ := advancing
      refine ⟨⟨bound, by omega⟩, ?_⟩
      unfold headerRank
      rw [ite_eq_left active]
      split <;> omega
  apply work.mono
  apply Nat.mul_le_mul_right
  unfold headerRank
  split <;> omega

end fictionet_layer_link.Counted
