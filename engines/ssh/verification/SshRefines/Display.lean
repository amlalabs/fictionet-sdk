import SshRefines.ReceiveStep
import SshRefines.Run

/-! # A display filter that lengthens text meets the hypotheses

RFC 4251 section 9.2 lets an implementation replace a control character of a
displayed text with a safe sequence, which may be longer. `caret` writes each
control character as two (`^` and the character plus 64, caret notation).
`caretConfig` is the example configuration with that filter. It is valid and
inside the machine limits, its world meets `Laws` (`caret_laws`), and every
always-display DEBUG text of at most half of memory meets `ReceiveFits` in
every state with room for a draw, which a rekey on receipt takes
(`caret_receiveFits`). No bound over all texts holds for it
(`caret_unbounded`): the hypotheses ask only for the text the engine filters. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines.Display

open World
open SshSpec.Satisfiable (config config_valid)

/-- Caret notation: each control character (below 32) becomes `^` and the
character plus 64; every other octet is kept. -/
def caret : Ssh.Bytes → Ssh.Bytes
  | [] => []
  | x :: r => (if x < 32 then [94, x + 64] else [x]) ++ caret r

theorem caret_length (b : Ssh.Bytes) : (caret b).length ≤ 2 * b.length := by
  induction b with
  | nil => simp [caret]
  | cons x r ih =>
    simp only [caret, List.length_append, List.length_cons]
    split <;> simp <;> omega

/-- The filter lengthens: one bell character is shown as two. -/
theorem caret_lengthens : caret [7] = [94, 71] := by decide

theorem caret_controls (n : Nat) : (caret (List.replicate n 0)).length = 2 * n := by
  induction n with
  | zero => simp [caret]
  | succ n ih =>
    simp only [List.replicate_succ, caret, List.length_append, ih]
    simp
    omega

/-- A text of `Usize.max` control characters fits in memory, its filtered
text does not: a bound over every text that fits would exclude this filter. -/
theorem caret_unbounded : ¬ ∀ b : Ssh.Bytes, Fits b → Fits (caret b) := by
  intro all
  have big : (caret (List.replicate Usize.max 0)).length ≤ Usize.max :=
    all (List.replicate Usize.max 0) (by simp)
  rw [caret_controls] at big
  have : 0 < Usize.max := by scalar_tac
  omega

/-- The example configuration with the caret filter. -/
noncomputable def caretConfig : SshSpec.Config :=
  { config with codec := { config.codec with filterDisplay := caret } }

theorem caretConfig_valid : caretConfig.Valid := config_valid

theorem caretConfig_supported : Supported caretConfig :=
  let s := Run.config_supported
  ⟨s.identification, s.offer, s.offerCookie, s.payloadLimit⟩

/-- The configuration's world meets every law under the caret filter. -/
theorem caret_laws :
    Laws octetsBytes (worldOf caretConfig) accountsOf (modelOf caretConfig) caretConfig () :=
  laws_worldOf caretConfig caretConfig_valid caretConfig_supported

/-- Every always-display DEBUG text of at most half of memory meets the
receive machine limits, in every spec state. -/
theorem caret_receiveFits (a : SshSpec.State) (text lang payload : Ssh.Bytes)
    (short : 2 * text.length ≤ Usize.max) (draw : DrawFits a) :
    ReceiveFits caretConfig a ⟨.debug true text lang, payload⟩ where
  display := fun t _ h _ => by
    cases h
    exact le_trans (caret_length text) short
  draw := fun _ h => by cases h
  answer := fun _ h => by cases h
  epoch := fun h => by cases h
  rekey := fun _ _ _ => by
    have same : (SshSpec.receivePacket caretConfig a ⟨.debug true text lang, payload⟩).randomIndex =
        a.randomIndex := by
      apply SshSpec.receivePacket_cases caretConfig a _ (fun t => t.randomIndex = a.randomIndex)
      · unfold SshSpec.disconnect SshSpec.stop
        split <;> rfl
      · intro _ _ _
        rfl
      · rfl
    unfold DrawFits
    rw [same]
    exact draw

end SshRefines.Display

#print axioms SshRefines.Display.caret_unbounded
#print axioms SshRefines.Display.caret_laws
#print axioms SshRefines.Display.caret_receiveFits
