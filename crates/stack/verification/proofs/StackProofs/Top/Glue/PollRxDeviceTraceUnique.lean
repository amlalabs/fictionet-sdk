import StackProofs.Top.Glue.PollReceiveLoop

/-! # What a device gives at one time is one list of frames -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two `RxDeviceTrace` runs from the same device and timestamp read the exact same frames. -/
theorem RxDeviceTrace.unique {D : Type} {driver : device.Device D} {tick : fictionet_core.Time}
    {d d₁ d₂ : D} {f₁ f₂ : List (Slice U8)}
    (t₁ : RxDeviceTrace driver tick d f₁ d₁) (t₂ : RxDeviceTrace driver tick d f₂ d₂) :
    f₁ = f₂ ∧ d₁ = d₂ := by
  induction t₁ generalizing f₂ d₂ with
  | none h1 =>
    cases t₂ with
    | none h2 => exact ⟨rfl, (Library.ok_pair_inj (h1.symm.trans h2)).2⟩
    | frame h2 _ _ => cases (Library.ok_pair_inj (h1.symm.trans h2)).1
  | frame h1 r1 _ ih =>
    cases t₂ with
    | none h2 => cases (Library.ok_pair_inj (h1.symm.trans h2)).1
    | frame h2 r2 tail2 =>
      obtain ⟨hf, hd1⟩ := Library.ok_pair_inj (h1.symm.trans h2)
      obtain rfl := Option.some.inj hf
      subst hd1
      obtain rfl := Library.ok_inj (r1.symm.trans r2)
      obtain ⟨rfl, rfl⟩ := ih tail2
      exact ⟨rfl, rfl⟩

end StackGlue.Poll
