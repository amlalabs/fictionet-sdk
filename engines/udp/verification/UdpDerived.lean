import UdpRefines

/-! # The derived impls

One theorem per function Rust derives for the engine's types: `clone` of a
`Copy` value is the value, `eq` is equality of values, and Eq's
`assert_fields_are_eq` does nothing. `Binding`'s `eq` is written out (the
derived one would call the standard library's `Option::eq`, which Aeneas
translates to an axiom) and is `Binding::same`, so it is equality too. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpDerived

theorem address_clone (a : Address) : Address.Insts.CoreCloneClone.clone a = ok a := rfl
theorem binding_clone (b : Binding) : Binding.Insts.CoreCloneClone.clone b = ok b := rfl
theorem advice_clone (a : Advice) : Advice.Insts.CoreCloneClone.clone a = ok a := rfl
theorem bind_error_clone (e : BindError) : BindError.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> rfl
theorem send_error_clone (e : SendError) : SendError.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> rfl
theorem answer_clone (a : Answer) : Answer.Insts.CoreCloneClone.clone a = ok a := rfl
theorem drop_reason_clone (r : DropReason) : DropReason.Insts.CoreCloneClone.clone r = ok r := by
  cases r <;> rfl
theorem config_clone (c : Config) : Config.Insts.CoreCloneClone.clone c = ok c := rfl

theorem address_assert_fields (a : Address) : Address.Insts.CoreCmpEq.assert_fields_are_eq a = ok () :=
  rfl
theorem advice_assert_fields (a : Advice) : Advice.Insts.CoreCmpEq.assert_fields_are_eq a = ok () :=
  rfl
theorem config_assert_fields (c : Config) : Config.Insts.CoreCmpEq.assert_fields_are_eq c = ok () :=
  rfl

/-- `m` returns, and returns `true` exactly when `p` holds. -/
def Decides (m : Result Bool) (p : Prop) : Prop := ∃ r, m = ok r ∧ (r = true ↔ p)

theorem address_eq (a b : Address) :
    Decides (Address.Insts.CoreCmpPartialEqAddress.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, Address.Insts.CoreCmpPartialEqAddress.eq,
      Address.read_discriminant, lift]

theorem binding_eq (a b : Binding) :
    Decides (Binding.Insts.CoreCmpPartialEqBinding.eq a b) (a = b) := by
  refine ⟨_, by rw [Binding.Insts.CoreCmpPartialEqBinding.eq, binding_same_spec], ?_⟩
  simp only [decide_eq_true_eq]
  exact binding_eq_iff a b

theorem advice_eq (a b : Advice) :
    Decides (Advice.Insts.CoreCmpPartialEqAdvice.eq a b) (a = b) := by
  rcases a with ⟨p, l, r, t⟩
  rcases b with ⟨p', l', r', t'⟩
  obtain ⟨x, hx, hxv⟩ := address_eq l l'
  obtain ⟨y, hy, hyv⟩ := address_eq r r'
  simp only [Decides, Advice.Insts.CoreCmpPartialEqAdvice.eq, hx, hy, bind_ok, Advice.mk.injEq]
  by_cases hp : p = p' <;> by_cases ht : t = t' <;> cases x <;> simp_all

theorem bind_error_eq (a b : BindError) :
    Decides (BindError.Insts.CoreCmpPartialEqBindError.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, BindError.Insts.CoreCmpPartialEqBindError.eq,
      BindError.read_discriminant]

theorem send_error_eq (a b : SendError) :
    Decides (SendError.Insts.CoreCmpPartialEqSendError.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, SendError.Insts.CoreCmpPartialEqSendError.eq,
      SendError.read_discriminant]

theorem drop_reason_eq (a b : DropReason) :
    Decides (DropReason.Insts.CoreCmpPartialEqDropReason.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, DropReason.Insts.CoreCmpPartialEqDropReason.eq,
      DropReason.read_discriminant]

theorem config_eq (a b : Config) :
    Decides (Config.Insts.CoreCmpPartialEqConfig.eq a b) (a = b) := by
  rcases a with ⟨rb, cap, lo, hi, ru, rc⟩
  rcases b with ⟨rb', cap', lo', hi', ru', rc'⟩
  simp only [Decides, Config.Insts.CoreCmpPartialEqConfig.eq, Config.mk.injEq]
  by_cases h1 : lo = lo' <;> by_cases h2 : hi = hi' <;> by_cases h3 : ru = ru' <;>
    by_cases h4 : rc = rc' <;> by_cases h5 : rb = rb' <;> simp_all

end UdpDerived

