import FictionetEngineDns
import Library

/-! # `names::read_octet`, the one place proofs read it

`read_octet` reads the octet a text spells at `at` and says where the text
goes on. `read_octet_forward`: that is past `at`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

theorem read_octet_forward {text : Slice U8} {at_ next : Usize} {octet : U8}
    (run : names.read_octet text at_ = ok (.Ok (octet, next))) : at_.val < next.val := by
  have ahead : ∀ {n i : Usize}, at_ + n = ok i → 0 < n.val → at_.val < i.val := fun h _ => by
    have := Library.add_val h; omega
  unfold names.read_octet at run
  obtain ⟨first, -, run⟩ := Library.bind_eq_ok.mp run
  split at run
  · simp at run
  split at run
  · obtain ⟨i, hi, run⟩ := Library.bind_eq_ok.mp run
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
    exact run.2 ▸ ahead hi (by simp)
  obtain ⟨i, -, run⟩ := Library.bind_eq_ok.mp run
  dsimp only at run
  split at run
  · simp at run
  obtain ⟨second, -, run⟩ := Library.bind_eq_ok.mp run
  obtain ⟨digit, -, run⟩ := Library.bind_eq_ok.mp run
  split at run
  · obtain ⟨last, -, run⟩ := Library.bind_eq_ok.mp run
    split at run
    · simp at run
    obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨third, -, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨fourth, -, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
    split at run
    · iterate 10 obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
      split at run
      · simp at run
      obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
      obtain ⟨i, hi, run⟩ := Library.bind_eq_ok.mp run
      simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
      exact run.2 ▸ ahead hi (by simp)
    · simp at run
  · split at run
    · simp at run
    obtain ⟨i, hi, run⟩ := Library.bind_eq_ok.mp run
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
    exact run.2 ▸ ahead hi (by simp)

end DnsEffect.Names
