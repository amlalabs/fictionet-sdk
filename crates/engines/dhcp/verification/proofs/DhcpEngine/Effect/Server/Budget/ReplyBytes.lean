import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Budget.ControlBytes

/-! # `budget::reply_bytes`, the one place proofs read it

`reply_bytes config`: the control options (`CONTROL_BYTES`), the option
overhead and the longest client identifier, plus `code_cost` of every code
from 1 to 254.

Form: straight-line (one outcome). `reply_bytes_eq` is its equation lemma through a reading `f`
of `code_cost`'s answers. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- `f` summed over the codes from `lo` to 254. -/
def sumFrom (f : Nat → Nat) (lo : Nat) : Nat :=
  ((List.range' lo (255 - lo)).map f).sum

theorem sumFrom_step (f : Nat → Nat) (lo : Nat) (h : lo < 255) :
    sumFrom f lo = f lo + sumFrom f (lo + 1) := by
  unfold sumFrom
  have : 255 - lo = (255 - (lo + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.map_cons, List.sum_cons]

theorem sumFrom_end (f : Nat → Nat) : sumFrom f 255 = 0 := by
  simp [sumFrom]

theorem reply_bytes_loop_eq (c : server.config.Config) (f : Nat → Nat)
    (hf : ∀ code : U8, ∃ x, server.budget.code_cost c code = ok x ∧ x.val = f code.val)
    (hle : ∀ n, n < 255 → f n ≤ 258) :
    ∀ n (code total : Usize), 255 - code.val = n → code.val ≤ 255 →
      total.val + 258 * (255 - code.val) ≤ 2 ^ 32 - 1 →
      ∃ x, server.budget.reply_bytes_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.rules.recognized c.rules.host c.rules.default_lease c.rules.maximum_lease
              c.rules.honors_requested_lease c.rules.offer_hold_ms
          c.rules.decline_probation_s c.rules.unicasts_unconfigured c.rules.boot_server
              c.rules.server_name c.rules.boot_file
          c.rules.client_id_bytes c.rules.clients_per_hardware c.rules.several_vendor_items total
              code = ok x ∧
        x.val = total.val + sumFrom f code.val := by
  have hmax : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  intro n
  induction n with
  | zero =>
    intro code total hn hle' htot
    have h255 : code.val = 255 := by omega
    rw [server.budget.reply_bytes_loop]
    have hlt : ¬ (code < 255#usize) := by change ¬ (code.val < (255#usize).val); simp; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨total, rfl, ?_⟩
    rw [h255, sumFrom_end]
    rfl
  | succ n ih =>
    intro code total hn hle' htot
    have hlt' : code.val < 255 := by omega
    rw [server.budget.reply_bytes_loop]
    have hlt : code < 255#usize := by change code.val < (255#usize).val; simp; omega
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hcv : (UScalar.cast .U8 code).val = code.val := by
      rw [UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      omega
    obtain ⟨cc, hcc, hccv⟩ := hf (UScalar.cast .U8 code)
    have hcc' : server.budget.code_cost { c with } (UScalar.cast .U8 code) = ok cc := hcc
    rw [hcc', bind_ok]
    rw [hcv] at hccv
    have hcl : cc.val ≤ 258 := by rw [hccv]; exact hle _ hlt'
    obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.add_spec (x := total) (y := cc) (by scalar_tac))
    rw [ht1, bind_ok]
    obtain ⟨c1, hc1, hc1v⟩ := next code (by scalar_tac)
    rw [hc1, bind_ok]
    obtain ⟨x, hx, hxv⟩ := ih c1 t1 (by omega) (by omega) (by rw [ht1v, hc1v]; omega)
    refine ⟨x, hx, ?_⟩
    rw [hxv, ht1v, hc1v, sumFrom_step f code.val hlt', hccv]
    omega

/-- The effect lemma of `budget::reply_bytes`, read through `code_cost`'s
answers `f`, each at most 258, on client identifiers of at most 255
octets. -/
theorem reply_bytes_eq (c : server.config.Config) (f : Nat → Nat)
    (hf : ∀ code : U8, ∃ x, server.budget.code_cost c code = ok x ∧ x.val = f code.val)
    (hle : ∀ n, n < 255 → f n ≤ 258) (hid : c.rules.client_id_bytes.val ≤ 255) :
    ∃ x, server.budget.reply_bytes c = ok x ∧
      x.val = 275 + c.rules.client_id_bytes.val + sumFrom f 1 := by
  have hmax : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  unfold server.budget.reply_bytes
  rw [control_bytes, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := 273#usize) (y := 2#usize)
    (by scalar_tac))
  rw [hi1, bind_ok]
  have hi1' : i1.val = 275 := by rw [hi1v]; simp
  obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.add_spec (x := i1) (y := c.rules.client_id_bytes)
    (by scalar_tac))
  rw [ht, bind_ok]
  obtain ⟨x, hx, hxv⟩ := reply_bytes_loop_eq c f hf hle _ 1#usize t rfl (by simp) (by
    rw [htv, hi1']; simp; omega)
  exact ⟨x, hx, by rw [hxv, htv, hi1']; rfl⟩

end DhcpServerBudget
