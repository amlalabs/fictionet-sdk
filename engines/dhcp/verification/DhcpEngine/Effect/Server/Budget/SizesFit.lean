import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Budget.ControlBytes

/-! # `budget::sizes_fit`, the one place proofs read it

`sizes_fit config`: the control options (`CONTROL_BYTES`), the option
overhead and the longest client identifier, plus `code_cost` of every code
from 1 to 254, fit `REPLY_BYTES_MAX`. `sizes_fit_eq` reads it through a
reading `f` of `code_cost`'s answers.

Form: straight-line (one outcome). `sizes_fit_eq` is its equation lemma,
through `sizes_fit_loop_eq`. -/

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

theorem sizes_fit_loop_eq (c : server.config.Config) (f : Nat → Nat)
    (hf : ∀ code : U8, ∃ x, server.budget.code_cost c code = ok x ∧ x.val = f code.val)
    (hle : ∀ n, n < 255 → f n ≤ 258) :
    ∀ n (code total : Usize), 255 - code.val = n → code.val ≤ 255 →
      total.val + 258 * (255 - code.val) ≤ 2 ^ 32 - 1 →
      ∃ x, server.budget.sizes_fit_loop c.pools c.values c.explicit c.clients c.classes c.subnets
          c.recognized c.host c.default_lease c.maximum_lease c.lease_requests c.offer_hold_ms
          c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
          c.client_id_bytes_max c.vendor_items c.hardware_clients_max total code = ok x ∧
        x.val = total.val + sumFrom f code.val := by
  have hmax : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  intro n
  induction n with
  | zero =>
    intro code total hn hle' htot
    have h255 : code.val = 255 := by omega
    rw [server.budget.sizes_fit_loop]
    have hlt : ¬ (code < 255#usize) := by change ¬ (code.val < (255#usize).val); simp; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨total, rfl, ?_⟩
    rw [h255, sumFrom_end]
    rfl
  | succ n ih =>
    intro code total hn hle' htot
    have hlt' : code.val < 255 := by omega
    rw [server.budget.sizes_fit_loop]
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

/-- The effect lemma of `budget::sizes_fit`, read through `code_cost`'s
answers `f`, each at most 258, on client identifiers of at most 255
octets. -/
theorem sizes_fit_eq (c : server.config.Config) (f : Nat → Nat)
    (hf : ∀ code : U8, ∃ x, server.budget.code_cost c code = ok x ∧ x.val = f code.val)
    (hle : ∀ n, n < 255 → f n ≤ 258) (hid : c.client_id_bytes_max.val ≤ 255) :
    server.budget.sizes_fit c = ok (decide (275 + c.client_id_bytes_max.val + sumFrom f 1 ≤ 548)) := by
  have hmax : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  unfold server.budget.sizes_fit
  rw [control_bytes, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := 273#usize) (y := 2#usize)
    (by scalar_tac))
  rw [hi1, bind_ok]
  have hi1' : i1.val = 275 := by rw [hi1v]; simp
  obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.add_spec (x := i1) (y := c.client_id_bytes_max)
    (by scalar_tac))
  rw [ht, bind_ok]
  obtain ⟨x, hx, hxv⟩ := sizes_fit_loop_eq c f hf hle _ 1#usize t rfl (by simp) (by
    rw [htv, hi1']; simp; omega)
  rw [hx, bind_ok]
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := REPLY_BYTES_MAX_val
  have hiff : (x ≤ server.budget.REPLY_BYTES_MAX) ↔
      (275 + c.client_id_bytes_max.val + sumFrom f 1 ≤ 548) := by
    show x.val ≤ server.budget.REPLY_BYTES_MAX.val ↔ _
    simp [hR, hxv, htv, hi1']
  simp only [hiff]

end DhcpServerBudget
