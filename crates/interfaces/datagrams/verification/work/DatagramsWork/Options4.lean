import FictionetInterfaceDatagramsCounted.Options4_bytes
import FictionetInterfaceDatagramsCounted.Options4_padded_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of padding IPv4 options and reading them back

At most 40 octets are copied. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_interface_datagrams.Counted

theorem Options4.padded_loop_rounds_le (options : Slice U8) (len : Usize) (out : Options4) («at» : Usize) :
    Bounded (Options4.padded_loop options len out «at») (len.val - «at».val) := by
  generalize hk : len.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing out «at» with
  | _ k ih =>
    subst hk
    rw [Options4.padded_loop]
    bound_ite
    · have IH : ∀ out' nxt, «at».val < nxt.val →
          Bounded (Options4.padded_loop options len out' nxt) (len.val - nxt.val) :=
        fun out' nxt less => ih _ (by scalar_tac) out' nxt rfl
      clear ih
      bound_done_split
    · bound_done

theorem Options4.padded.work (options : Slice U8) : Bounded (Options4.padded options) 50 := by
  unfold Options4.padded
  bound_done_split

/-- The octets that `bytes` lends are at most 40. -/
theorem Options4.bytes_run_len (options : Options4) :
    ∀ r c, (Options4.bytes options).run = ok (r, c) → r.length ≤ 40 := by
  intro r c run
  have ran := (Options4.bytes.erase options r).2 ⟨c, run⟩
  unfold fictionet_interface_datagrams.Options4.bytes at ran
  simp only [Aeneas.Std.lift, bind_ok] at ran
  split at ran
  · exact (Counted.len_index_range_to ran).1.trans_le (by simpa using (Counted.len_index_range_to ran).2)
  · rw [ok.injEq] at ran
    simp [← ran]

end fictionet_interface_datagrams.Counted
