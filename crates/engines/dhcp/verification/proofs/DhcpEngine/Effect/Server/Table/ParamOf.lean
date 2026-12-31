import DhcpEngine.Lemmas.Server.Lib

/-! # `table::param_of`, the one place proofs read it

`param_of params code`: where the first of the first `count` stored
parameters of `code` lies in the parameter octets, as a start and a length
(RFC 2131 section 4.3.1: the server answers with the parameters it keeps for
the client).

Form: straight-line (one outcome). `param_of_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The first of the first `count` stored parameters of `code`, as a start
and a length. -/
def paramOf (prm : server.Params) (code : U8) : Option (Usize × Usize) :=
  ((prm.entries.val.take prm.count.val).find? (fun e => e.code == code)).map
    (fun e => (UScalar.cast .Usize e.start, UScalar.cast .Usize e.length))

/-- The effect lemma of `table::param_of`, on at most 154 entries
(`PARAMS_MAX`). -/
theorem param_of_eq (prm : server.Params) (code : U8) (hc : prm.count.val ≤ 154) :
    server.table.param_of prm code = ok (paramOf prm code) := by
  have hel : prm.entries.val.length = 154 := by simp
  have key : ∀ n (i : Usize), prm.count.val - i.val = n → i.val ≤ prm.count.val →
      server.table.param_of_loop prm code i =
        ok ((((prm.entries.val.take prm.count.val).drop i.val).find? (fun e => e.code == code)).map
          (fun e => (UScalar.cast .Usize e.start, UScalar.cast .Usize e.length))) := by
    intro n
    induction n with
    | zero =>
      intro i hn hle
      rw [server.table.param_of_loop]
      have : ¬ (i < prm.count) := by change ¬ (i.val < prm.count.val); omega
      simp only [this, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    | succ n ih =>
      intro i hn hle
      have hi : i.val < prm.count.val := by omega
      have hil : i.val < (prm.entries.val.take prm.count.val).length := by simp; omega
      have hidx : Array.index_usize prm.entries i = ok (prm.entries.val[i.val]'(by omega)) := by
        simp [Array.index_usize, List.getElem?_eq_getElem
            (show i.val < prm.entries.val.length by omega)]
      rw [server.table.param_of_loop]
      have hlt : i < prm.count := hi
      simp only [hlt, ↓reduceIte, hidx, bind_ok]
      rw [List.drop_eq_getElem_cons hil, List.find?_cons]
      have hget : (prm.entries.val.take prm.count.val)[i.val] = prm.entries.val[i.val] := by
        simp
      rw [hget]
      by_cases hce : prm.entries.val[i.val].code = code
      · simp [hce, lift]
      · have hf : (prm.entries.val[i.val].code == code) = false := by simpa using hce
        simp only [hce, ↓reduceIte, hf]
        obtain ⟨i1, hi1, hi1v⟩ := next i (by scalar_tac)
        rw [hi1, bind_ok, ih i1 (by omega) (by omega), hi1v]
  unfold server.table.param_of paramOf
  rw [key _ 0#usize rfl (Nat.zero_le _)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerEffect
