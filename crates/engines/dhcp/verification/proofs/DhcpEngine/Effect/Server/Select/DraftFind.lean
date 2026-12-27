import DhcpEngine.Lemmas.Server.Lib
import DhcpEncodeBase

/-! # `select::Draft::find`, the one place proofs read it

`Draft::find draft code`: the start and length of the first entry of
`code` among the draft's `count` entries, or none.

Form: straight-line (one outcome). `find_eq` is its equation lemma, through
`find_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

theorem find_loop_eq (d : server.select.Draft) (hc : d.count.val ≤ 160) (code : U8) :
    ∀ n (i : Usize), d.count.val - i.val = n → i.val ≤ d.count.val →
      server.select.Draft.find_loop d code i =
        ok ((((d.entries.val.take d.count.val).drop i.val).find? (fun e => e.code == code)).map
          (fun e => (e.start, e.len))) := by
  have hel : d.entries.val.length = 160 := by simp
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.Draft.find_loop]
    have : ¬ (i < d.count) := by change ¬ (i.val < d.count.val); omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro i hn hle
    have hi : i.val < d.count.val := by omega
    have hil : i.val < (d.entries.val.take d.count.val).length := by simp; omega
    rw [server.select.Draft.find_loop]
    have hlt : i < d.count := hi
    simp only [hlt, ↓reduceIte, DhcpEncode.array_idx d.entries i (by simp; omega), bind_ok]
    rw [List.drop_eq_getElem_cons hil, List.find?_cons]
    have hget : (d.entries.val.take d.count.val)[i.val] = d.entries.val[i.val] := by simp
    rw [hget]
    by_cases hce : d.entries.val[i.val].code = code
    · simp [hce]
    · have hf : (d.entries.val[i.val].code == code) = false := by simpa using hce
      simp only [hce, ↓reduceIte, hf]
      obtain ⟨i1, hi1, hi1v⟩ := DhcpServerEffect.next i (by
        have : (160 : Nat) < Usize.max := by scalar_tac
        omega)
      rw [hi1, bind_ok, ih i1 (by omega) (by omega), hi1v]

/-- The effect lemma of `select::Draft::find`, on at most 160 entries. -/
theorem find_eq (d : server.select.Draft) (hc : d.count.val ≤ 160) (code : U8) :
    server.select.Draft.find d code =
      ok (((d.entries.val.take d.count.val).find? (fun e => e.code == code)).map
        (fun e => (e.start, e.len))) := by
  unfold server.select.Draft.find
  rw [find_loop_eq d hc code _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
