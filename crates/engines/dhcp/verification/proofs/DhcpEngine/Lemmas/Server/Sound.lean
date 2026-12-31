import DhcpEngine.Lemmas.Server.CfgOk
import DhcpEngine.Effect.Values.Decode

/-! # What the server's proofs share

Results and comparisons read back (`bind_ok_inv`, `val_le_of_not_lt`), an arena's view
(`viewOf_of`), and the pool a subnet number names (`sound_networkOf_inj`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerReplyCfg

namespace DhcpServerSound

/-- A computation that returned through a bind returned at its first step. -/
theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A comparison that failed, on values. -/
theorem val_le_of_not_lt {ty : UScalarTy} {a b : UScalar ty} (h : ¬ b < a) : a.val ≤ b.val := by
  have : ¬ b.val < a.val := fun h' => h ((UScalar.lt_equiv _ _).2 h')
  omega

/-- A comparison that failed, on values. -/
theorem val_lt_of_not_le {ty : UScalarTy} {a b : UScalar ty} (h : ¬ b ≤ a) : a.val < b.val := by
  have : ¬ b.val ≤ a.val := fun h' => h ((UScalar.le_equiv _ _).2 h')
  omega

/-- `ip` is injective. -/
theorem ip_inj {a b : U32} (h : ip a = ip b) : a = b := by
  have := congrArg UInt32.toNat h
  simp only [ip, DhcpEngineValues.u32_ofNat_toNat] at this
  exact UScalar.eq_of_val_eq this

/-- An arena's view, from what its `as_ref` returned. -/
theorem viewOf_of {X T : Type} (r : core.convert.AsRef X (Slice T)) (x : X) (sl : Slice T)
    (h : core.convert.AsRef.as_ref r x = ok sl) : viewOf r x = sl.val := by
  simp [viewOf, h]

/-- A slice read in bounds. -/
theorem index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- In a sound configuration a pool row is named by its subnet number. -/
theorem sound_networkOf_inj (c : server.config.Config) (h : CfgOk c)
    (i j : Usize) (hi : i.val < c.pools.val.length) (hj : j.val < c.pools.val.length)
    (heq : networkOf c.pools.val i = networkOf c.pools.val j) : i = j := by
  simp only [networkOf, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at heq
  exact UScalar.eq_of_val_eq (h.network_inj hi hj (ip_inj heq))

end DhcpServerSound
