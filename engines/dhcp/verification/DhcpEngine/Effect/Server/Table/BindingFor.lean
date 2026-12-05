import DhcpEngine.Effect.Server.Table.IsClient
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::binding_for`, the one place proofs read it

`binding_for rows len pool key`: the first of the first `len` rows that
`is_client` accepts for `key` on pool row `pool` (RFC 2131 section 4.3.1:
the server looks up the client's binding by its identity). `binding_for_effect`
reads it through `is_client`'s answers; on keys of at most 255 octets
(`KEY_BYTES_MAX`) `binding_for_first` reads it as the first row of the
client (`isClientOf`).

Form: branching. `binding_for_effect` is its iff; `binding_for_first` reads
a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether row `b` is the binding of `key` on pool row `pool`. -/
def isClientOf (pool : Usize) (key : server.Key) (b : server.Binding) : Bool :=
  decide (b.pool = pool ∧ keyOf b.key = keyOf key)

/-- The effect lemma of `table::binding_for`. -/
theorem binding_for_effect (rows : Slice server.Binding) (len pool : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length) (r : Option Usize) :
    server.table.binding_for rows len pool key = ok r ↔
      FirstOk rows.val len.val (fun b => server.table.is_client b pool key) 0 r := by
  have h := find_ok_loop rows.val len.val hlen rows.property
    (fun b => server.table.is_client b pool key) (server.table.binding_for_loop rows len pool key)
    (by
      intro i z hi hz
      rw [server.table.binding_for_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), hz,
        bind_ok])
    (by
      intro i hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.binding_for_loop]
      simp only [hn, ↓reduceIte])
    0#usize r
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at h
  unfold server.table.binding_for
  exact h

/-- On keys of at most 255 octets, `binding_for` answers the first row of
the client. -/
theorem binding_for_first (rows : Slice server.Binding) (len pool : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ r, server.table.binding_for rows len pool key = ok r ∧
      FirstAt (rows.val.take len.val) (isClientOf pool key) 0 r := by
  have hc : ∀ j (hj : j < len.val), server.table.is_client (rows.val[j]'(by omega)) pool key =
      ok (isClientOf pool key (rows.val[j]'(by omega))) := fun j hj =>
    is_client_eq _ pool key
      (hrows _ (List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by simp⟩)) hk
  obtain ⟨r, hf⟩ := FirstAt.exists (rows.val.take len.val)
    (by have := rows.property; rw [List.length_take]; omega) (isClientOf pool key) 0#usize
  exact ⟨r, (binding_for_effect rows len pool key hlen r).2 (hf.firstOk hlen hc), hf⟩

end DhcpServerEffect
