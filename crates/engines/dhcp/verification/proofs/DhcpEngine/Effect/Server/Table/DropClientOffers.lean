import DhcpEngine.Lemmas.Server.Compact
import DhcpEngine.Effect.Server.Table.Replaced

/-! # `table::drop_client_offers`, the one place proofs read it

`drop_client_offers rows len pool key address`: the offer rows in use that
a new offer does not replace (`replaced` answers `false`), copied in order
to the front, and their number.

Form: a loop with one outcome. `drop_client_offers_step` and
`drop_client_offers_stop` are its equation lemmas; `drop_client_offers_spec`
states its answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDrop

theorem drop_client_offers_step (len pool : Usize) (key : server.Key) (address : U32) :
    CompactStep len (fun o => server.table.replaced o pool key address)
      (server.table.drop_client_offers_loop · len pool key address) := by
  intro rows kept i z x hi hz hx
  dsimp only
  have hix : Slice.index_usize rows i = ok x := by simp [Slice.index_usize, hx]
  rw [server.table.drop_client_offers_loop]
  simp only [show i < len from hi, ↓reduceIte, hix, bind_ok, hz]

theorem drop_client_offers_stop (len pool : Usize) (key : server.Key) (address : U32) :
    CompactStop len (server.table.drop_client_offers_loop · len pool key address) := by
  intro rows kept i hi
  dsimp only
  have hn : ¬ i < len := fun h => by have : i.val < len.val := h; omega
  rw [server.table.drop_client_offers_loop]
  simp only [hn, ↓reduceIte]

theorem drop_client_offers_keep (rows : Slice server.Offer) (len pool : Usize)
    (key : server.Key) (address : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∀ j (hj : j < len.val) b,
      server.table.replaced (rows.val[j]'(by omega)) pool key address = ok b →
        replacedKept pool key address (rows.val[j]'(by omega)) = !b := by
  intro j hj b hb
  rw [replaced_eq _ pool key address (hrows _ (mem_take_at rows.val hj (by omega))) hk] at hb
  rw [← ok_inj hb]
  simp

/-- The effect lemma of `table::drop_client_offers`, on keys of at most 255
octets: it answers, keeping, in order and at the front of the arena, the
offer rows in use that stay (`replacedKept`); the arena's length is
unchanged. -/
theorem drop_client_offers_spec (rows : Slice server.Offer) (len pool : Usize)
    (key : server.Key) (address : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ kept rows', server.table.drop_client_offers rows len pool key address = ok (kept, rows') ∧
      rows'.val.length = rows.val.length ∧ kept.val ≤ len.val ∧
      rows'.val.take kept.val = (rows.val.take len.val).filter (replacedKept pool key address) := by
  have hkeep := drop_client_offers_keep rows len pool key address hlen hrows hk
  obtain ⟨⟨kept, rows'⟩, h⟩ := compact_loop_total rows.val len hlen _
      (replacedKept pool key address)
    hkeep
    (fun j hj => ⟨_, replaced_eq _ pool key address
      (hrows _ (mem_take_at rows.val hj (by omega))) hk⟩)
    _ (drop_client_offers_step len pool key address) (drop_client_offers_stop len pool key address)
    _ rows 0#usize 0#usize rfl (by simp) (Compacted.start _ _)
  exact ⟨kept, rows', h, compact_run rows len hlen _ _ hkeep _
    (drop_client_offers_step len pool key address) (drop_client_offers_stop len pool key address)
    kept rows' h⟩

end DhcpServerDrop
