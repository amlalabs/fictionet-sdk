import DhcpEngine.Lemmas.Server.Compact
import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::drop_key_offers`, the one place proofs read it

`drop_key_offers rows len key`: the offer rows in use not of `key`
(`same_key` answers `false`), copied in order to the front, and their
number.

Form: a loop with one outcome. `drop_key_offers_step` and
`drop_key_offers_stop` are its equation lemmas; `drop_key_offers_ok` reads
its answer and `drop_key_offers_total` gives one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDrop

theorem drop_key_offers_step (len : Usize) (key : server.Key) :
    CompactStep len (fun o => server.table.same_key o.key key)
      (server.table.drop_key_offers_loop · len key) := by
  intro rows kept i z x hi hz hx
  dsimp only
  have hix : Slice.index_usize rows i = ok x := by simp [Slice.index_usize, hx]
  rw [server.table.drop_key_offers_loop]
  simp only [show i < len from hi, ↓reduceIte, hix, bind_ok, hz]

theorem drop_key_offers_stop (len : Usize) (key : server.Key) :
    CompactStop len (server.table.drop_key_offers_loop · len key) := by
  intro rows kept i hi
  dsimp only
  have hn : ¬ i < len := fun h => by have : i.val < len.val := h; omega
  rw [server.table.drop_key_offers_loop]
  simp only [hn, ↓reduceIte]

/-- The effect lemma of `table::drop_key_offers`: for a reading `keep` of
`same_key`'s answers, it keeps the offer rows in use `keep` keeps. -/
theorem drop_key_offers_ok (rows : Slice server.Offer) (len : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length) (keep : server.Offer → Bool)
    (hkeep : ∀ o b, server.table.same_key o.key key = ok b → keep o = !b)
    (kept : Usize) (rows' : Slice server.Offer)
    (h : server.table.drop_key_offers rows len key = ok (kept, rows')) :
    rows'.val.length = rows.val.length ∧ kept.val ≤ len.val ∧
      rows'.val.take kept.val = (rows.val.take len.val).filter keep :=
  compact_run rows len hlen _ keep (fun _ _ b hb => hkeep _ b hb) _
    (drop_key_offers_step len key) (drop_key_offers_stop len key) kept rows' h

/-- `drop_key_offers` answers on rows and a key of at most 255 octets. -/
theorem drop_key_offers_total (rows : Slice server.Offer) (len : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length) (keep : server.Offer → Bool)
    (hkeep : ∀ o b, server.table.same_key o.key key = ok b → keep o = !b)
    (hkeys : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ r, server.table.drop_key_offers rows len key = ok r :=
  compact_loop_total rows.val len hlen _ keep (fun _ _ b hb => hkeep _ b hb)
    (fun j hj => ⟨_, same_key_eq _ key (hkeys _ (mem_take_at rows.val hj (by omega))) hk⟩)
    _ (drop_key_offers_step len key) (drop_key_offers_stop len key)
    _ rows 0#usize 0#usize rfl (by simp) (Compacted.start _ _)

end DhcpServerDrop
