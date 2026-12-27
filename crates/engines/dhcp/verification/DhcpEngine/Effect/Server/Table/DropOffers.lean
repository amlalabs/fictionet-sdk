import DhcpEngine.Lemmas.Server.Compact

/-! # `table::drop_offers`, the one place proofs read it

`drop_offers rows len now_ms`: the offer rows in use still held at `now_ms`,
copied in order to the front, and their number.

Form: a loop with one outcome. `drop_offers_step` and `drop_offers_stop` are
its equation lemmas; `drop_offers_spec` states its answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDrop

/-- An offer still held at `now` (ms): kept by `drop_offers`. -/
def offerHeld (now : U64) (o : server.Offer) : Bool := decide (now < o.held_until_ms)

theorem drop_offers_step (len : Usize) (now : U64) :
    CompactStep len (fun o => ok (!offerHeld now o)) (server.table.drop_offers_loop · len now) := by
  intro rows kept i z x hi hz hx
  dsimp only
  have hix : Slice.index_usize rows i = ok x := by simp [Slice.index_usize, hx]
  rw [server.table.drop_offers_loop]
  simp only [show i < len from hi, ↓reduceIte, hix, bind_ok, hz]
  by_cases hp : now < x.held_until_ms <;> simp [hp, offerHeld]

theorem drop_offers_stop (len : Usize) (now : U64) :
    CompactStop len (server.table.drop_offers_loop · len now) := by
  intro rows kept i hi
  dsimp only
  have hn : ¬ i < len := fun h => by have : i.val < len.val := h; omega
  rw [server.table.drop_offers_loop]
  simp only [hn, ↓reduceIte]

/-- The effect lemma of `table::drop_offers`: it keeps, in order, the offer
rows in use still held at `now`, at the front of the arena; the arena's
length is unchanged. -/
theorem drop_offers_spec (rows : Slice server.Offer) (len : Usize) (now : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ k' rows', server.table.drop_offers rows len now = ok (k', rows') ∧
      rows'.val.length = rows.val.length ∧ k'.val ≤ len.val ∧
      rows'.val.take k'.val = (rows.val.take len.val).filter (offerHeld now) := by
  have hkeep : ∀ j (hj : j < len.val) b, (fun o => (ok (!offerHeld now o) : Result Bool))
      (rows.val[j]'(by omega)) = ok b → offerHeld now (rows.val[j]'(by omega)) = !b :=
    fun j _ b hb => by rw [← ok_inj hb]; simp
  obtain ⟨⟨k', rows'⟩, h⟩ := compact_loop_total rows.val len hlen _ (offerHeld now) hkeep
    (fun j _ => ⟨_, rfl⟩) _ (drop_offers_step len now) (drop_offers_stop len now)
    _ rows 0#usize 0#usize rfl (by simp) (Compacted.start _ _)
  exact ⟨k', rows', h, compact_run rows len hlen _ (offerHeld now) hkeep _
    (drop_offers_step len now) (drop_offers_stop len now) k' rows' h⟩

end DhcpServerDrop
