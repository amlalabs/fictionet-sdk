import DhcpEngine.Lemmas.Server.Compact
import DhcpEngine.Effect.Server.Table.ProbationOver

/-! # `table::drop_declined`, the one place proofs read it

`drop_declined rows len now probation`: the declined rows in use whose
probation is not over (`probation_over` answers `false`), copied in order
to the front, and their number.

Form: a loop with one outcome. `drop_declined_step` and `drop_declined_stop`
are its equation lemmas; `drop_declined_spec` reads its answer and
`drop_declined_total` gives one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDrop

/-- Kept by `drop_declined`. -/
def declinedKept (now : U64) (probation : Option U64) (d : server.Declined) : Bool :=
  !declinedOver now probation d

theorem drop_declined_step (len : Usize) (now : U64) (probation : Option U64) :
    CompactStep len (fun d => server.table.probation_over d now probation)
      (server.table.drop_declined_loop · len now probation) := by
  intro rows kept i z x hi hz hx
  dsimp only
  have hix : Slice.index_usize rows i = ok x := by simp [Slice.index_usize, hx]
  rw [server.table.drop_declined_loop]
  simp only [show i < len from hi, ↓reduceIte, hix, bind_ok, hz]

theorem drop_declined_stop (len : Usize) (now : U64) (probation : Option U64) :
    CompactStop len (server.table.drop_declined_loop · len now probation) := by
  intro rows kept i hi
  dsimp only
  have hn : ¬ i < len := fun h => by have : i.val < len.val := h; omega
  rw [server.table.drop_declined_loop]
  simp only [hn, ↓reduceIte]

/-- The effect lemma of `table::drop_declined`: it kept, in order, the
declined rows in use whose probation is not over at `now`, at the front of
the arena; the arena's length is unchanged. -/
theorem drop_declined_spec (rows : Slice server.Declined) (len : Usize) (now : U64)
    (probation : Option U64) (hlen : len.val ≤ rows.val.length) (k' : Usize)
    (rows' : Slice server.Declined)
    (h : server.table.drop_declined rows len now probation = ok (k', rows')) :
    rows'.val.length = rows.val.length ∧ k'.val ≤ len.val ∧
      rows'.val.take k'.val = (rows.val.take len.val).filter (declinedKept now probation) :=
  compact_run rows len hlen _ (declinedKept now probation)
    (fun j _ b hb => by simp [declinedKept, ← probation_over_ok _ _ _ _ hb])
    _ (drop_declined_step len now probation) (drop_declined_stop len now probation) k' rows' h

/-- `drop_declined` answers when no row in use is marked after `now`. -/
theorem drop_declined_total (rows : Slice server.Declined) (len : Usize) (now : U64)
    (probation : Option U64) (hlen : len.val ≤ rows.val.length)
    (hat : ∀ d ∈ rows.val.take len.val, d.at_s.val ≤ now.val) :
    ∃ r, server.table.drop_declined rows len now probation = ok r :=
  compact_loop_total rows.val len hlen _ (declinedKept now probation)
    (fun j _ b hb => by simp [declinedKept, ← probation_over_ok _ _ _ _ hb])
    (fun j hj => probation_over_total _ now probation (hat _ (mem_take_at rows.val hj (by omega))))
    _ (drop_declined_step len now probation) (drop_declined_stop len now probation)
    _ rows 0#usize 0#usize rfl (by simp) (Compacted.start _ _)

end DhcpServerDrop
