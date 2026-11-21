module

public import FictionetCoreExamples
public import Pool

@[expose] public section

/-! # The example engine on a pool

`open_spec`, `close_spec`, `open_close`: the engine of `core-examples/src/pool.rs`, whose
connections own the buffers they were opened with, over any pool with the laws of
`PoolProofs.Laws`. A connection opened on two buffers and closed hands back exactly those
buffers; with no room, `open` hands them back at once.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace PoolProofs

/-! ## An engine over any pool, with the buffers handed in -/

section Example
variable {B P H : Type} {bm : core.convert.AsMut B (Slice U8)}
  {pl : pool.Pool P (fictionet_core_examples.pool.Connection B) H}
  {inv : P → Prop} {model : P → H → Option (fictionet_core_examples.pool.Connection B)} {issued : P → H → Prop}

/-- `open` over any pool with the laws: with room, the connection holds the two buffers
handed over and nothing else in the pool changes; with no room, the very same buffers come
back and nothing changes. -/
theorem open_spec (hl : Laws pl inv model issued) (e : fictionet_core_examples.pool.Connections B P)
    (bufs : fictionet_core_examples.pool.Buffers B) (hp : inv e.rows) :
    ∃ res e', fictionet_core_examples.pool.Connections.open bm pl e bufs = ok (res, e') ∧ inv e'.rows ∧
      match res with
      | .Ok h => ¬ issued e.rows h ∧
          model e'.rows h = some ⟨bufs.receive, bufs.send, 0#usize⟩ ∧
          ∀ h', h' ≠ h → model e'.rows h' = model e.rows h'
      | .Err back => back = bufs ∧ ∀ h', model e'.rows h' = model e.rows h' := by
  obtain ⟨res, p', ht, hinv, hres⟩ := hl.take e.rows ⟨bufs.receive, bufs.send, 0#usize⟩ hp
  unfold fictionet_core_examples.pool.Connections.open
  cases res with
  | Ok h =>
    obtain ⟨hn, _, hm, ho, _⟩ := hres
    exact ⟨.Ok h, { rows := p', marker := e.marker }, by simp [ht], hinv, hn, hm, ho⟩
  | Err row =>
    obtain ⟨hrow, ho, _⟩ := hres
    subst hrow
    exact ⟨.Err ⟨bufs.receive, bufs.send⟩, { rows := p', marker := e.marker }, by simp [ht],
      hinv, rfl, ho⟩

/-- `close` over any pool with the laws hands back the buffers of the connection the
handle names, and the handle names nothing after. -/
theorem close_spec (hl : Laws pl inv model issued) (e : fictionet_core_examples.pool.Connections B P) (h : H)
    (hp : inv e.rows) :
    ∃ e', fictionet_core_examples.pool.Connections.close bm pl e h =
        ok ((model e.rows h).map (fun c => ⟨c.receive, c.send⟩), e') ∧
      inv e'.rows ∧ model e'.rows h = none ∧
      ∀ h', h' ≠ h → model e'.rows h' = model e.rows h' := by
  obtain ⟨p', hg, hinv, hn, ho, _⟩ := hl.give e.rows h hp
  unfold fictionet_core_examples.pool.Connections.close
  cases hm : model e.rows h with
  | none => exact ⟨{ rows := p', marker := e.marker }, by simp [hg, hm], hinv, hn, ho⟩
  | some c => exact ⟨{ rows := p', marker := e.marker }, by simp [hg, hm], hinv, hn, ho⟩

/-- Over any pool with the laws: a connection opened on two buffers and then closed hands
back exactly those two buffers. -/
theorem open_close (hl : Laws pl inv model issued) (e : fictionet_core_examples.pool.Connections B P)
    (bufs : fictionet_core_examples.pool.Buffers B) (hp : inv e.rows) :
    ∃ res e', fictionet_core_examples.pool.Connections.open bm pl e bufs = ok (res, e') ∧
      match res with
      | .Ok h => ∃ e'', fictionet_core_examples.pool.Connections.close bm pl e' h = ok (some bufs, e'')
      | .Err back => back = bufs := by
  obtain ⟨res, e', ho, hinv, hres⟩ := open_spec (bm := bm) hl e bufs hp
  refine ⟨res, e', ho, ?_⟩
  cases res with
  | Ok h =>
    obtain ⟨_, hm, _⟩ := hres
    obtain ⟨e'', hc, _⟩ := close_spec (bm := bm) hl e' h hinv
    rw [hm] at hc
    exact ⟨e'', hc⟩
  | Err back => exact hres.1

end Example

end PoolProofs
