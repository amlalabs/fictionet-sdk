import LinkLayer.Effect.MarkKept.EveryCall
import LinkLayer.Step.Called
import LinkLayer.Top.LookupsKept
import LinkLayer.Top.WaitsAfterLookup

/-! # A frame for a hop Link has to look up first

The layer above asks Link for the header of a frame, is told `Later`, asks Link to look the hop up and to prepare
its own next frame. `asked_waits`: up to the time Link named, the lookup waits. Where Link named none, IP hears of the
end of the lookup, and it waits until Link's wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {link headed waiting next : ArrayLink} {now : U64}

/-- Until Link's wake after a `prepare` the lookup waits. -/
private theorem LookupOwed.prepared {address : U32} (held : LookupOwed waiting address) (eth : EthernetAt waiting)
    (cleared : EmptyCleared waiting.neighbours) {o}
    (ran : linkLayer.prepare waiting now = ok (o, next)) (free : next.deferred ≠ .At next.now) {wake t : U64}
    (wakes : linkLayer.wake next = ok wake) (soon : t.val < wake.val) : WaitsUntil next address t := by
  have after := (LookupsKept.prepare ran).owed held
  exact ⟨after.table, prepare_preserves emptyClearedKeeper.sending cleared ran,
    fun _ => after.waits (eth.prepare ran) free wakes soon⟩

/-- Asked again, Link gives the same answer. -/
theorem LinkCalled.later_again {config : memory.Config} {defers : Prop} (called : LinkCalled config defers link)
    {request : fictionet_interface_packets.Frame U32} (later : linkLayer.header link request = ok (.Later, headed)) :
    linkLayer.header headed request = ok (.Later, headed) := by
  obtain ⟨_, once, twice, -⟩ :=
    header_from_run_stable link request called.ready.2.1.1 _ ((header_effect Mem link request _).mp (header_answer_of_ok Mem _ _ _ _ later))
  obtain rfl := (Library.ok_pair_inj (later.symm.trans once)).2
  exact twice

/-- Link had nothing to do, answered `Later` for an IPv4 hop, looked the hop up and prepared its next frame. -/
theorem asked_waits {config : memory.Config} {defers : Prop} (called : LinkCalled config defers link)
    (never : link.deferred = .Never)
    (idle : Idle link)
    (low : link.now.val < U64.max / 2) (same : now.val ≤ link.now.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    (later : linkLayer.header link request = ok (.Later, headed)) {first : fictionet_core.layer.Retry}
    (wanted : linkLayer.want_retry headed now request = ok (some first, waiting)) {o}
    (again : linkLayer.prepare waiting now = ok (o, next)) (eth : EthernetAt headed) (eth' : EthernetAt waiting) :
    (∀ w, first = .At w → ∀ t : U64, t.val < w.val → WaitsUntil next (core.num.U32.from_be_bytes hop) t) ∧
      (first = .OnLowerProgress → LookupOwed next (core.num.U32.from_be_bytes hop) ∧
        ∀ wake, linkLayer.wake next = ok wake → ∀ t : U64, t.val < wake.val →
          WaitsUntil next (core.num.U32.from_be_bytes hop) t) := by
  obtain ⟨frame, -⟩ := header_preserves_coherent called.ready.2.1.1 later
  have twice := called.later_again later
  have called := called.header later
  have calledWaiting := called.want_retry wanted
  have marked : waiting.deferred = .Never :=
    (LinkMarkKept.want_retry_mark Mem wanted).trans ((LinkMarkKept.header_mark Mem later).trans never)
  have markedNext : next.deferred = .Never := (LinkMarkKept.prepare_mark Mem again).trans marked
  obtain ⟨ready, table, cleared, -⟩ := called.ready
  have clock : headed.now = link.now := by rw [frame]
  have idle : Idle headed := by rw [frame]; exact ⟨idle.frames, idle.timers⟩
  obtain ⟨timed, untimed⟩ := retry_waits eth ready table cleared idle (clock ▸ low) (clock ▸ same) to_ twice wanted (by simp [marked])
  refine ⟨fun w is t soon => (LookupsKept.prepare again).waits (timed w is t soon), fun is => ?_⟩
  have held := untimed is
  exact ⟨(LookupsKept.prepare again).owed held, fun wake wakes t soon =>
    held.prepared eth' calledWaiting.ready.2.2.1 again (by simp [markedNext]) wakes soon⟩

/-- Only a link on Ethernet answers `Later`. -/
theorem later_ethernet {request : fictionet_interface_packets.Frame U32}
    (later : linkLayer.header link request = ok (.Later, headed)) : link.medium = .Ethernet := by
  cases (header_effect Mem link request _).mp (header_answer_of_ok Mem _ _ _ _ later) <;> assumption

end LinkLayerTop
