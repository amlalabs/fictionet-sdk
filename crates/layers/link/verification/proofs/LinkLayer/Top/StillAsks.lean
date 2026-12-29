import LinkLayer.Top.WaitsAfterPrepare

/-! # Link still asks for a hop

`StillAsks link address t`: a frame to `address` that Link refused at `t` is one it would refuse again. There is no place
for its lookup, or its row is open, or IP has not heard of its end. `want` starts it for a hop that Link answered `Later`
for. It lasts as long as the lookups are kept, and until the ARP timer goes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {link headed asked a b : lm.State} {address : U32} {t u : U64}

def StillAsks (link : lm.State) (address : U32) (t : U64) : Prop := NoPlaceUntil link address t ∨ LookupOwed link address

theorem StillAsks.kept (asks : StillAsks a address t) (kept : LookupsKept a b) : StillAsks b address t :=
  asks.imp kept.lacks kept.owed

theorem StillAsks.later (asks : StillAsks a address t) (clock : a.now.val ≤ t.val) (early : u.val < a.arp_due.val) :
    StillAsks a address u := asks.imp_left (·.later clock early)

/-- Link had nothing to do, answered `Later` for an IPv4 hop and was asked to look it up. -/
theorem LinkCalled.still_asks {config : memory.Config} {defers : Prop} (called : LinkCalled config defers link) (eth : EthernetAt headed)
    (hold : link.unreachable_ms.val ≤ 3000) (idle : Idle link) (low : link.now.val < U64.max / 2)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    (later : lm.layer.header link request = ok (.Later, headed)) (ran : lm.layer.want headed link.now request = ok asked) :
    StillAsks asked (core.num.U32.from_be_bytes hop) link.now := by
  have frame := header_frame lm.mem later
  have clock : headed.now = link.now := by rw [frame]
  have idle : Idle headed := by rw [frame]; exact ⟨idle.frames, idle.timers⟩
  have again := called.later_again later
  have called := called.header later
  obtain ⟨ready, table, -⟩ := called.ready
  have ⟨addressed, waits⟩ := want_waits eth ready table idle (clock ▸ low) clock.ge to_ again ran
  obtain ⟨ready, table, cleared, -⟩ := (called.want ran).ready
  refine or_iff_not_imp_right.mpr fun lost => ?_
  have shut (open_ : RowOpen asked _) : False := lost ⟨ready, table, addressed, .inr open_⟩
  obtain ⟨early, timed⟩ := (waits.resolve_left lost).1.timer.resolve_left shut
  have after := eth.want clock.ge to_ ran
  rw [after.now, clock] at early
  have rows {t : U64} (soon : t.val < asked.arp_due.val) := ((waits.resolve_left lost).1.until_timer t soon).resolve_left
    fun ⟨n, row, open_, named, _⟩ => shut ⟨n, row, open_, named⟩
  refine ⟨table, cleared, fun _ => ⟨early, timed, fun n row => (rows early n row).1, fun n row => ?_,
    after.ready (by rw [frame]; exact hold), after.wanted⟩⟩
  by_contra sooner
  obtain ⟨t, value⟩ : ∃ t : U64, t.val = restsUntil n :=
    ⟨UScalar.ofNatCore _ ((not_le.mp sooner).trans asked.arp_due.hBounds), UScalar.ofNatCore_val_eq _⟩
  exact absurd (rows (t := t) (by omega) n row).2 (by omega)

#print axioms LinkCalled.still_asks

end LinkLayerTop
