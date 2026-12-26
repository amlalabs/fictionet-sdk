import LinkLayer.Top.WaitsAfterPrepare

/-! # Link still asks for a hop

`StillAsks link address t`: a frame to `address` that Link refused at `t` is one it would refuse again. The lookup
waits until after `t`, or its row is open, or IP has not heard of its end. `want` starts it for a hop that Link
answered `Later` for, and it lasts as long as the lookups are kept. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {link headed asked a b : ArrayLink} {address : U32} {t : U64}

def StillAsks (link : ArrayLink) (address : U32) (t : U64) : Prop := WaitsUntil link address t ∨ LookupOwed link address

theorem StillAsks.kept (asks : StillAsks a address t) (kept : LookupsKept a b) : StillAsks b address t :=
  asks.imp kept.waits kept.owed

/-- Link had nothing to do, answered `Later` for an IPv4 hop and was asked to look it up. -/
theorem LinkCalled.still_asks {config : memory.Config} {defers : Prop} (called : LinkCalled config defers link) (eth : EthernetAt headed)
    (idle : Idle link) (low : link.now.val < U64.max / 2)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    (later : linkLayer.header link request = ok (.Later, headed)) (ran : linkLayer.want headed link.now request = ok asked) :
    StillAsks asked (core.num.U32.from_be_bytes hop) link.now := by
  have frame := header_frame Mem later
  have clock : headed.now = link.now := by rw [frame]
  have idle : Idle headed := by rw [frame]; exact ⟨idle.frames, idle.timers⟩
  have again := called.later_again later
  have called := called.header later
  obtain ⟨ready, table, -⟩ := called.ready
  refine (want_waits eth ready table idle (clock ▸ low) clock.ge to_ again ran).2.symm.imp_left
    fun ⟨waits, idle, none_⟩ => ?_
  obtain ⟨-, table, cleared, -⟩ := (called.want ran).ready
  have early := (idle.timers none_).1
  rw [(eth.want clock.ge to_ ran).now, clock] at early
  exact ⟨table, cleared, fun _ => waits.until_timer _ early⟩

#print axioms LinkCalled.still_asks

end LinkLayerTop
