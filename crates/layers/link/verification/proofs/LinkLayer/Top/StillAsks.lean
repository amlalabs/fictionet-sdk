import LinkLayer.Top.NoPlace
import LinkLayer.Top.SettledPull
import LinkLayer.Top.WaitsAfterPrepare

/-! # Link still asks for a hop

`StillAsks link address t`: a frame to `address` that Link refused at `t` is one it would refuse again. There is no place
for its lookup, or its row is open, or IP has not heard of its end. `want` starts it for a hop that Link answered `Later`
for. It lasts as long as the lookups are kept, and until the ARP timer goes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {link headed asked a b : lm.State} {address : U32} {t u : U64}

def StillAsks (link : lm.State) (address : U32) (t : U64) : Prop := NoPlaceUntil link address t ∨ LookupOwed link address

/-- Where no lookup is over, one that made its last request rests. -/
private theorem rests_of_unspent {n : Neighbour} (none_ : LinkDriven.NoSpent a a.now) (row : n ∈ a.neighbours.val)
    (open_ : isPending n.kept) (spent : n.sent.val = 3) (low : a.now.val < U64.max - 1) : a.now.val < restsUntil n := by
  rw [restsUntil, ite_eq_left open_, arpRetryAt, ite_eq_left spent]
  by_contra late
  obtain ⟨spaced, over⟩ := max_le_iff.mp (not_lt.mp late)
  refine none_ n row ⟨open_, UScalar.eq_of_val_eq (by rw [spent, arp_attempts_eq]; rfl), ?_, over⟩
  rw [spaced_eq, ok.injEq, spacedNow_iff]
  cases asked : n.asked <;> simp only [asked, whenReady] at spaced ⊢
  omega

theorem StillAsks.kept (asks : StillAsks a address t) (kept : LookupsKept a b) : StillAsks b address t :=
  asks.imp kept.lacks kept.owed

theorem StillAsks.later (asks : StillAsks a address t) (clock : a.now.val ≤ t.val) (early : u.val < a.arp_due.val) :
    StillAsks a address u := asks.imp_left (·.later clock early)

/-- Until Link's wake it waits. -/
theorem StillAsks.waits (asks : StillAsks a address t) (clock : a.now.val ≤ t.val) (due : RowsDue a) (free : a.deferred ≠ .At a.now)
    {wake : U64} (wakes : lm.layer.wake a = ok wake) (past : wake.val = U64.max ∨ t.val < wake.val) : Waits4 a address t := by
  rcases asks with none_ | owed
  · have := (none_.lacks clock).low
    exact none_.waits clock (link_quiet free wakes (by omega)).2.2.1
  · exact owed.waits due free wakes (past.resolve_left (owed.wakes due free wakes).ne)

/-- Where Link is settled at its clock, it answered `Later` for an IPv4 hop and was asked to look it up. -/
theorem LinkCalled.still_asks {config : memory.Config} {defers : Prop} (called : LinkCalled config defers link) (eth : EthernetAt headed)
    (settled : LinkSettled link.now link link) (hold : link.unreachable_ms.val ≤ 3000) (low : link.now.val < U64.max / 2)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    (later : lm.layer.header link request = ok (.Later, headed)) (ran : lm.layer.want headed link.now request = ok asked) :
    StillAsks asked (core.num.U32.from_be_bytes hop) link.now := by
  have again := called.later_again later
  have settled := settled.header later
  have called := called.header later
  have frame := header_frame lm.mem later
  have clock : headed.now = link.now := by rw [frame]
  have low : headed.now.val < U64.max - 1 := by rw [clock]; omega
  have hold : headed.unreachable_ms.val ≤ 3000 := by rw [frame]; exact hold
  obtain ⟨ready, table, cleared, -⟩ := called.ready
  obtain ⟨ask, looked⟩ := want_looks_up eth clock.ge to_ again ran
  have after := eth.want clock.ge to_ ran
  obtain ⟨ready', table', cleared', -⟩ := (called.want ran).ready
  have addressed : 0 < headed.addresses_len.val := Nat.pos_of_ne_zero fun none_ => ask.addressed (UScalar.eq_of_val_eq none_)
  refine or_iff_not_imp_right.mpr fun lost => ⟨table', cleared', fun _ => ?_⟩
  have lost : ¬ (0 < asked.owed_up_len.val ∨ RowOpen asked _) := fun owed =>
      lost ⟨ready', table', after.addresses ▸ addressed, owed⟩
  obtain ⟨_, _, full⟩ := (lookup_opens ready table (by omega) ask looked (by omega)).resolve_left (lost ∘ .inr)
  rw [← clock]
  refine .of_full addressed full.freedAt full.nextArp full.rows after.addresses full.due (by omega) (fun n member => ?_)
    fun _ _ _ => congrArg _ after.now
  have row : n ∈ headed.neighbours.val := full.rows ▸ member
  obtain ⟨ends, counted⟩ := after.holds hold n member
  refine ⟨full.other n row, after.wanted n member, ends, fun open_ => (counted open_).2, ?_⟩
  by_cases open_ : isPending n.kept
  · rcases (counted open_).1.lt_or_eq with unspent | spent
    · exact .inr ⟨open_, unspent⟩
    · exact .inl (rests_of_unspent (settled.arp.spent.resolve_right fun none_ => ask.addressed none_.1) row open_ spent low)
  · refine .inl (Nat.lt_of_not_le fun gone => open_ (full.held n row ?_).1)
    rw [restsUntil, ite_eq_right open_] at gone
    rwa [arpFreeAt, ite_eq_right open_]

#print axioms LinkCalled.still_asks

end LinkLayerTop
