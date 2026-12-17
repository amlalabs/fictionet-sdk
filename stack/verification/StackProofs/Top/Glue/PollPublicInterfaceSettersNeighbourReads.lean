import StackProofs.Top.Glue.PollPublicInterfaceSettersNeighbour
import LinkLayer.Effect.CachedLink

/-! What the next reads of the link see after the public IPv4 neighbour call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

variable {R MB : Usize} {l out : ArrayLink} {now : U64} {address : U32} {mac : Std.Array U8 6#usize}

/-- Every outcome changes the ARP table, its used prefix and its hint alone. -/
theorem NeighbourLearned.frame (learned : NeighbourLearned l now address mac out) :
    out = { l with
      neighbours := out.neighbours
      neighbours_used := out.neighbours_used
      neighbour_hint := out.neighbour_hint } := by
  cases learned with
  | group | locked | full => rfl
  | merged _ _ _ _ _ _ written | renewed _ _ _ _ _ written | added _ _ _ written => exact written.kept

/-- The call moves no deadline: what waits for this neighbour is due when it was before. -/
theorem NeighbourLearned.keeps_wake {s : Stack R MB}
    (learned : NeighbourLearned s.link now address mac out) :
    Stack.lower_wake { s with link := out } = Stack.lower_wake s := by
  rw [learned.frame]
  rfl

/-- Either nothing changed, or the address is found at `mac` at every time before its expiry. -/
theorem NeighbourLearned.lookup (learned : NeighbourLearned l now address mac out) :
    out = l ∨ ∀ t : U64, t.val < (learnUntil now l.keep_ms).val →
      Link.lookup Mem out address t = ok (some mac) := by
  have seen : ∀ {i : Usize} {row : Neighbour}, NeighbourWritten l i row out → row.address = address →
      row.link = mac → row.until = learnUntil now l.keep_ms → ∀ t : U64,
        t.val < (learnUntil now l.keep_ms).val → Link.lookup Mem out address t = ok (some mac) := by
    intro i row written named linked until_ t before
    have cached : Link.cached_link Mem out address t = ok (some mac) := by
      rw [cached_link_eq, written.hint]
      have live : t < row.until := by rw [until_]; exact before
      simp only [hintOf, named, live, linked, and_self, ↓reduceIte]
    unfold Link.lookup
    rw [cached, bind_ok]
  cases learned with
  | group | locked | full => exact .inl rfl
  | merged _ _ _ named _ _ written => exact .inr (seen written named rfl rfl)
  | renewed _ _ _ _ _ written | added _ _ _ written => exact .inr (seen written rfl rfl rfl)

/-- From its expiry on, the address learned is found no more. -/
theorem NeighbourLearned.lookup_expired (ready : NeighbourTableReady out)
    (learned : NeighbourLearned l now address mac out) (changed : out ≠ l) (t : U64)
    (past : (learnUntil now l.keep_ms).val ≤ t.val) :
    Link.lookup Mem out address t = ok none := by
  have gone : ∀ {i : Usize} {row : Neighbour}, NeighbourWritten l i row out → row.address = address →
      row.kept = .Resolved → row.until = learnUntil now l.keep_ms →
      Link.lookup Mem out address t = ok none := by
    intro i row written named resolved until_
    have notLive : ¬ t < row.until := by rw [until_]; exact Nat.not_lt.mpr past
    have atRow : out.neighbours.val[i.val]? = some row := by
      rw [written.rows, List.getElem?_set_self (by rw [nb_len_8]; exact written.place)]
    obtain ⟨found, foundAt⟩ := neighbour_place ready address
    have isRow : found.val = i.val := by
      by_contra apart
      by_cases low : found.val < 8
      · obtain ⟨n, atN, kept, same⟩ := foundAt.found low
        exact ready.distinct _ _ low written.place apart n row atN atRow kept
          (by rw [resolved]; exact nofun) (same.trans named.symm)
      · exact foundAt.none_before i.val (by have := written.place; omega) row atRow
          (by rw [resolved]; exact nofun) named
    have held : Link.held Mem out found t = ok false := by
      rw [held_eq_spec, isRow, atRow]
      exact congrArg ok (decide_eq_false fun live => notLive live.2)
    have cached : Link.cached_link Mem out address t = ok none := by
      rw [cached_link_eq, written.hint]
      simp only [hintOf, notLive, and_false, ↓reduceIte]
    have slot : Link.lookup_slot Mem out address t = ok none := by
      unfold Link.lookup_slot
      rw [foundAt.run, bind_ok, held, bind_ok]
      rfl
    unfold Link.lookup
    rw [cached, bind_ok]
    dsimp only
    rw [slot, bind_ok]
  cases learned with
  | group | locked | full => exact absurd rfl changed
  | merged _ _ resolved named _ _ written => exact gone written named resolved rfl
  | renewed _ _ _ _ _ written | added _ _ _ written => exact gone written rfl rfl rfl

/-- The group addresses ignored: multicast, the limited broadcast, and a configured directed
broadcast. Zero is none of them. -/
theorem neighbour_group_iff (l : ArrayLink) (address : U32) :
    Link.arp_group4 Mem l address = ok true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧
          address ∈ l.ipv4_broadcasts.val.take l.broadcasts_len.val := by
  obtain ⟨isGroup, read, reflects⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec Mem l l.ipv4_broadcasts.to_slice rfl address)
  rw [read, ok.injEq]
  simpa only [Array.val_to_slice] using reflects

theorem neighbour_zero_ordinary (l : ArrayLink) : Link.arp_group4 Mem l 0#u32 = ok false := by
  obtain ⟨isGroup, read, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec Mem l l.ipv4_broadcasts.to_slice rfl 0#u32)
  cases isGroup with
  | false => exact read
  | true =>
    rcases (neighbour_group_iff l 0#u32).mp read with multicast | limited | ⟨directed, _⟩
    · exact absurd multicast (by decide)
    · exact absurd limited (by decide)
    · exact absurd directed (by decide)

end StackGlue.Poll
