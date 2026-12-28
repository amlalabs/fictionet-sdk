import TcpLayer.Lemmas.Flight.Table
import TcpLayer.Effect.Flight.CancelRetry

/-! # Where the groups come from after a resend

`Flight::repaired` and `Flight::retransmitted` replace the packet boundaries
across a resent range `[start, finish)`. `CutOrigin` says where each group of
the new table comes from: an old group kept or cut at one of its packet
boundaries, a piece of one old packet beside the resent range, or the resent
range itself. `OnceKept` says which groups still have a send time. `RepairedCut`
adds where `Flight::repaired` leaves the pending mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- A piece `[ps, pe)` with packet length `pl` cut out of `table` beside the
resent range: an old group whole or cut at a packet boundary, or a piece of
one old packet. -/
def PartOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (table : flight.Flight E) (start finish ps pe pl : Nat) :
    Prop :=
  (∃ k, k < table.len.val ∧
    (flightGroupAt law table k).1 ≤ ps ∧ pe ≤ (flightGroupAt law table k).2.1 ∧
    pl = (flightGroupAt law table k).2.2 ∧
    (flightGroupAt law table k).2.2 ∣ ((flightGroupAt law table k).2.1 - pe) ∧
    (pe ≤ start ∨ finish ≤ ps)) ∨
  (∃ k a b, k < table.len.val ∧
    (flightGroupAt law table k).1 ≤ a ∧ a ≤ ps ∧ pe ≤ b ∧ b ≤ (flightGroupAt law table k).2.1 ∧
    b - a = (flightGroupAt law table k).2.2 ∧
    (flightGroupAt law table k).2.2 ∣ ((flightGroupAt law table k).2.1 - b) ∧
    pl ≤ (flightGroupAt law table k).2.2 ∧
    ((pe = b ∧ finish ≤ ps) ∨ (pe ≤ start ∧ start < b)))

/-- The origin of every group of `after`, once `[start, finish)` was resent
out of `before`. -/
def CutOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (start finish : Nat) :
    Prop :=
  ∀ i, i < after.len.val →
    -- An old group, whole or cut at a packet boundary, clear of the range.
    (∃ k, k < before.len.val ∧
      (flightGroupAt law before k).1 ≤ (flightGroupAt law after i).1 ∧
      (flightGroupAt law after i).2.1 ≤ (flightGroupAt law before k).2.1 ∧
      (flightGroupAt law after i).2.2 = (flightGroupAt law before k).2.2 ∧
      (flightGroupAt law before k).2.2 ∣
        ((flightGroupAt law before k).2.1 - (flightGroupAt law after i).2.1) ∧
      ((flightGroupAt law after i).2.1 ≤ start ∨ finish ≤ (flightGroupAt law after i).1)) ∨
    -- A piece of the old packet `[a, b)`: its rest after the range, or its
    -- start before the range.
    (∃ k a b, k < before.len.val ∧
      (flightGroupAt law before k).1 ≤ a ∧ a ≤ (flightGroupAt law after i).1 ∧
      (flightGroupAt law after i).2.1 ≤ b ∧ b ≤ (flightGroupAt law before k).2.1 ∧
      b - a = (flightGroupAt law before k).2.2 ∧
      (flightGroupAt law before k).2.2 ∣ ((flightGroupAt law before k).2.1 - b) ∧
      (flightGroupAt law after i).2.2 ≤ (flightGroupAt law before k).2.2 ∧
      (((flightGroupAt law after i).2.1 = b ∧ finish ≤ (flightGroupAt law after i).1) ∨
        ((flightGroupAt law after i).2.1 ≤ start ∧ start < b))) ∨
    -- The resent range.
    (start ≤ (flightGroupAt law after i).1 ∧ (flightGroupAt law after i).2.1 ≤ finish ∧
      (flightGroupAt law after i).2.2 ≤ finish - start)

/-- A group `g` with a send time, cut out of `table` beside the resent range: an old group with
that time, whole or cut at packet boundaries. -/
def OncePart {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (table : flight.Flight E) (start finish : Nat)
    (g : flight.PacketRun) : Prop :=
  g.sent_at ≠ flight.RESENT →
    ∃ old ∈ flightGroups law table, g.sent_at = old.sent_at ∧ g.packet_len = old.packet_len ∧
      old.start.val ≤ g.start.val ∧ g.end.val ≤ old.end.val ∧
      old.packet_len.val ∣ g.start.val - old.start.val ∧
      (g.end.val ≤ start ∨ finish ≤ g.start.val)

/-- Once `[start, finish)` was resent out of `before`, only packets clear of the range have a
send time in `after`, and it is their old one. -/
def OnceKept {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (start finish : Nat) :
    Prop :=
  ∀ g ∈ flightGroups law after, OncePart law before start finish g

/-- After replacing a packet, bytes in the sent range have a fresh recorded
length. The remaining groups refer to earlier packets on either side. -/
def PacketReplacementOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (start finish : Nat) : Prop :=
  ∀ i pos, i < after.len.val →
    let group := flightGroupAt law after i
    group.1 ≤ pos → pos < group.2.1 →
      (start ≤ pos ∧ pos < finish ∧ group.2.2 ≤ finish - start) ∨
      ((pos < start ∨ finish ≤ pos) ∧ ∃ old, old < before.len.val ∧
        let prior := flightGroupAt law before old
        prior.1 ≤ pos ∧ pos < prior.2.1 ∧ group.2.2 ≤ prior.2.2)

/-- The origin of the groups, read position by position. -/
theorem CutOrigin.packetOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E} {start finish : Nat}
    (cut : CutOrigin law before after start finish) :
    PacketReplacementOrigin law before after start finish := by
  intro i pos present
  dsimp only
  intro low high
  rcases cut i present with ⟨k, old, _, _, len, _, _⟩ |
    ⟨k, a, b, old, _, _, _, _, _, _, len, _⟩ | ⟨_, _, len⟩
  · exact Or.inr ⟨by omega, k, old, by omega, by omega, len.le⟩
  · exact Or.inr ⟨by omega, k, old, by omega, by omega, len⟩
  · exact Or.inl ⟨by omega, by omega, len⟩

/-- The table after `Flight::repaired` resent `[start, finish)` out of one
stored packet: the origin of its groups, and the pending mark, which is
cleared or at the end `b` of that packet `[a, b)` of the old group `k`. -/
structure RepairedCut {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (start finish : Nat) :
    Prop where
  groups : CutOrigin law before after start finish
  once : OnceKept law before after start finish
  mark : after.pending_packet_end = 0#u64 ∨
    ∃ k a b, k < before.len.val ∧ after.pending_packet_end.val = b ∧ finish < b ∧
      (flightGroupAt law before k).1 ≤ a ∧ a ≤ start ∧ b ≤ (flightGroupAt law before k).2.1 ∧
      b - a = (flightGroupAt law before k).2.2 ∧
      (flightGroupAt law before k).2.2 ∣ ((flightGroupAt law before k).2.1 - b)
  running : after.retry_end = before.retry_end ∨
    (after.retry_end = 0#u64 ∧ after.pending_packet_end = 0#u64)

/-- The table after `Flight::retransmitted` resent `[start, finish)`: the
origin of its groups, and the pending mark, kept unless the range covers it. -/
structure RetransmittedCut {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (start finish : Nat) :
    Prop where
  groups : CutOrigin law before after start finish
  once : OnceKept law before after start finish
  mark : after.pending_packet_end = 0#u64 ∨
    (after.pending_packet_end = before.pending_packet_end ∧
      ¬ (start < before.pending_packet_end.val ∧ before.pending_packet_end.val ≤ finish))
  running : after.retry_end = before.retry_end ∨
    (after.retry_end = 0#u64 ∧ after.pending_packet_end = 0#u64)

section Parts

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}
  {law : PoolProofs.Lawful eR eM} {table before after : flight.Flight E}
  {start finish ps pe pl gs ge gl a b k i : Nat}

/-- A group kept whole. -/
theorem OncePart.of_resent {g : flight.PacketRun} (resent : g.sent_at = flight.RESENT) :
    OncePart law table start finish g :=
  fun once => (once resent).elim

theorem OncePart.whole {g : flight.PacketRun} (member : g ∈ flightGroups law table)
    (clear : g.end.val ≤ start ∨ finish ≤ g.start.val) : OncePart law table start finish g :=
  fun _ => ⟨g, member, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
    by rw [Nat.sub_self]; exact Nat.dvd_zero _, clear⟩

theorem PartOrigin.whole (present : k < table.len.val)
    (lo : (flightGroupAt law table k).1 ≤ ps) (hi : pe = (flightGroupAt law table k).2.1)
    (len : pl = (flightGroupAt law table k).2.2) (side : pe ≤ start ∨ finish ≤ ps) :
    PartOrigin law table start finish ps pe pl := by
  have none : (flightGroupAt law table k).2.1 - pe = 0 := by omega
  exact Or.inl ⟨k, present, lo, by omega, len, by rw [none]; exact Nat.dvd_zero _, side⟩

/-- The packets of group `k` before its packet `[a, b)`. -/
theorem PartOrigin.head (present : k < table.len.val)
    (same : (gs, ge, gl) = flightGroupAt law table k)
    (ab : a < b) (be : b ≤ ge) (width : b - a = gl) (boundary : gl ∣ ge - b)
    (aS : a ≤ start) : PartOrigin law table start finish gs a gl := by
  have e1 : (flightGroupAt law table k).1 = gs := by rw [← same]
  have e2 : (flightGroupAt law table k).2.1 = ge := by rw [← same]
  have e3 : (flightGroupAt law table k).2.2 = gl := by rw [← same]
  refine Or.inl ⟨k, present, by omega, by omega, by omega, ?_, Or.inl aS⟩
  have split : (flightGroupAt law table k).2.1 - a = (ge - b) + gl := by omega
  rw [split, e3]
  exact Nat.dvd_add boundary (Nat.dvd_refl _)

/-- The packets of group `k` after its packet ending at `b`. -/
theorem PartOrigin.tail (present : k < table.len.val)
    (same : (gs, ge, gl) = flightGroupAt law table k)
    (gb : gs ≤ b) (fb : finish ≤ b) :
    PartOrigin law table start finish b ge gl := by
  have e1 : (flightGroupAt law table k).1 = gs := by rw [← same]
  have e2 : (flightGroupAt law table k).2.1 = ge := by rw [← same]
  have e3 : (flightGroupAt law table k).2.2 = gl := by rw [← same]
  have none : (flightGroupAt law table k).2.1 - ge = 0 := by omega
  exact Or.inl ⟨k, present, by omega, by omega, by omega, by rw [none]; exact Nat.dvd_zero _,
    Or.inr fb⟩

/-- The start `[ps, start)` of the packet `[a, b)` of group `k`. -/
theorem PartOrigin.front (present : k < table.len.val)
    (same : (gs, ge, gl) = flightGroupAt law table k)
    (ga : gs ≤ a) (be : b ≤ ge) (width : b - a = gl) (boundary : gl ∣ ge - b)
    (lo : a ≤ ps) (hi : start < b) (len : pl ≤ start - ps) :
    PartOrigin law table start finish ps start pl := by
  have e1 : (flightGroupAt law table k).1 = gs := by rw [← same]
  have e2 : (flightGroupAt law table k).2.1 = ge := by rw [← same]
  have e3 : (flightGroupAt law table k).2.2 = gl := by rw [← same]
  exact Or.inr ⟨k, a, b, present, by omega, lo, by omega, by omega, by omega,
    by rw [e3, e2]; exact boundary, by omega, Or.inr ⟨Nat.le_refl _, hi⟩⟩

/-- The rest `[ps, b)` of the packet `[a, b)` of group `k`. -/
theorem PartOrigin.rest (present : k < table.len.val)
    (same : (gs, ge, gl) = flightGroupAt law table k)
    (ga : gs ≤ a) (be : b ≤ ge) (width : b - a = gl) (boundary : gl ∣ ge - b)
    (lo : a ≤ ps) (past : finish ≤ ps) (len : pl ≤ b - ps) :
    PartOrigin law table start finish ps b pl := by
  have e1 : (flightGroupAt law table k).1 = gs := by rw [← same]
  have e2 : (flightGroupAt law table k).2.1 = ge := by rw [← same]
  have e3 : (flightGroupAt law table k).2.2 = gl := by rw [← same]
  exact Or.inr ⟨k, a, b, present, by omega, lo, Nat.le_refl _, by omega, by omega,
    by rw [e3, e2]; exact boundary, by omega, Or.inl ⟨rfl, past⟩⟩

/-- A stored group made from a piece, against the table the piece's table came from. -/
theorem PartOrigin.cut (origin : PartOrigin law table start finish ps pe pl)
    (tables : ∀ k, k < table.len.val → ∃ k', k' < before.len.val ∧
      flightGroupAt law table k = flightGroupAt law before k')
    (lo : ps ≤ (flightGroupAt law after i).1) (hi : (flightGroupAt law after i).2.1 = pe)
    (len : (flightGroupAt law after i).2.2 = pl) :
    PartOrigin law before start finish (flightGroupAt law after i).1
      (flightGroupAt law after i).2.1 (flightGroupAt law after i).2.2 := by
  rcases origin with ⟨k, present, a1, a2, a3, a4, a5⟩ |
    ⟨k, a, b, present, b1, b2, b3, b4, b5, b6, b7, b8⟩
  · obtain ⟨k', old, group⟩ := tables k present
    rw [group] at a1 a2 a3 a4
    exact Or.inl ⟨k', old, by omega, by omega, by omega, by rw [hi]; exact a4, by omega⟩
  · obtain ⟨k', old, group⟩ := tables k present
    rw [group] at b1 b4 b5 b6 b7
    exact Or.inr ⟨k', a, b, old, b1, by omega, by omega, b4, b5, b6, by omega, by omega⟩

/-- A piece starts at or past the start of the old group it lies in, so past
any bound every old group starts past. -/
theorem PartOrigin.start_past {iss : Nat} (origin : PartOrigin law table start finish ps pe pl)
    (past : ∀ k, k < table.len.val → iss < (flightGroupAt law table k).1) : iss < ps := by
  rcases origin with ⟨k, present, lo, _⟩ | ⟨k, a, b, present, lo, aps, _⟩
  · exact Nat.lt_of_lt_of_le (past k present) lo
  · have := past k present
    omega

/-- `CutOrigin` from the origin of each group as a piece or as the resent range. -/
theorem CutOrigin.of_parts
    (groups : ∀ i, i < after.len.val →
      PartOrigin law before start finish (flightGroupAt law after i).1
        (flightGroupAt law after i).2.1 (flightGroupAt law after i).2.2 ∨
      (start ≤ (flightGroupAt law after i).1 ∧ (flightGroupAt law after i).2.1 ≤ finish ∧
        (flightGroupAt law after i).2.2 ≤ finish - start)) :
    CutOrigin law before after start finish := by
  intro i present
  rcases groups i present with (kept | piece) | sent
  · exact Or.inl kept
  · exact Or.inr (Or.inl piece)
  · exact Or.inr (Or.inr sent)

end Parts

/-- Cancelling the retry keeps the groups and clears the mark. -/
theorem RepairedCut.cancelled {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E} {start finish : Nat}
    (cut : RepairedCut law before after start finish) :
    RepairedCut law before (TcpEffect.flightCancelled after) start finish :=
  ⟨cut.groups, cut.once, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩

end TcpLayerFlight
