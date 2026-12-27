import TcpLayer.Effect.Flight.InitializeCapacity
import Library
import FictionetLayerTcp.Groups.flight_Flight_append_group
import FictionetLayerTcp.Groups.flight_Flight_discard_acked_groups_loop
import FictionetLayerTcp.Groups.flight_PacketRun_pack
import FictionetLayerTcp.Groups.flight_index

/-! # `Flight::append_group`, the one place proofs read it

Appends a new packet group `(start, end, packet_len)`: lazily initializes
`capacity`, discards acknowledged groups, spills the previous `tail` into
`arena` when non-empty, and sets `tail` and `len + 1` (or returns unchanged
when full).

`flight_append_group_effect` states a run as `AppendGroupRun`. This is the
only file that unfolds `flight.Flight.append_group`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::append_group` answers. -/
inductive AppendGroupRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» packet_len una : U64) : flight.Flight E → Prop
  /-- Table is full (`len = capacity`): returns `self2` unchanged. -/
  | full {self1 self2 : flight.Flight E}
      (cap_step : EnsureCapacity eR eM self self1)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (is_full : self2.len = self2.capacity) :
      AppendGroupRun eR eM self start «end» packet_len una self2
  /-- Table was empty (`len = 0`): writes `tail` directly without touching `arena`. -/
  | into_empty {self1 self2 : flight.Flight E} {len1 : Usize}
      (cap_step : EnsureCapacity eR eM self self1)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (not_full : self2.len ≠ self2.capacity)
      (is_empty : self2.len = 0#usize)
      (add_ok : self2.len + 1#usize = ok len1) :
      AppendGroupRun eR eM self start «end» packet_len una
        { self2 with len := len1, tail := { start, «end», packet_len } }
  /-- Non-empty with no arena: advances `len` and updates `tail`. -/
  | no_arena {self1 self2 : flight.Flight E} {len1 : Usize}
      (cap_step : EnsureCapacity eR eM self self1)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (not_full : self2.len ≠ self2.capacity)
      (non_empty : self2.len ≠ 0#usize)
      (is_none : self2.arena = none)
      (add_ok : self2.len + 1#usize = ok len1) :
      AppendGroupRun eR eM self start «end» packet_len una
        { self2 with arena := none, len := len1, tail := { start, «end», packet_len } }
  /-- Non-empty with arena: packs previous `tail` into `arena` and stores the new `tail`. -/
  | spilled {self1 self2 : flight.Flight E} {arena : E}
      {s s1 : Slice assemble.Run} {as_mut_back : Slice assemble.Run → E}
      {packed : assemble.Run} {prev_off idx len1 : Usize}
      (cap_step : EnsureCapacity eR eM self self1)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (not_full : self2.len ≠ self2.capacity)
      (non_empty : self2.len ≠ 0#usize)
      (is_some : self2.arena = some arena)
      (pack_ok : flight.PacketRun.pack self2.tail una = ok packed)
      (as_mut_ok : eM.as_mut arena = ok (s, as_mut_back))
      (sub_ok : self2.len - 1#usize = ok prev_off)
      (idx_ok : flight.index self2.head self2.capacity prev_off = ok idx)
      (update_ok : Slice.update s idx packed = ok s1)
      (add_ok : self2.len + 1#usize = ok len1) :
      AppendGroupRun eR eM self start «end» packet_len una
        { self2 with
          arena := some (as_mut_back s1), len := len1,
          tail := { start := start, «end» := «end», packet_len := packet_len } }

/-- The effect lemma of `Flight::append_group`, the only proof that unfolds it. -/
theorem flight_append_group_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» packet_len una : U64) (out : flight.Flight E) :
    flight.Flight.append_group eR eM self start «end» packet_len una = ok out ↔
      AppendGroupRun eR eM self start «end» packet_len una out := by
  constructor
  · intro h
    unfold flight.Flight.append_group at h
    obtain ⟨self1, hcap, h⟩ := Library.bind_ok_inv h
    have hcapStep : EnsureCapacity eR eM self self1 := by
      by_cases hm : self.capacity = core.num.Usize.MAX
      · simp only [hm, ↓reduceIte] at hcap
        exact .init hm hcap
      · simp only [hm, ↓reduceIte] at hcap
        cases Library.ok_inj hcap
        exact .ready hm
    obtain ⟨self2, hdisc, h⟩ := Library.bind_ok_inv h
    by_cases hfull : self2.len = self2.capacity
    · simp only [hfull, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .full hcapStep hdisc hfull
    · simp only [hfull, ↓reduceIte] at h
      obtain ⟨o, ho, h⟩ := Library.bind_ok_inv h
      obtain ⟨len1, hadd, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      by_cases hempty : self2.len = 0#usize
      · simp only [hempty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ho
        cases Library.ok_inj ho
        exact .into_empty hcapStep hdisc hfull hempty hadd
      · have hne : (self2.len != 0#usize) = true := bne_iff_ne.mpr hempty
        simp only [hne, ↓reduceIte] at ho
        cases ha : self2.arena with
        | none =>
          simp only [ha] at ho
          cases Library.ok_inj ho
          exact .no_arena hcapStep hdisc hfull hempty ha hadd
        | some arena =>
          simp only [ha] at ho
          obtain ⟨packed, hpack, ho⟩ := Library.bind_ok_inv ho
          obtain ⟨⟨s, back⟩, hmut, ho⟩ := Library.bind_ok_inv ho
          obtain ⟨poff, hsub, ho⟩ := Library.bind_ok_inv ho
          obtain ⟨idx, hidx, ho⟩ := Library.bind_ok_inv ho
          obtain ⟨s1, hupd, ho⟩ := Library.bind_ok_inv ho
          cases Library.ok_inj ho
          exact .spilled hcapStep hdisc hfull hempty ha hpack hmut hsub hidx hupd hadd
  · intro run
    unfold flight.Flight.append_group
    have evalCap : ∀ {self1}, EnsureCapacity eR eM self self1 →
        (if self.capacity = core.num.Usize.MAX then
          flight.Flight.initialize_capacity eR eM self else ok self) = ok self1 := by
      intro _ hc
      match hc with
      | .init (is_max := hm) (init_ok := hi) => simp only [hm, ↓reduceIte, hi]
      | .ready (not_max := hm) => simp only [hm, ↓reduceIte]
    match run with
    | .full (cap_step := hc) (discard_ok := hd) (is_full := hf) =>
      rw [evalCap hc, bind_ok, hd, bind_ok]
      simp only [hf, ↓reduceIte]
    | .into_empty (cap_step := hc) (discard_ok := hd) (not_full := hf)
        (is_empty := he) (add_ok := ha) =>
      rw [evalCap hc, bind_ok, hd, bind_ok, ite_eq_right hf, he, bne_self_eq_false,
        ite_eq_right Bool.false_ne_true, bind_ok]
      rw [← he, ha, bind_ok]
    | .no_arena (self2 := self2) (cap_step := hc) (discard_ok := hd) (not_full := hf)
        (non_empty := he) (is_none := hn) (add_ok := ha) =>
      have hne : (self2.len != 0#usize) = true := bne_iff_ne.mpr he
      rw [evalCap hc, bind_ok, hd, bind_ok]
      simp only [hf, ↓reduceIte, hne, hn, bind_ok, ha]
    | .spilled (self2 := self2) (cap_step := hc) (discard_ok := hd) (not_full := hf)
        (non_empty := he) (is_some := hs) (pack_ok := hp) (as_mut_ok := hm)
        (sub_ok := hsub) (idx_ok := hidx) (update_ok := hupd) (add_ok := ha) =>
      have hne : (self2.len != 0#usize) = true := bne_iff_ne.mpr he
      rw [evalCap hc, bind_ok, hd, bind_ok]
      simp only [hf, ↓reduceIte, hne, hs, hp, bind_ok, hm, uncurry_apply_pair, hsub, hidx, hupd, ha]

end TcpEffect
