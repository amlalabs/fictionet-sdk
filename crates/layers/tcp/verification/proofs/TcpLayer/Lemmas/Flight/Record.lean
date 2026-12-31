import TcpLayer.Lemmas.Flight.Mutate
import TcpLayer.Lemmas.Flight.DropSmall
import TcpLayer.Effect.Flight.AppendGroup
import TcpLayer.Effect.Flight.Record

/-! # `Flight::append_group` and `Flight::record`

A packet sent joins the last group, is a group of its own, or finds no place. A full table
may drop groups of small packets for it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {iss una maxBound textBound : Nat}

/-- The numbers of a group. -/
abbrev runNat (g : flight.PacketRun) : Nat × Nat × Nat := (g.start.val, g.end.val, g.packet_len.val)

/-- What a table holds once `packet` is recorded: groups it had, the last of them with `packet`
joined to it, and `packet`. The path retry is the same. -/
structure FlightRecordPost (lw : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (packet : flight.PacketRun) : Prop where
  retry_at_eq : after.retry_at = before.retry_at
  retry_end_eq : after.retry_end = before.retry_end
  pending_end_eq : after.pending_packet_end = before.pending_packet_end
  origin : ∀ g ∈ flightGroups lw after, g ∈ flightGroups lw before ∨
    (∃ prior ∈ flightGroups lw before, prior.end = packet.start ∧
      prior.packet_len = packet.packet_len ∧ prior.sent_at = packet.sent_at ∧
      g = { prior with «end» := packet.end }) ∨
    g = packet

/-- The origin of a group by its place. -/
theorem FlightRecordPost.group_origin {before after : flight.Flight E} {packet : flight.PacketRun}
    (post : FlightRecordPost lw before after packet) (i : Nat) (hi : i < after.len.val) :
    let group := flightGroupAt lw after i
    (∃ k, k < before.len.val ∧ group = flightGroupAt lw before k) ∨
    (∃ k, k < before.len.val ∧
      let prior := flightGroupAt lw before k
      group.1 = prior.1 ∧ prior.2.1 = packet.start.val ∧ group.2.1 = packet.end.val ∧
        group.2.2 = prior.2.2 ∧ group.2.2 = packet.packet_len.val) ∨
    group = runNat packet := by
  rcases post.origin _ (mem_flightGroups.mpr ⟨i, hi, rfl⟩) with old | ⟨g, old, start, len, _, new⟩ | new
  · obtain ⟨k, hk, same⟩ := mem_flightGroups.mp old
    exact Or.inl ⟨k, hk, by simp only [flightGroupAt, same]⟩
  · obtain ⟨k, hk, rfl⟩ := mem_flightGroups.mp old
    exact Or.inr (Or.inl ⟨k, hk, by simp only [flightGroupAt, new, start, len, and_self]⟩)
  · exact Or.inr (Or.inr (by simp only [flightGroupAt, new]))

/-- A table with room and some of the groups of `f`, in order. -/
private structure SomeOf (lw : PoolProofs.Lawful eR eM) (f f' : flight.Flight E) : Prop where
  cap : FlightCapWf lw f'
  groups : (flightGroups lw f').Sublist (flightGroups lw f)
  empty_tail : f'.len.val = f'.capacity.val → f'.len.val = 0 → f'.tail.packet_len.val = 0
  half : ∀ a, f'.arena = some a → f'.capacity.val = (lw.view a).length / 2
  retry_at : f'.retry_at = f.retry_at
  retry_end : f'.retry_end = f.retry_end
  pending : f'.pending_packet_end = f.pending_packet_end
  fin_storage : f'.fin_packet_len ≠ 0#u64 ∨ f'.retry_fin = true → FlightStoresFin lw f'

/-- `append_group` makes room, or leaves the table as it is. -/
private theorem make_room {f g : flight.Flight E} (some_ : SomeOf lw f g) (packet : flight.PacketRun)
    (small : U64) : ∃ g', MakeRoom eR eM g packet small g' ∧ SomeOf lw f g' := by
  cases makes : makesRoom g packet small with
  | false => exact ⟨g, .keep makes, some_⟩
  | true =>
    have full := makes
    simp only [makesRoom, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at full
    have some_place : 0 < g.capacity.val :=
      Nat.pos_of_ne_zero fun zero => full.1.2 (UScalar.eq_of_val_eq zero)
    have same : g.len.val = g.capacity.val := congrArg UScalar.val full.1.1
    obtain ⟨a, is_some, half, _, hhead, fits⟩ := some_.cap.arena_of_pos (by omega)
    obtain ⟨before, len, a', tail, hdrop, size, less, kept⟩ :=
      flight_drop_small_total (eR := eR) (eM := eM) is_some half hhead (by omega) fits
        1#usize g.len g.len small (Nat.le_refl _)
    exact ⟨_, .drop makes hdrop, .of_room rfl (by rw [size]; exact half) hhead (by dsimp only; omega),
      (kept.sublist (Nat.le_refl _)).trans some_.groups,
      fun full' zero => by dsimp only at full' zero; omega,
      fun _ h => by obtain rfl := Option.some.inj h; rw [size]; exact half,
      some_.retry_at, some_.retry_end, some_.pending, fun _ => by
        change 1 < (lw.view a').length; omega⟩

/-- `append_group` up to the place it looks for: capacity, acknowledged groups, small groups. -/
private theorem append_room {f : flight.Flight E} (hwf : FlightWf lw f iss una maxBound textBound)
    (packet : flight.PacketRun) (una_ : U64) :
    ∃ f1 f2 f3 f4 : flight.Flight E, EnsureCapacity eR eM f f1 ∧
      flight.Flight.discard_acked_groups eR eM f1 una_ = ok f2 ∧
      MakeRoom eR eM f2 packet 16#u64 f3 ∧ MakeRoom eR eM f3 packet 500#u64 f4 ∧
      SomeOf lw f f4 := by
  obtain ⟨f1, hcap, wf1, len1, _, _, _, at1, end1, pend1, groups1, half1⟩ :=
    flight_ensure_capacity_total hwf
  obtain ⟨f2, hdiscard, wf2, cap2, arena2, at2, end2, pend2, less2, groups2⟩ :=
    flight_discard_acked_groups_total wf1 una_
  have half2 : ∀ a, f2.arena = some a → f2.capacity.val = (lw.view a).length / 2 := by
    rw [cap2, arena2]; exact half1
  have part2 : (flightGroups lw f2).Sublist (flightGroups lw f) := by
    have : flightGroups lw f2 = (flightGroups lw f).drop (f1.len.val - f2.len.val) := by
      apply List.ext_getElem (by simp only [List.length_drop, flightGroups_length, ← len1]; omega)
      intro i h1 h2
      have hi : i < f2.len.val := by simpa using h1
      simp only [flightGroups, List.getElem_map, List.getElem_range, List.getElem_drop,
        groups2 i hi]
      exact groups1 _ (by omega)
    exact this ▸ List.drop_sublist _ _
  obtain ⟨f3, room, some3⟩ := make_room (eR := eR) (eM := eM) ⟨wf2.cap, part2,
    fun _ => wf2.empty_tail, half2, at2.trans at1, end2.trans end1, pend2.trans pend1,
    wf2.fin_storage⟩ packet 16#u64
  obtain ⟨f4, more, some4⟩ := make_room (eR := eR) (eM := eM) some3 packet 500#u64
  exact ⟨f1, f2, f3, f4, hcap, hdiscard, room, more, some4⟩

/-- `tail` stored in the arena and `packet` put behind it. -/
theorem spill_append {f : flight.Flight E} (cap : FlightCapWf lw f)
    (half : ∀ a, f.arena = some a → f.capacity.val = (lw.view a).length / 2)
    (not_full : f.len.val < f.capacity.val) (packet : flight.PacketRun) {len : Usize}
    (vlen : len.val = f.len.val + 1) :
    ∃ arena : E, SpillTail eM f (some arena) ∧
      f.capacity.val = (lw.view arena).length / 2 ∧ f.head.val < f.capacity.val ∧
      flightGroups lw { f with arena := some arena, len, tail := packet } =
        flightGroups lw f ++ [packet] := by
  have hc := cap.cap_ok
  cases is_some : f.arena with
  | none => rw [is_some] at hc; omega
  | some a =>
    have half' := half a is_some
    rw [is_some] at hc
    have hhead : f.head.val < f.capacity.val := by
      rcases hc with ⟨_, zero, _⟩ | ⟨_, _, pos⟩
      · omega
      · exact (pos (by omega)).1
    by_cases none : f.len = 0#usize
    · have zero : f.len.val = 0 := by rw [none]; rfl
      refine ⟨a, is_some ▸ .empty none, half', hhead, ?_⟩
      have one : len.val = 1 := by omega
      simp [flightGroups, flightRunAt, zero, one]
    · have pos : 0 < f.len.val :=
        Nat.pos_of_ne_zero fun zero => none (UScalar.eq_of_val_eq zero)
      obtain ⟨back, hmut, hback⟩ := lw.as_mut a
      obtain ⟨lastOff, hsub, vsub⟩ := Library.sub_ok f.len 1#usize (by simp; omega)
      have vsub' : lastOff.val = f.len.val - 1 := by simpa using vsub
      obtain ⟨last, runs, hlast, hstore, size, ring⟩ := ring_store (runs := lw.view a)
        (offset := lastOff) f.tail hhead (by omega) (by omega)
      have view := hback runs size
      refine ⟨back runs, .stored none is_some hsub hlast hmut hstore, by rw [view, size]; exact half',
        hhead, ?_⟩
      rw [flightGroups_spilled is_some (by omega),
        flightGroups_spilled (arena := back runs) rfl (by dsimp only; omega)]
      dsimp only
      rw [view, ring, vsub', vlen, Nat.add_sub_cancel,
        List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self,
        List.take_set_of_le (Nat.le_refl _)]

theorem flight_append_group_total {f : flight.Flight E}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (packet : flight.PacketRun) (una_ : U64)
    (hpacket : PacketGroupWf (runNat packet) maxBound textBound)
    (hafter : ∀ g ∈ flightGroups lw f, g.end.val ≤ packet.start.val)
    (hiss : iss < packet.start.val) :
    ∃ f' : flight.Flight E, flight.Flight.append_group eR eM f packet una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧ FlightRecordPost lw f f' packet := by
  obtain ⟨f1, f2, _, f3, hcap, hdiscard, room, more, some3⟩ := append_room hwf packet una_
  by_cases full : f3.len = f3.capacity
  · exact ⟨f3, (flight_append_group_effect eR eM f packet una_ f3).mpr
        (.full hcap hdiscard room more full),
      .of_groups some3.cap (some3.empty_tail (congrArg UScalar.val full))
        (fun _ h => hwf.each (some3.groups.subset h)) (hwf.ordered.sublist some3.groups)
        (some3.retry_end ▸ hwf.retry_end_le) (some3.retry_end ▸ hwf.retry_after_syn)
        some3.fin_storage,
      some3.retry_at, some3.retry_end, some3.pending, fun _ h => Or.inl (some3.groups.subset h)⟩
  · have le := some3.cap.len_le_cap
    have lt : f3.len.val < f3.capacity.val :=
      Nat.lt_of_le_of_ne le fun same => full (UScalar.eq_of_val_eq same)
    have bound := usize_le_max f3.capacity
    obtain ⟨len, hlen, vlen⟩ := Library.usize_add_ok f3.len 1#usize (by simp; omega)
    obtain ⟨arena, spill, half, hhead, groups⟩ :=
      spill_append some3.cap some3.half lt packet (by simpa using vlen)
    refine ⟨_, (flight_append_group_effect eR eM f packet una_ _).mpr
        (.added hcap hdiscard room more full spill hlen),
      .of_groups (.of_room rfl half hhead (by dsimp only; simp at vlen; omega))
        (fun zero => by dsimp only at zero; simp at vlen; omega) (fun g h => ?_) ?_
        (some3.retry_end ▸ hwf.retry_end_le) (some3.retry_end ▸ hwf.retry_after_syn)
        (fun _ => by change 1 < (lw.view arena).length; omega),
      some3.retry_at, some3.retry_end, some3.pending, fun g h => ?_⟩
    · rw [groups, List.mem_append, List.mem_singleton] at h
      rcases h with old | rfl
      · exact hwf.each (some3.groups.subset old)
      · exact ⟨hpacket, hiss⟩
    · rw [groups]
      exact List.pairwise_append.mpr ⟨hwf.ordered.sublist some3.groups, List.pairwise_singleton _ _,
        fun g old _ new => List.mem_singleton.mp new ▸ hafter g (some3.groups.subset old)⟩
    · rw [groups, List.mem_append, List.mem_singleton] at h
      exact h.imp (fun old => some3.groups.subset old) Or.inr

/-- The packet joined to the last group. -/
private theorem extend_groups {f : flight.Flight E} (pos : 0 < f.len.val) («end» : U64) :
    ∃ front, flightGroups lw f = front ++ [f.tail] ∧
      flightGroups lw { f with tail := { f.tail with «end» } } =
        front ++ [{ f.tail with «end» }] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt pos
  have size : f.len.val = n + 1 := by omega
  refine ⟨(List.range n).map (flightRunAt lw f), ?_, ?_⟩
  · simp [flightGroups, size, List.range_succ, flightRunAt]
  · simp only [flightGroups, size, List.range_succ, List.map_append, List.map_singleton,
      flightRunAt, ↓reduceIte, List.append_cancel_right_eq]
    exact List.map_congr_left fun i hi => by
      have : ¬ i + 1 = n + 1 := by have := List.mem_range.mp hi; omega
      simp only [flightRunAt, size, this, ↓reduceIte]

theorem flight_record_total {f : flight.Flight E} {oldMax oldText : Nat}
    (hwf : FlightWf lw f iss una oldMax oldText)
    (hmax_le : oldMax ≤ maxBound) (htext_le : oldText ≤ textBound)
    (start «end» una_ sentAt : U64)
    (hafter : ∀ g ∈ flightGroups lw f, g.end.val ≤ start.val)
    (some_text : start.val < «end».val) (hend_le_max : «end».val ≤ maxBound)
    (hend_le_text : «end».val ≤ textBound) (hlen_le : «end».val - start.val ≤ 1073741826)
    (hiss : iss < start.val) :
    ∃ (len : U64) (f' : flight.Flight E), len.val = «end».val - start.val ∧
      flight.Flight.record eR eM f start «end» una_ sentAt = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      FlightRecordPost lw f f' { start, «end», packet_len := len, sent_at := sentAt } := by
  have wf := hwf.mono hmax_le htext_le id
  obtain ⟨len, hlen, vlen⟩ := Library.sub_ok «end» start (by omega)
  refine ⟨len, ?_⟩
  by_cases joins : f.tail.end = start ∧ f.tail.packet_len = len ∧ f.tail.sent_at = sentAt
  · obtain ⟨adjacent, same_len, same_time⟩ := joins
    have pos : 0 < f.len.val := by
      by_contra none
      have := wf.empty_tail (by omega)
      rw [same_len] at this; omega
    obtain ⟨front, old, new⟩ := extend_groups (lw := lw) pos «end»
    have last : f.tail ∈ flightGroups lw f := by rw [old]; simp
    obtain ⟨⟨_, _, tail_lt, tail_div, _, _⟩, tail_iss⟩ := wf.each last
    have ordered := old ▸ wf.ordered
    have startLt : f.tail.start.val < start.val := adjacent ▸ tail_lt
    refine ⟨_, vlen, (flight_record_effect eR eM f start «end» una_ sentAt _).mpr
      (.extend hlen adjacent same_len same_time), .of_groups ⟨wf.cap.cap_ok⟩
        (fun zero => by dsimp only at zero; omega) (fun g h => ?_) ?_ wf.retry_end_le
        wf.retry_after_syn wf.fin_storage, rfl, rfl, rfl, fun g h => ?_⟩
    · rw [new, List.mem_append, List.mem_singleton] at h
      rcases h with old' | rfl
      · exact wf.each (by rw [old]; exact List.mem_append_left _ old')
      · refine ⟨⟨by dsimp only; rw [same_len]; omega, by dsimp only; rw [same_len]; omega,
          by dsimp only; omega, ?_, hend_le_max, hend_le_text⟩, tail_iss⟩
        dsimp only at tail_div ⊢
        rw [same_len] at tail_div ⊢
        rw [show «end».val - f.tail.start.val =
          (f.tail.end.val - f.tail.start.val) + («end».val - start.val) by rw [adjacent]; omega]
        exact Nat.dvd_add tail_div (vlen ▸ Nat.dvd_refl _)
    · rw [new]
      rw [List.pairwise_append] at ordered ⊢
      exact ⟨ordered.1, List.pairwise_singleton _ _, fun g hg _ h => by
        rw [List.mem_singleton.mp h]; exact ordered.2.2 g hg f.tail (List.mem_singleton.mpr rfl)⟩
    · rw [new, List.mem_append, List.mem_singleton] at h
      rcases h with old' | rfl
      · exact Or.inl (by rw [old]; exact List.mem_append_left _ old')
      · exact Or.inr (Or.inl ⟨f.tail, last, adjacent, same_len, same_time, rfl⟩)
  · obtain ⟨f', happend, wf', post⟩ := flight_append_group_total wf
      { start, «end», packet_len := len, sent_at := sentAt } una_
      ⟨by dsimp only; omega, by dsimp only; omega, some_text, vlen ▸ Nat.dvd_refl _,
        hend_le_max, hend_le_text⟩ hafter hiss
    exact ⟨f', vlen, (flight_record_effect eR eM f start «end» una_ sentAt f').mpr
      (.append hlen joins happend), wf', post⟩

end TcpLayerFlight
