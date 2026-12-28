import TcpLayer.Inv.TopInv.RowDefs.FlightWf
import TcpLayer.Effect.Flight.Index
import TcpLayer.Effect.Flight.Packet
import TcpLayer.Effect.Flight.Group
import TcpLayer.Effect.Flight.FirstAfter
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import Library

/-! # Core totality and readback lemmas for `flight.Flight`

Proves totality and exact natural-number semantics for:
- `flight.index`
- `flight.PacketRun.packet`
- `flight::load` and `flight::store`, on the ring as a list of groups
- `flight.Flight.group`
- `flight.Flight.first_after`

All proofs read the translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

theorem u64_max_eq : UScalar.max .U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; decide

theorem usize_le_max (x : Usize) : x.val ≤ Usize.max := by
  scalar_tac

theorem flight_index_total (head capacity offset : Usize)
    (hhead : head.val < capacity.val) (hoff : offset.val < capacity.val) :
    ∃ idx : Usize, flight.index head capacity offset = ok idx ∧
      idx.val = (head.val + offset.val) % capacity.val ∧ idx.val < capacity.val := by
  obtain ⟨room, hroom, hroomv⟩ := Library.sub_ok capacity head (by omega)
  by_cases hlt : offset < room
  · have hltv : offset.val < room.val := hlt
    have hcap := usize_le_max capacity
    obtain ⟨idx, hadd, hidxv⟩ := Library.usize_add_ok head offset (by omega)
    have hmod : (head.val + offset.val) % capacity.val = head.val + offset.val :=
      Nat.mod_eq_of_lt (by omega)
    exact ⟨idx, (flight_index_effect head capacity offset idx).mpr (.lower hroom hlt hadd),
      by omega, by omega⟩
  · have hgev : room.val ≤ offset.val := by
      change ¬ offset.val < room.val at hlt; omega
    obtain ⟨idx, hsub, hidxv⟩ := Library.sub_ok offset room hgev
    have hmod : (head.val + offset.val) % capacity.val = offset.val - room.val := by
      have h1 : head.val + offset.val = capacity.val + (offset.val - room.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨idx, (flight_index_effect head capacity offset idx).mpr (.wrap hroom hlt hsub),
      by omega, by omega⟩

theorem packet_run_packet_total (g : flight.PacketRun) (position : U64)
    (hplen_pos : 0 < g.packet_len.val)
    (hplen_le : g.packet_len.val ≤ 1073741826)
    (hstart_lt : g.start.val < g.end.val)
    (hdiv_len : g.packet_len.val ∣ (g.end.val - g.start.val))
    (hend_le : g.end.val ≤ seq.LIMIT.val)
    (hpos_lt : position.val < g.end.val) :
    ∃ pkt : assemble.Run, flight.PacketRun.packet g position = ok pkt ∧
      g.start.val ≤ pkt.start.val ∧
      pkt.start.val < pkt.end.val ∧
      pkt.end.val ≤ g.end.val ∧
      pkt.end.val - pkt.start.val = g.packet_len.val ∧
      g.packet_len.val ∣ (pkt.start.val - g.start.val) ∧
      g.packet_len.val ∣ (g.end.val - pkt.end.val) ∧
      (g.start.val ≤ position.val → pkt.start.val ≤ position.val ∧ position.val < pkt.end.val) := by
  have hlim : seq.LIMIT.val < 2 ^ 64 - 1 - 1073741826 := by
    rw [seq.LIMIT_val]; omega
  set off := core.num.U64.saturating_sub position g.start
  have hoffv : off.val = position.val - g.start.val := Library.u64_saturating_sub_val position g.start
  obtain ⟨step, hdiv, hstepv⟩ := UScalar.div_spec (x := off) (y := g.packet_len) (by omega)
  have hmul_le : step.val * g.packet_len.val ≤ off.val := by
    rw [hstepv]; exact Nat.div_mul_le_self _ _
  have hmul_bound : step.val * g.packet_len.val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; omega
  obtain ⟨span, hmul, hspanv⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := step) (y := g.packet_len) hmul_bound)
  have hst_bound : g.start.val + span.val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; omega
  obtain ⟨st, hst, hstv⟩ := Library.add_ok g.start span hst_bound
  have hhi_bound : st.val + g.packet_len.val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; omega
  obtain ⟨hi, hhi, hhiv⟩ := Library.add_ok st g.packet_len hhi_bound
  have hlt_rem : off.val < (step.val + 1) * g.packet_len.val := by
    rw [hstepv, Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod off.val g.packet_len.val
    have hml := Nat.mod_lt off.val hplen_pos
    rw [Nat.mul_comm] at hdm
    omega
  obtain ⟨q, hq⟩ := hdiv_len
  have hstep_lt_q : step.val < q := by
    by_contra hge
    have hge' : q ≤ step.val := by omega
    have hmulq : q * g.packet_len.val ≤ step.val * g.packet_len.val := Nat.mul_le_mul_right _ hge'
    rw [Nat.mul_comm] at hq
    omega
  have hhi_le_end : hi.val ≤ g.end.val := by
    have h1 : (step.val + 1) * g.packet_len.val ≤ q * g.packet_len.val :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm] at hq
    omega
  have hdiv_left : g.packet_len.val ∣ (st.val - g.start.val) := by
    refine ⟨step.val, ?_⟩
    rw [Nat.mul_comm]; omega
  have hdiv_right : g.packet_len.val ∣ (g.end.val - hi.val) := by
    refine ⟨q - (step.val + 1), ?_⟩
    have hmul_sub : g.packet_len.val * (q - (step.val + 1)) =
        g.packet_len.val * q - g.packet_len.val * (step.val + 1) := Nat.mul_sub_left_distrib _ _ _
    rw [hmul_sub, ← hq, Nat.mul_add, Nat.mul_one, Nat.mul_comm g.packet_len.val step.val]
    omega
  refine ⟨{ start := st, «end» := hi },
    (packet_run_packet_effect g position _).mpr (.mk hdiv hmul hst hhi),
    ?_, ?_, ?_, ?_, ?_, ?_, fun hge => ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; exact hhi_le_end
  · dsimp only; omega
  · dsimp only; exact hdiv_left
  · dsimp only; exact hdiv_right
  · dsimp only; rw [Nat.add_mul, Nat.one_mul] at hlt_rem; omega

/-- The `capacity` groups of a ring that starts at `head`. -/
def ringOf (runs : Slice assemble.Run) (head capacity : Nat) : List flight.PacketRun :=
  (List.range capacity).map fun k => flightSlot runs.val ((head + k) % capacity)

@[simp] theorem ringOf_length (runs : Slice assemble.Run) (head capacity : Nat) :
    (ringOf runs head capacity).length = capacity := by
  simp [ringOf]

theorem ringOf_getElem (runs : Slice assemble.Run) (head capacity k : Nat)
    (h : k < (ringOf runs head capacity).length) :
    (ringOf runs head capacity)[k] = flightSlot runs.val ((head + k) % capacity) := by
  simp [ringOf]

theorem ring_idx_inj {h cap i j : Nat} (hi : i < cap) (hj : j < cap)
    (heq : (h + i) % cap = (h + j) % cap) : i = j := by
  have same : i % cap = j % cap := Nat.ModEq.add_left_cancel' h heq
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same

/-- `flight::load` reads an element of the ring. -/
theorem ring_load {runs : Slice assemble.Run} {head capacity offset : Usize}
    (hhead : head.val < capacity.val) (room : 2 * capacity.val ≤ runs.length)
    (hoff : offset.val < capacity.val) :
    ∃ place : Usize, flight.index head capacity offset = ok place ∧
      flight.load runs place =
        ok ((ringOf runs head.val capacity.val)[offset.val]'(by simpa using hoff)) := by
  obtain ⟨place, hplace, vplace, lt⟩ := flight_index_total head capacity offset hhead hoff
  exact ⟨place, hplace, (flight_load_effect runs place _).mpr
    ⟨by omega, by rw [ringOf_getElem, vplace]⟩⟩

/-- `flight::store` sets an element of the ring. -/
theorem ring_store {runs : Slice assemble.Run} {head capacity offset : Usize}
    (group : flight.PacketRun)
    (hhead : head.val < capacity.val) (room : 2 * capacity.val ≤ runs.length)
    (hoff : offset.val < capacity.val) :
    ∃ (place : Usize) (runs' : Slice assemble.Run),
      flight.index head capacity offset = ok place ∧ flight.store runs place group = ok runs' ∧
      runs'.length = runs.length ∧
      ringOf runs' head.val capacity.val =
        (ringOf runs head.val capacity.val).set offset.val group := by
  obtain ⟨place, hplace, vplace, lt⟩ := flight_index_total head capacity offset hhead hoff
  have fits : 2 * place.val + 1 < runs.length := by omega
  obtain ⟨runs', hstore⟩ := flight_store_total group fits
  obtain ⟨_, stored⟩ := (flight_store_effect runs place group runs').mp hstore
  refine ⟨place, runs', hplace, hstore, by simp [Slice.length, stored], ?_⟩
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < capacity.val := by simpa using h1
  rw [ringOf_getElem, List.getElem_set, stored]
  split
  · next same => rw [← same, ← vplace, flightSlot_stored_self group fits]
  · next other =>
    rw [ringOf_getElem, flightSlot_stored_of_ne]
    rw [vplace]
    exact fun same => other (ring_idx_inj hoff hk same.symm)

/-- `Flight::group` answers the group at `offset`. -/
theorem flight_group_ok {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    (cap : FlightCapWf lw f) (offset : Usize) (hlt : offset.val < f.len.val) :
    flight.Flight.group eR eM f offset = ok (flightRunAt lw f offset.val) := by
  have h1u : (1#usize).val = 1 := rfl
  have hflen := usize_le_max f.len
  obtain ⟨next, hadd, haddv⟩ := Library.usize_add_ok offset 1#usize (by omega)
  rw [flight_group_effect]
  by_cases hlast : next = f.len
  · have hEq : offset.val + 1 = f.len.val := by rw [← hlast]; omega
    rw [flightRunAt, ite_eq_left hEq]
    exact .tail hadd hlast
  · have hne : offset.val + 1 ≠ f.len.val := by
      intro heq; apply hlast; apply UScalar.eq_of_val_eq; omega
    obtain ⟨a, ha, half, _, hhead_lt, hlen_le⟩ := cap.arena_of_pos (by omega)
    obtain ⟨place, hplace, hload⟩ := ring_load (runs := lw.view a) (offset := offset)
      hhead_lt (by omega) (by omega)
    rw [ringOf_getElem] at hload
    simp only [flightRunAt, hne, ↓reduceIte, ha]
    exact .from_arena hadd hlast ha (lw.as_ref a) hplace hload

theorem flight_group_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (offset : Usize) (hlt : offset.val < f.len.val) :
    ∃ g : flight.PacketRun, flight.Flight.group eR eM f offset = ok g ∧
      (g.start.val, g.end.val, g.packet_len.val) = flightGroupAt lw f offset.val :=
  ⟨_, flight_group_ok hwf.cap offset hlt, rfl⟩

theorem flight_first_after_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound) (position : U64) :
    ∃ off : Usize, flight.Flight.first_after eR eM f position = ok off ∧
      off.val ≤ f.len.val ∧
      (∀ i, i < off.val → (flightGroupAt lw f i).2.1 ≤ position.val) ∧
      (∀ i, off.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) := by
  have h1u : (1#usize).val = 1 := rfl
  suffices hloop : ∀ (d : Nat) (low high : Usize), high.val - low.val ≤ d →
      low.val ≤ high.val → high.val ≤ f.len.val →
      (∀ i, i < low.val → (flightGroupAt lw f i).2.1 ≤ position.val) →
      (∀ i, high.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) →
      ∃ off : Usize, FirstAfterRun eR eM f position low high off ∧
        off.val ≤ f.len.val ∧
        (∀ i, i < off.val → (flightGroupAt lw f i).2.1 ≤ position.val) ∧
        (∀ i, off.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) by
    obtain ⟨off, hrun, hle, hlo, hhi⟩ := hloop f.len.val 0#usize f.len (by simp) (by simp) (le_refl _)
      (fun i hi => by simp at hi) (fun i hi hlt => by omega)
    exact ⟨off, (flight_first_after_effect eR eM f position off).mpr hrun, hle, hlo, hhi⟩
  intro d
  induction d with
  | zero =>
    intro low high hd hle_lh hhi hlo hup
    have hge : ¬ low < high := by change ¬ low.val < high.val; omega
    exact ⟨low, .done (.mk hge), by omega, hlo, fun i hi hlt => hup i (by omega) hlt⟩
  | succ d ih =>
    intro low high hd hle_lh hhi hlo hup
    by_cases hlt : low < high
    · have hltv : low.val < high.val := hlt
      have hhigh := usize_le_max high
      obtain ⟨span, hsub, hsubv⟩ := Library.sub_ok high low (by omega)
      obtain ⟨half, hdiv, hhalfv⟩ := UScalar.div_spec (x := span) (y := 2#usize) (by decide)
      have hhalfv' : half.val = span.val / 2 := by simpa using hhalfv
      obtain ⟨mid, hmid, hmidv⟩ := Library.usize_add_ok low half (by omega)
      have hmid_lt : mid.val < f.len.val := by omega
      have hgrp := flight_group_ok hwf.cap mid hmid_lt
      by_cases hle : (flightRunAt lw f mid.val).end ≤ position
      · have hlev : (flightGroupAt lw f mid.val).2.1 ≤ position.val := hle
        obtain ⟨low1, hnext, hlow1v⟩ := Library.usize_add_ok mid 1#usize (by omega)
        have hlo1 : ∀ i, i < low1.val → (flightGroupAt lw f i).2.1 ≤ position.val := by
          intro i hi
          by_cases him : i = mid.val
          · rw [him]; exact hlev
          · have hltm : i < mid.val := by omega
            have hs := hwf.groups_sorted i mid.val hltm hmid_lt
            have hgw := hwf.groups_wf mid.val hmid_lt
            dsimp only [PacketGroupWf] at hgw
            omega
        obtain ⟨off, hrest, h1, h2, h3⟩ := ih low1 high (by omega) (by omega) hhi hlo1 hup
        exact ⟨off, .step (.upper hlt hsub hdiv hmid hgrp hle hnext) hrest, h1, h2, h3⟩
      · have hgtv : position.val < (flightGroupAt lw f mid.val).2.1 := Nat.lt_of_not_le hle
        have hup1 : ∀ i, mid.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1 := by
          intro i hi hlti
          by_cases him : i = mid.val
          · rw [him]; exact hgtv
          · have hltm : mid.val < i := by omega
            have hs := hwf.groups_sorted mid.val i hltm hlti
            have hgw := hwf.groups_wf i hlti
            dsimp only [PacketGroupWf] at hgw
            omega
        obtain ⟨off, hrest, h1, h2, h3⟩ := ih low mid (by omega) (by omega) (by omega) hlo hup1
        exact ⟨off, .step (.lower hlt hsub hdiv hmid hgrp hle) hrest, h1, h2, h3⟩
    · exact ⟨low, .done (.mk hlt), by omega, hlo, fun i hi hlti => hup i (by
        change ¬ low.val < high.val at hlt; omega) hlti⟩

end TcpLayerFlight
