import TcpLayer.Inv.TopInv.RowDefs.SendEnds
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Flight.ClearGroups
import TcpLayer.Effect.Flight.CancelRetry
import TcpLayer.Effect.Flight.New
import TcpLayer.Effect.Flight.PacketRunEmpty
import TcpLayer.Effect.Flight.Slot

/-! # Flight table well-formedness (`FlightCapWf`, `FlightWf`)

Tracks the structural invariants of `flight.Flight E` across connection rows:

- `FlightCapWf lw f` holds in every row state (including `Closed` and `Listen`):
  `f.arena = none` keeps `capacity = head = len = 0`, and `f.arena = some a` keeps
  either the lazy-init sentinel (`capacity = Usize.MAX, head = 0, len = 0`) or a
  valid ring (`capacity = (lw.view a).length / 2`, `head < capacity`, `len ≤ capacity`).
- `FlightWf lw f iss una maxBound textBound` holds on every connected row:
  every stored group has `0 < packet_len ≤ 1073741826`, `start < end ≤ min maxBound textBound`,
  groups are ordered (`g_i.end ≤ g_j.start`), an empty table has `tail.packet_len = 0`,
  `retry_end ≤ maxBound`, and an active path-MTU retry (`retry_end ≠ 0`) implies `iss < una`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The packet group at `offset < f.len` in a `Flight` table. -/
noncomputable def flightRunAt {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) (offset : Nat) : flight.PacketRun :=
  if offset + 1 = f.len.val then f.tail
  else
    match f.arena with
    | none => flight.PacketRun.EMPTY
    | some a => TcpEffect.flightSlot (lw.view a).val ((f.head.val + offset) % f.capacity.val)

/-- The group at `offset` as `(start, end, packet_len)`. -/
noncomputable def flightGroupAt {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) (offset : Nat) : Nat × Nat × Nat :=
  ((flightRunAt lw f offset).start.val, (flightRunAt lw f offset).end.val,
    (flightRunAt lw f offset).packet_len.val)

/-- Well-formedness of a single logical packet group `(start, end, packet_len)`. -/
def PacketGroupWf (g : Nat × Nat × Nat) (maxBound textBound : Nat) : Prop :=
  0 < g.2.2 ∧ g.2.2 ≤ 1073741826 ∧ g.1 < g.2.1 ∧ g.2.2 ∣ (g.2.1 - g.1) ∧
    g.2.1 ≤ maxBound ∧ g.2.1 ≤ textBound

/-- Capacity and ring-index well-formedness for a `Flight` table in any row state. -/
structure FlightCapWf {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) : Prop where
  cap_ok : match f.arena with
    | none => f.capacity.val = 0 ∧ f.head.val = 0 ∧ f.len.val = 0
    | some a =>
      (f.capacity = core.num.Usize.MAX ∧ f.head.val = 0 ∧ f.len.val = 0) ∨
      (f.capacity.val = (lw.view a).length / 2 ∧
        (f.capacity.val = 0 → f.head.val = 0 ∧ f.len.val = 0) ∧
        (0 < f.capacity.val → f.head.val < f.capacity.val ∧ f.len.val ≤ f.capacity.val))

/-- An arena contains actual storage for one group and FIN history, including while its
capacity is still represented by the lazy initializer marker. -/
def FlightStoresFin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) : Prop :=
  match f.arena with
  | none => False
  | some arena => 1 < (lw.view arena).length

/-- Full well-formedness for a connected row's `Flight` table. -/
structure FlightWf {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E)
    (iss una maxBound textBound : Nat) : Prop where
  cap : FlightCapWf lw f
  empty_tail : f.len.val = 0 → f.tail.packet_len.val = 0
  groups_wf : ∀ offset, offset < f.len.val →
    PacketGroupWf (flightGroupAt lw f offset) maxBound textBound
  groups_sorted : ∀ i j, i < j → j < f.len.val →
    (flightGroupAt lw f i).2.1 ≤ (flightGroupAt lw f j).1
  /-- Every stored group starts past the ISS: the table records text, never the SYN. -/
  groups_past_iss : ∀ offset, offset < f.len.val → iss < (flightGroupAt lw f offset).1
  retry_end_le : f.retry_end.val ≤ maxBound
  retry_after_syn : f.retry_end.val ≠ 0 → iss < una
  fin_storage : f.fin_packet_len ≠ 0#u64 ∨ f.retry_fin = true → FlightStoresFin lw f

theorem FlightCapWf.capacity_of_fin_storage {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    (capacity : FlightCapWf lw f) (storage : FlightStoresFin lw f) :
    f.capacity ≠ 0#usize := by
  have cap := capacity.cap_ok
  cases arena : f.arena with
  | none => simp [FlightStoresFin, arena] at storage
  | some runs =>
    rw [arena] at cap
    have positive : 1 < (lw.view runs).length := by simpa only [FlightStoresFin, arena] using storage
    rcases cap with ⟨lazyCount, _, _⟩ | ⟨actualCount, _⟩
    · rw [lazyCount]
      scalar_tac
    · intro zero
      rw [zero] at actualCount
      change 0 = _ / 2 at actualCount
      omega

theorem FlightCapWf.len_le_cap {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} (h : FlightCapWf lw f) :
    f.len.val ≤ f.capacity.val := by
  have hc := h.cap_ok
  cases ha : f.arena with
  | none => rw [ha] at hc; omega
  | some a =>
    rw [ha] at hc
    rcases hc with ⟨_, _, hl⟩ | ⟨_, h0, hpos⟩
    · omega
    · by_cases hcap : f.capacity.val = 0
      · have := h0 hcap; omega
      · exact (hpos (by omega)).2

theorem FlightCapWf.arena_of_pos {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} (h : FlightCapWf lw f)
    (hpos : 0 < f.len.val) :
    ∃ a, f.arena = some a ∧ f.capacity.val = (lw.view a).length / 2 ∧
      0 < f.capacity.val ∧ f.head.val < f.capacity.val ∧ f.len.val ≤ f.capacity.val := by
  have hc := h.cap_ok
  cases ha : f.arena with
  | none => rw [ha] at hc; omega
  | some a =>
    rw [ha] at hc
    rcases hc with ⟨_, _, hl⟩ | ⟨hlen, h0, hgt⟩
    · omega
    · have hcap : 0 < f.capacity.val := by
        by_contra hle; have := h0 (by omega); omega
      exact ⟨a, rfl, hlen, hcap, (hgt hcap).1, (hgt hcap).2⟩

theorem FlightCapWf.of_new {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (arena : Option E) :
    FlightCapWf lw (TcpEffect.flightNew arena) where
  cap_ok := by
    cases arena with
    | none => simp [TcpEffect.flightNew, core.option.Option.is_some]
    | some a => left; simp [TcpEffect.flightNew, core.option.Option.is_some]

theorem FlightCapWf.of_clear {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) :
    FlightCapWf lw (TcpEffect.flightCleared f) where
  cap_ok := by
    cases ha : f.arena with
    | none => simp [ha, core.option.Option.is_some]
    | some a => left; simp [ha, core.option.Option.is_some]

theorem FlightCapWf.of_clear_groups {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} (h : FlightCapWf lw f) :
    FlightCapWf lw
      { f with len := 0#usize, tail := { f.tail with packet_len := 0#u64 } } where
  cap_ok := by
    have hc := h.cap_ok
    cases ha : f.arena with
    | none => rw [ha] at hc; simp [hc.1, hc.2.1]
    | some a =>
      rw [ha] at hc
      rcases hc with ⟨hmax, hhead, _⟩ | ⟨hlen, h0, hgt⟩
      · left; simp [hmax, hhead]
      · right; refine ⟨hlen, fun hz => ⟨(h0 hz).1, by simp⟩, fun hpos => ⟨(hgt hpos).1, by simp⟩⟩

theorem FlightCapWf.of_cancel_retry {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} (h : FlightCapWf lw f) :
    FlightCapWf lw (TcpEffect.flightCancelled f) where
  cap_ok := h.cap_ok

theorem FlightWf.of_new {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (arena : Option E)
    (iss una maxBound textBound : Nat) :
    FlightWf lw (TcpEffect.flightNew arena) iss una maxBound textBound where
  cap := FlightCapWf.of_new lw arena
  empty_tail := fun _ => by
    cases arena <;> simp [TcpEffect.flightNew, flight.PacketRun.EMPTY_eq]
  groups_wf := fun off hlt => by
    cases arena <;> simp [TcpEffect.flightNew] at hlt
  groups_sorted := fun i j hij hlt => by
    cases arena <;> simp [TcpEffect.flightNew] at hlt
  groups_past_iss := fun off hlt => by
    cases arena <;> simp [TcpEffect.flightNew] at hlt
  retry_end_le := by
    cases arena <;> simp [TcpEffect.flightNew]
  retry_after_syn := fun hne => by
    cases arena <;> simp [TcpEffect.flightNew] at hne
  fin_storage := fun tracked => by
    cases arena <;> simp [TcpEffect.flightNew] at tracked

theorem FlightWf.of_clear {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E)
    (iss una maxBound textBound : Nat) :
    FlightWf lw (TcpEffect.flightCleared f) iss una maxBound textBound where
  cap := FlightCapWf.of_clear lw f
  empty_tail := fun _ => by simp
  groups_wf := fun off hlt => by simp at hlt
  groups_sorted := fun i j hij hlt => by simp at hlt
  groups_past_iss := fun off hlt => by simp at hlt
  retry_end_le := by simp
  retry_after_syn := fun hne => by simp at hne
  fin_storage := fun tracked => by simp at tracked

theorem FlightWf.of_clear_groups {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (h : FlightWf lw f iss una maxBound textBound) :
    FlightWf lw { f with len := 0#usize, tail := { f.tail with packet_len := 0#u64 } }
      iss una maxBound textBound where
  cap := h.cap.of_clear_groups
  empty_tail := fun _ => by simp
  groups_wf := fun off hlt => by simp at hlt
  groups_sorted := fun i j hij hlt => by simp at hlt
  groups_past_iss := fun off hlt => by simp at hlt
  retry_end_le := h.retry_end_le
  retry_after_syn := h.retry_after_syn
  fin_storage := h.fin_storage

theorem FlightWf.of_cancel_retry {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (h : FlightWf lw f iss una maxBound textBound) :
    FlightWf lw (TcpEffect.flightCancelled f)
      iss una maxBound textBound where
  cap := h.cap.of_cancel_retry
  empty_tail := h.empty_tail
  groups_wf := fun off hlt => by
    simpa [flightGroupAt, flightRunAt] using h.groups_wf off hlt
  groups_sorted := fun i j hij hlt => by
    simpa [flightGroupAt, flightRunAt] using h.groups_sorted i j hij hlt
  groups_past_iss := fun off hlt => by
    simpa [flightGroupAt, flightRunAt] using h.groups_past_iss off hlt
  retry_end_le := by simp
  retry_after_syn := fun hne => by simp at hne
  fin_storage := fun tracked => by
    simp only [Bool.false_eq_true, or_false] at tracked
    exact h.fin_storage (Or.inl tracked)

theorem FlightWf.of_empty {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    (hcap : FlightCapWf lw f)
    (hlen : f.len.val = 0) (htail : f.tail.packet_len.val = 0)
    (hretry : f.retry_end.val = 0)
    (finStorage : f.fin_packet_len ≠ 0#u64 ∨ f.retry_fin = true → FlightStoresFin lw f)
    (iss una maxBound textBound : Nat) :
    FlightWf lw f iss una maxBound textBound where
  cap := hcap
  empty_tail := fun _ => htail
  groups_wf := fun _ hlt => by omega
  groups_sorted := fun _ _ _ hlt => by omega
  groups_past_iss := fun _ hlt => by omega
  retry_end_le := by omega
  retry_after_syn := fun hne => by omega
  fin_storage := finStorage

/-- Frame for a step whose groups are groups of a well-formed table, kept in
order (`index` names where each one comes from): the group clauses carry over,
and the step states the rest. -/
theorem FlightWf.of_groups_from {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f f' : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (h : FlightWf lw f iss una maxBound textBound)
    (cap : FlightCapWf lw f')
    (empty_tail : f'.len.val = 0 → f'.tail.packet_len.val = 0)
    (index : Nat → Nat)
    (present : ∀ i, i < f'.len.val → index i < f.len.val)
    (ordered : ∀ i j, i < j → j < f'.len.val → index i < index j)
    (same : ∀ i, i < f'.len.val → flightGroupAt lw f' i = flightGroupAt lw f (index i))
    (retry_end_le : f'.retry_end.val ≤ maxBound)
    (retry_after_syn : f'.retry_end.val ≠ 0 → iss < una)
    (fin_storage : f'.fin_packet_len ≠ 0#u64 ∨ f'.retry_fin = true → FlightStoresFin lw f') :
    FlightWf lw f' iss una maxBound textBound where
  cap := cap
  empty_tail := empty_tail
  groups_wf := fun off hlt => by
    rw [same off hlt]; exact h.groups_wf _ (present off hlt)
  groups_sorted := fun i j hij hlt => by
    rw [same i (by omega), same j hlt]
    exact h.groups_sorted _ _ (ordered i j hij hlt) (present j hlt)
  groups_past_iss := fun off hlt => by
    rw [same off hlt]; exact h.groups_past_iss _ (present off hlt)
  retry_end_le := retry_end_le
  retry_after_syn := retry_after_syn
  fin_storage := fin_storage

/-- Frame for a step that changes only the retry, pending and FIN marks: the
ring (`len`, `head`, `capacity`, `tail`, `arena`) is the same, so the
capacity and group clauses carry over, and the step states the marks. -/
theorem FlightWf.of_marks {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f f' : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (h : FlightWf lw f iss una maxBound textBound)
    (retry_end_le : f'.retry_end.val ≤ maxBound)
    (retry_after_syn : f'.retry_end.val ≠ 0 → iss < una)
    (fin_storage : f'.fin_packet_len ≠ 0#u64 ∨ f'.retry_fin = true → FlightStoresFin lw f')
    (hlen : f'.len = f.len := by rfl) (hhead : f'.head = f.head := by rfl)
    (hcapacity : f'.capacity = f.capacity := by rfl) (htail : f'.tail = f.tail := by rfl)
    (harena : f'.arena = f.arena := by rfl) :
    FlightWf lw f' iss una maxBound textBound :=
  have same : ∀ i, flightGroupAt lw f' i = flightGroupAt lw f i := fun i => by
    simp only [flightGroupAt, flightRunAt, hlen, htail, harena, hhead, hcapacity]
  h.of_groups_from
    ⟨by have c := h.cap.cap_ok; rw [harena, hcapacity, hhead, hlen]; exact c⟩
    (fun z => by rw [htail]; exact h.empty_tail (by rw [← hlen]; exact z))
    id (fun i hi => by rw [← hlen]; exact hi) (fun _ _ hij _ => hij) (fun i _ => same i)
    retry_end_le retry_after_syn fin_storage

theorem FlightWf.mono {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound iss' una' maxBound' textBound' : Nat}
    (h : FlightWf lw f iss una maxBound textBound)
    (hmax : maxBound ≤ maxBound') (htext : textBound ≤ textBound')
    (hsyn : iss < una → iss' < una')
    (hiss : iss' ≤ iss := by first | exact Nat.le_refl _ | omega) :
    FlightWf lw f iss' una' maxBound' textBound' where
  cap := h.cap
  empty_tail := h.empty_tail
  groups_wf := fun off hlt => by
    obtain ⟨h1, h2, h3, hdiv, h4, h5⟩ := h.groups_wf off hlt
    exact ⟨h1, h2, h3, hdiv, le_trans h4 hmax, le_trans h5 htext⟩
  groups_sorted := h.groups_sorted
  groups_past_iss := fun off hlt => Nat.lt_of_le_of_lt hiss (h.groups_past_iss off hlt)
  retry_end_le := le_trans h.retry_end_le hmax
  retry_after_syn := fun hne => hsyn (h.retry_after_syn hne)
  fin_storage := h.fin_storage

end TcpLayerTopInv
