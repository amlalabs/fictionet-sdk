import LinkLayer.Effect.Learn
import LinkLayer.Effect.Arp
import LinkLayer.Inv.State.Memory
import RfcFormLinkStation

/-! # The one-second lock of the ARP merge (call 7), native against the spec

`Link::learn` keeps a held row's link address when `learnLocks` holds: the
packet is not an announcement, the link address is another, and the row was
updated less than `LOCK_MS` ago. `Arp.receiveWithLock` (rfc/link) keeps an
entry's hardware address when `Arp.mergeOverrides` is false, over the time
the entry was last merged or added. With the row's update time equal to the
entry's time, and the clock before the row's timeout, the two agree
(`mergeOverrides_of_unlocked`, `mergeOverrides_of_locked`).

`receiveWithLock_of_ignores` reads the early exits of `receiveWithLock` off
RFC 826's `receive`: a packet `receive` ignores whatever the table is changes
no timed table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

theorem lock_ms_val : LOCK_MS.val = 1000 := by
  unfold LOCK_MS
  rfl

/-- An announcement (`arpAnnounced`) is a gratuitous ARP of the spec. -/
theorem arpAnnounced_iff {sender target : U32} {p : _root_.Link.Arp.Packet}
    (spa : p.spa = bytes4 sender) (tpa : p.tpa = bytes4 target) :
    LinkEffect.arpAnnounced sender target = .Yes ↔ _root_.Link.Arp.isGratuitous p = true := by
  unfold LinkEffect.arpAnnounced _root_.Link.Arp.isGratuitous
  rw [spa, tpa, beq_iff_eq]
  constructor
  · intro h
    by_cases same : sender = target
    · rw [same]
    · exact absurd h (by rw [ite_eq_right same]; exact fun e => Announced.noConfusion e)
  · intro h
    rw [ite_eq_left (bytes4_inj h)]

/-- The lock test reads the update time as the spec reads the entry's time:
the row updated at `t`, the clock before its timeout. -/
private theorem locked_window {n : Neighbour} {now : U64} {t : Nat}
    (updated : n.updated.val = t) (live : now.val < n.until.val) :
    decide (now < core.num.U64.saturating_add n.updated LOCK_MS) = !decide (t + _root_.Link.Station.lockMs ≤ now.val) := by
  have hmax : U64.max = 18446744073709551615 := LinkLayerState.u64_max_nat
  have until_lt : n.until.val < 18446744073709551616 := by
    have := n.until.hBounds; simpa [UScalarTy.numBits] using this
  have sum := Library.u64_saturating_add_val n.updated LOCK_MS
  rw [lock_ms_val, updated, hmax] at sum
  have lt_iff : now < core.num.U64.saturating_add n.updated LOCK_MS ↔
      now.val < (core.num.U64.saturating_add n.updated LOCK_MS).val := Iff.rfl
  unfold _root_.Link.Station.lockMs
  by_cases h : t + 1000 ≤ now.val
  · have : ¬ now < core.num.U64.saturating_add n.updated LOCK_MS := by
      rw [lt_iff, sum]; omega
    simp [this, h]
  · have : now < core.num.U64.saturating_add n.updated LOCK_MS := by
      rw [lt_iff, sum]; omega
    simp [this, h]

/-- When `learn`'s lock does not hold for the held row `n`, the spec's merge
overrides the row's entry (merged or added at `t`, its update time). -/
theorem mergeOverrides_of_unlocked {announced : Announced} {n : Neighbour}
    {link : Std.Array U8 6#usize} {now : U64} {t : Nat} {p : _root_.Link.Arp.Packet}
    (unlocked : LinkEffect.learnLocks announced n link now = false)
    (updated : n.updated.val = t) (live : now.val < n.until.val)
    (announcement : announced = .Yes → _root_.Link.Arp.isGratuitous p = true)
    (sha : p.sha = link.val.map _root_.Link.ofWire) :
    _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs now.val t
      (n.link.val.map _root_.Link.ofWire) p = true := by
  unfold LinkEffect.learnLocks at unlocked
  rw [locked_window updated live] at unlocked
  unfold _root_.Link.Arp.mergeOverrides
  cases announced with
  | Yes => simp [announcement rfl]
  | No =>
    by_cases same : n.link.val = link.val
    · simp [sha, same]
    · have expired : t + _root_.Link.Station.lockMs ≤ now.val := by
        simpa [same] using unlocked
      simp [expired]

/-- When `learn`'s lock holds for the held row `n`, the spec's merge does not
override the row's entry (merged or added at `t`, its update time). -/
theorem mergeOverrides_of_locked {announced : Announced} {n : Neighbour}
    {link : Std.Array U8 6#usize} {now : U64} {t : Nat} {p : _root_.Link.Arp.Packet}
    (lock : LinkEffect.learnLocks announced n link now = true)
    (updated : n.updated.val = t) (live : now.val < n.until.val)
    (announcement : _root_.Link.Arp.isGratuitous p = true → announced = .Yes)
    (sha : p.sha = link.val.map _root_.Link.ofWire) :
    _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs now.val t
      (n.link.val.map _root_.Link.ofWire) p = false := by
  unfold LinkEffect.learnLocks at lock
  rw [locked_window updated live] at lock
  cases announced with
  | Yes => simp at lock
  | No =>
    simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not] at lock
    obtain ⟨other, early⟩ := lock
    have notGratuitous : _root_.Link.Arp.isGratuitous p = false := by
      cases g : _root_.Link.Arp.isGratuitous p with
      | false => rfl
      | true => cases announcement g
    have shaOther : (n.link.val.map _root_.Link.ofWire == p.sha) = false := by
      rw [sha, beq_eq_false_iff_ne]
      intro same
      apply other
      exact List.map_injective_iff.mpr (fun _ _ h => LinkNdHostRfc.ofWire_inj h) same
    unfold _root_.Link.Arp.mergeOverrides
    simp [shaOther, early, notGratuitous]

/-- A packet RFC 826's `receive` ignores on every table changes no timed table
under the lock-time profile clause either. -/
theorem receiveWithLock_of_ignores {lockMs now : Nat} {st : _root_.Link.Arp.Station}
    {chk : _root_.Link.Arp.OptionalChecks} {tbl : _root_.Link.Arp.TimedTable}
    {p : _root_.Link.Arp.Packet}
    (ignores : ∀ t, _root_.Link.Arp.receive st chk t p = (t, none)) :
    _root_.Link.Arp.receiveWithLock lockMs now st chk tbl p = (tbl, none) := by
  have probe := ignores [⟨p.pro, p.spa, p.sha ++ [0]⟩]
  unfold _root_.Link.Arp.receive at probe
  unfold _root_.Link.Arp.receiveWithLock
  by_cases h1 : p.hrd ≠ st.hrd
  · simp [h1]
  simp only [h1, ↓reduceIte] at probe ⊢
  by_cases h2 : chk.hln ∧ p.sha.length ≠ st.hw.length
  · simp [h2]
  simp only [h2, ↓reduceIte] at probe ⊢
  cases hf : st.addrs.find? (·.1 == p.pro) with
  | none => rfl
  | some pair =>
    rw [hf] at probe
    dsimp only at probe ⊢
    by_cases h3 : chk.pln ∧ p.spa.length ≠ pair.2.length
    · simp [h3]
    simp only [h3, ↓reduceIte] at probe
    exfalso
    have changed : ∀ x : _root_.Link.Arp.Table × Option _root_.Link.Arp.Reply,
        x.1.head?.map (·.sha) = some p.sha → x ≠ ([⟨p.pro, p.spa, p.sha ++ [0]⟩], none) := by
      intro x hx same
      rw [same] at hx
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      have := congrArg List.length hx
      simp at this
    refine changed _ ?_ probe
    split_ifs <;> simp

/-- The merge under the lock, where every entry of `spa` is overridden, is RFC
826's merge at `now`. -/
theorem lockMerge_eq_of_overrides {lockMs now : Nat} {spa : _root_.Link.Bytes}
    {p : _root_.Link.Arp.Packet} {table : _root_.Link.Arp.TimedTable}
    (overrides : ∀ ea ∈ table, ea.1.spa = spa →
      _root_.Link.Arp.mergeOverrides lockMs now ea.2 ea.1.sha p = true) :
    (table.map fun ea =>
      if ea.1.pro == 0x0800 && ea.1.spa == spa then
        if _root_.Link.Arp.mergeOverrides lockMs now ea.2 ea.1.sha p then
          ({ ea.1 with sha := p.sha }, now)
        else ea
      else ea) =
    table.map fun ea =>
      if ea.1.pro == 0x0800 && ea.1.spa == spa then ({ ea.1 with sha := p.sha }, now) else ea := by
  apply List.map_congr_left
  intro ea member
  by_cases hm : (ea.1.pro == 0x0800 && ea.1.spa == spa) = true
  · have same : ea.1.spa = spa := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
    simp only [hm, ↓reduceIte, overrides ea member same]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]

/-- The merge under the lock, where no entry of `spa` is overridden, is the
table. -/
theorem lockMerge_eq_self_of_kept {lockMs now : Nat} {spa : _root_.Link.Bytes}
    {p : _root_.Link.Arp.Packet} {table : _root_.Link.Arp.TimedTable}
    (kept : ∀ ea ∈ table, ea.1.spa = spa →
      _root_.Link.Arp.mergeOverrides lockMs now ea.2 ea.1.sha p = false) :
    (table.map fun ea =>
      if ea.1.pro == 0x0800 && ea.1.spa == spa then
        if _root_.Link.Arp.mergeOverrides lockMs now ea.2 ea.1.sha p then
          ({ ea.1 with sha := p.sha }, now)
        else ea
      else ea) = table := by
  conv_rhs => rw [← List.map_id table]
  apply List.map_congr_left
  intro ea member
  by_cases hm : (ea.1.pro == 0x0800 && ea.1.spa == spa) = true
  · have same : ea.1.spa = spa := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
    simp only [hm, ↓reduceIte, kept ea member same, Bool.false_eq_true, id]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, id]

/-- An entry of the merge under the lock has the protocol address of an entry
of the table. -/
theorem lockMerge_spa {lockMs now : Nat} {spa : _root_.Link.Bytes}
    {p : _root_.Link.Arp.Packet} {table : _root_.Link.Arp.TimedTable} :
    ∀ entry ∈ (table.map fun ea =>
      if ea.1.pro == 0x0800 && ea.1.spa == spa then
        if _root_.Link.Arp.mergeOverrides lockMs now ea.2 ea.1.sha p then
          ({ ea.1 with sha := p.sha }, now)
        else ea
      else ea), ∃ previous ∈ table, entry.1.spa = previous.1.spa := by
  intro entry found
  rw [List.mem_map] at found
  obtain ⟨previous, member, rfl⟩ := found
  refine ⟨previous, member, ?_⟩
  split
  · split <;> rfl
  · rfl

end LinkLayerArp
