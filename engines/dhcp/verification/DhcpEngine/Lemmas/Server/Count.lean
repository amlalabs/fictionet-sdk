import DhcpEngine.Lemmas.Server.Table
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Server.Config.Leased
import DhcpEngine.Effect.Server.Config.PoolAddresses

/-! # Counting declined rows

The declined arena holds a row for every address of every pool and
`declined_outside_max` rows more (`Inv.outsideMax`), and no more rows in
use than that hold addresses outside every pool (`Inv.outsideRows`). The
rows in use have distinct addresses (`Inv.declAddrs`), so those inside the
pools are at most `poolCount` (`inside_le`), one fewer when an address
inside the pools has no row (`inside_lt`). `room_inside` and
`room_outside` give the room `mark_declined` needs. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv
open DhcpServerEffect (leasedIn leased_eq)

namespace DhcpServerCount

variable {M B O D J : Type}

/-- A list of distinct numbers inside `[lo, lo + n)` has at most `n` of them. -/
theorem nodup_len_le_range (l : List Nat) (lo n : Nat) (hl : l.Nodup)
    (hin : ∀ x ∈ l, lo ≤ x ∧ x < lo + n) : l.length ≤ n := by
  have hsub : l.Subperm (List.range' lo n) :=
    hl.subperm (fun x hx => by
      rw [List.mem_range']
      obtain ⟨h1, h2⟩ := hin x hx
      exact ⟨x - lo, by omega, by omega⟩)
  simpa using hsub.length_le

/-- A list of distinct numbers each leased by some pool has at most as many
as the pools lease, pool by pool. -/
theorem nodup_len_le_pools (pools : List server.config.Pool) :
    ∀ l : List Nat, l.Nodup →
      (∀ x ∈ l, ∃ p ∈ pools, p.first.val ≤ x ∧ x ≤ p.last.val) →
      l.length ≤ (pools.map (fun p => p.last.val + 1 - p.first.val)).sum := by
  induction pools with
  | nil =>
    intro l _ hin
    cases l with
    | nil => simp
    | cons x _ => obtain ⟨p, hp, -⟩ := hin x (by simp); cases hp
  | cons p ps ih =>
    intro l hl hin
    let f : Nat → Bool := fun x => decide (p.first.val ≤ x ∧ x ≤ p.last.val)
    rw [List.length_eq_length_filter_add f]
    have h1 : (l.filter f).length ≤ p.last.val + 1 - p.first.val := by
      apply nodup_len_le_range _ p.first.val _ (hl.filter _)
      intro x hx
      rw [List.mem_filter] at hx
      have := of_decide_eq_true hx.2
      omega
    have h2 : (l.filter (fun x => !f x)).length ≤
        (ps.map (fun p => p.last.val + 1 - p.first.val)).sum := by
      apply ih _ (hl.filter _)
      intro x hx
      rw [List.mem_filter] at hx
      obtain ⟨q, hq, hqx⟩ := hin x hx.1
      rcases List.mem_cons.mp hq with rfl | hq
      · have : f x = true := decide_eq_true hqx
        simp [this] at hx
      · exact ⟨q, hq, hqx⟩
    simp only [List.map_cons, List.sum_cons]
    omega

/-- At most 2^32 distinct numbers below 2^32. -/
theorem nodup_len_le_words (l : List Nat) (hl : l.Nodup) (hin : ∀ x ∈ l, x < 2 ^ 32) :
    l.length ≤ 2 ^ 32 :=
  nodup_len_le_range l 0 _ hl (fun x hx => ⟨Nat.zero_le _, by simpa using hin x hx⟩)

/-- A list of distinct addresses each leased by some pool has at most
`poolCount` of them. -/
theorem nodup_len_le_count (pools : List server.config.Pool) (l : List Nat) (hl : l.Nodup)
    (hin : ∀ x ∈ l, ∃ p ∈ pools, p.first.val ≤ x ∧ x ≤ p.last.val)
    (hw : ∀ x ∈ l, x < 2 ^ 32) : l.length ≤ poolCount pools := by
  unfold poolCount
  exact Nat.le_min.mpr ⟨nodup_len_le_pools pools l hl hin, nodup_len_le_words l hl hw⟩

/-- `outside` of a translated address: no pool leases it. -/
theorem outside_false_iff (pools : List server.config.Pool) (a : U32) :
    outside pools (ip a) = false ↔ ∃ p ∈ pools, p.first.val ≤ a.val ∧ a.val ≤ p.last.val := by
  simp [outside, leasedBy, DhcpServerTable.ip_toNat]

/-- The rows inside the pools, numbered by address. -/
def insideAddrs (pools : List server.config.Pool) (rows : List server.Declined) : List Nat :=
  ((rows.filter (fun d => !outside pools (ip d.address))).map (fun d => d.address.val))

theorem insideAddrs_nodup (pools : List server.config.Pool) (rows : List server.Declined)
    (h : rows.Pairwise (fun a b => a.address ≠ b.address)) : (insideAddrs pools rows).Nodup := by
  unfold insideAddrs List.Nodup
  rw [List.pairwise_map]
  exact (h.filter _).imp (fun hne he => hne (UScalar.eq_of_val_eq he))

theorem insideAddrs_mem (pools : List server.config.Pool) (rows : List server.Declined) :
    ∀ x ∈ insideAddrs pools rows, (∃ p ∈ pools, p.first.val ≤ x ∧ x ≤ p.last.val) ∧
      x < 2 ^ 32 := by
  intro x hx
  unfold insideAddrs at hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_filter] at hd
  have hd2 : outside pools (ip d.address) = false := by simpa using hd.2
  refine ⟨(outside_false_iff pools d.address).mp hd2, ?_⟩
  have := d.address.hBounds
  simpa using this

/-- The rows in use split into those inside the pools and those outside. -/
theorem length_split (pools : List server.config.Pool) (rows : List server.Declined) :
    rows.length = (insideAddrs pools rows).length +
      rows.countP (fun d => outside pools (ip d.address)) := by
  unfold insideAddrs
  rw [List.length_map, List.countP_eq_length_filter, Nat.add_comm]
  exact List.length_eq_length_filter_add _

/-- With every row in use and no row of an address some pool leases, there
is a row free: the rows in use inside the pools are fewer than
`poolCount`. -/
theorem room_inside (pools : List server.config.Pool) (rows : List server.Declined)
    (max arena : Nat) (h : rows.Pairwise (fun a b => a.address ≠ b.address))
    (harena : max + poolCount pools = arena)
    (hout : rows.countP (fun d => outside pools (ip d.address)) ≤ max) (a : U32)
    (ha : outside pools (ip a) = false) (hnone : ∀ x ∈ rows, x.address ≠ a) :
    rows.length < arena := by
  have hn : ((insideAddrs pools rows) ++ [a.val]).Nodup := by
    rw [List.nodup_append]
    refine ⟨insideAddrs_nodup pools rows h, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    intro he
    subst he
    unfold insideAddrs at hx
    obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hx
    exact hnone d (List.mem_filter.mp hd).1 (UScalar.eq_of_val_eq hdv)
  have hle := nodup_len_le_count pools _ hn (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact (insideAddrs_mem pools rows x hx).1
      · rw [List.mem_singleton] at hx; subst hx
        exact (outside_false_iff pools a).mp ha)
    (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact (insideAddrs_mem pools rows x hx).2
      · rw [List.mem_singleton] at hx; subst hx
        have := a.hBounds; simpa using this)
  rw [List.length_append, List.length_singleton] at hle
  rw [length_split pools rows]
  omega

/-- With fewer rows outside the pools in use than `max`, there is a row
free. -/
theorem room_outside (pools : List server.config.Pool) (rows : List server.Declined)
    (max arena : Nat) (h : rows.Pairwise (fun a b => a.address ≠ b.address))
    (harena : max + poolCount pools = arena)
    (hout : rows.countP (fun d => outside pools (ip d.address)) < max) :
    rows.length < arena := by
  have hle := nodup_len_le_count pools _ (insideAddrs_nodup pools rows h)
    (fun x hx => (insideAddrs_mem pools rows x hx).1)
    (fun x hx => (insideAddrs_mem pools rows x hx).2)
  rw [length_split pools rows]
  omega

/-! ## The translated counts -/

private theorem index_pool (pools : Slice server.config.Pool) (i : Usize)
    (h : i.val < pools.val.length) : Slice.index_usize pools i = ok (pools.val[i.val]'h) := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

private theorem index_row (rows : Slice server.Declined) (i : Usize)
    (h : i.val < rows.val.length) : Slice.index_usize rows i = ok (rows.val[i.val]'h) := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem leasedBy_decide (p : server.config.Pool) (a : U32) :
    decide (leasedBy p (ip a)) = (decide (p.first ≤ a) && decide (a ≤ p.last)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff, UScalar.le_equiv, UScalar.le_equiv]
  unfold leasedBy
  rw [DhcpServerTable.ip_toNat]

theorem outside_eq (pools : List server.config.Pool) (a : U32) :
    outside pools (ip a) = !leasedIn pools a := by
  unfold outside leasedIn
  congr 1
  induction pools with
  | nil => rfl
  | cons p ps ih => rw [List.any_cons, List.any_cons, ih, leasedBy_decide]

/-- `config::leased`: some pool leases `a`. -/
theorem leased_spec (pools : Slice server.config.Pool) (a : U32) :
    server.config.leased pools a = ok (!outside pools.val (ip a)) := by
  rw [leased_eq, outside_eq, Bool.not_not]

theorem outside_rows_loop_spec (rows : Slice server.Declined) (len : Usize)
    (pools : Slice server.config.Pool) (hlen : len.val ≤ rows.val.length) :
    ∀ k (count i : Usize), len.val - i.val = k → i.val ≤ len.val → count.val ≤ i.val →
      ∃ r : Usize, server.table.outside_rows_loop rows len pools count i = ok r ∧
        r.val = count.val + ((rows.val.take len.val).drop i.val).countP
          (fun d => outside pools.val (ip d.address)) := by
  intro k
  induction k with
  | zero =>
    intro count i hk hi hc
    rw [server.table.outside_rows_loop]
    have hnot : ¬ (i < len) := by
      simp only [not_lt]
      scalar_tac
    simp only [hnot, ↓reduceIte]
    refine ⟨count, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | succ k ih =>
    intro count i hk hi hc
    have hlt : i.val < len.val := by omega
    have hlt_u : i < len := by scalar_tac
    rw [server.table.outside_rows_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [index_row rows i (by omega), bind_ok, leased_spec, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    have hdrop : (rows.val.take len.val).drop i.val =
        rows.val[i.val] :: (rows.val.take len.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hdrop, List.countP_cons]
    cases ho : outside pools.val (ip rows.val[i.val].address)
    · simp only [Bool.not_false, ↓reduceIte, bind_ok]
      rw [hi2, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih count i2 (by omega) (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hi2v']
      simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c2, hc2, hc2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := count) (y := 1#usize) (by have := rows.property; scalar_tac))
      have hc2v' : c2.val = count.val + 1 := by simpa using hc2v
      rw [hc2, bind_ok, hi2, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih c2 i2 (by omega) (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hi2v', hc2v']
      omega

/-- `table::outside_rows`: the first `len` rows outside every pool. -/
theorem outside_rows_spec (rows : Slice server.Declined) (len : Usize)
    (pools : Slice server.config.Pool) (hlen : len.val ≤ rows.val.length) :
    ∃ r : Usize, server.table.outside_rows rows len pools = ok r ∧
      r.val = (rows.val.take len.val).countP (fun d => outside pools.val (ip d.address)) := by
  obtain ⟨r, hr, hrv⟩ := outside_rows_loop_spec rows len pools hlen _ 0#usize 0#usize rfl
    (by simp) (by simp)
  exact ⟨r, hr, by simpa using hrv⟩

/-- The first `len` rows hold no row of `a` when `declined_row` finds none. -/
theorem none_of_first {rows : List server.Declined} {len : Nat} {a : U32}
    (hf : DhcpServerTable.FirstFrom rows len 0 (fun d => d.address = a) none) :
    ∀ d ∈ rows.take len, d.address ≠ a := by
  intro d hd
  obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hd
  simp only [List.length_take] at hj
  rw [List.getElem_take] at hjd
  rw [← hjd]
  exact hf j (by omega) (Nat.zero_le _) (by omega)

/-- `room_to_decline`: true when some pool leases `a`, a row in use already
holds `a`, or fewer rows in use than `declined_outside_max` hold addresses
outside every pool; false otherwise. -/
theorem room_to_decline_spec (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) (sd : Slice server.Declined)
    (hsd : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      s.arenas.declined = ok sd) (hlen : s.declined_len.val ≤ sd.val.length) (a : U32) :
    ∃ b, server.notice.Server.room_to_decline inst s a = ok b ∧
      (b = false → outside s.config.pools.val (ip a) = true ∧
        (∀ d ∈ sd.val.take s.declined_len.val, d.address ≠ a) ∧
        s.declined_outside_max.val ≤ (sd.val.take s.declined_len.val).countP
          (fun d => outside s.config.pools.val (ip d.address))) ∧
      (b = true → outside s.config.pools.val (ip a) = false ∨
        (∃ d ∈ sd.val.take s.declined_len.val, d.address = a) ∨
        (sd.val.take s.declined_len.val).countP
          (fun d => outside s.config.pools.val (ip d.address)) < s.declined_outside_max.val) := by
  unfold server.notice.Server.room_to_decline
  rw [leased_spec, bind_ok]
  cases ho : outside s.config.pools.val (ip a)
  · refine ⟨true, by simp, fun h => Bool.noConfusion h, fun _ => Or.inl rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hsd, bind_ok]
    obtain ⟨o, hro, hf⟩ := DhcpServerTable.declined_row_spec sd s.declined_len a hlen
    rw [hro, bind_ok]
    cases o with
    | none =>
      obtain ⟨r, hr, hrv⟩ := outside_rows_spec sd s.declined_len s.config.pools hlen
      rw [hr, bind_ok]
      refine ⟨_, rfl, fun h => ⟨trivial, none_of_first hf, ?_⟩, fun h => Or.inr (Or.inr ?_)⟩
      · rw [← hrv]
        simpa using h
      · rw [← hrv]
        simpa using h
    | some p =>
      obtain ⟨-, hpn, hpl, ⟨hpa, -⟩⟩ := hf
      refine ⟨true, rfl, fun h => Bool.noConfusion h, fun _ => Or.inr (Or.inl ⟨sd.val[p.val], ?_, hpa⟩)⟩
      rw [List.mem_iff_getElem]
      exact ⟨p.val, by simp; omega, by simp⟩

end DhcpServerCount
