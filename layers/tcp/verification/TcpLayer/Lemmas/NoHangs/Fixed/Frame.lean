import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.NoHangs.RowSums

/-! # The frame of `Fixed`

`Fixed mem s₁ s`: the host `s` has the row count, the owed places and the
places' send buffer capacities (`placeTicks`) of `s₁`. The rows are written only
through `row_mut`, whose write-back of a row where it read one, or of nothing
where it read nothing, keeps the count (`RowsLawful`: `count_back`,
`count_some`, `count_none`), and keeps `placeTicks` when the row written has
the send buffer storage of the row read (`ticks_back`, `ticks_some`,
`ticks_none`; every row function keeps it, `Effect/RowKept`); the owed
arena only through `as_mut`, whose write-back of a slice of the length it
read keeps the places `as_ref` reads (`SliceLawful`: `owedPlaces_back`).

* `Fixed.of_frame`: the row count, the owed arena and `placeTicks` kept;
* `Fixed.of_owed`: the row count, the owed places and `placeTicks` kept; -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem rowCount_congr {s s' : Tcp M Bf Rn Rw Ow}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) :
    rowCount mem s' = rowCount mem s := by
  by_cases h : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  · obtain ⟨n, hn⟩ := h
    rw [rowCount_of_eq mem (hc.trans hn), rowCount_of_eq mem hn]
  · have h' : ¬ ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        ok n := by rw [hc]; exact h
    unfold rowCount; simp only [h, h', ↓reduceDIte]

theorem owedPlaces_congr {s s' : Tcp M Bf Rn Rw Ow} (ho : s'.owed = s.owed) :
    owedPlaces mem s' = owedPlaces mem s := by
  unfold owedPlaces; rw [ho]

/-- The row count, the owed places and the rows' capacities kept. -/
theorem Fixed.of_owed {s₁ s s' : Tcp M Bf Rn Rw Ow} (p : Fixed mem s₁ s)
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (ho : owedPlaces mem s' = owedPlaces mem s)
    (ht : placeTicks mem s'.rows =
      placeTicks mem s.rows) : Fixed mem s₁ s' :=
  ⟨(rowCount_congr hc).trans p.rows, ho.trans p.owed, ht.trans p.ticks⟩

/-- **The frame of `Fixed`**: the row count, the owed arena and the rows'
capacities kept. -/
theorem Fixed.of_frame {s₁ s s' : Tcp M Bf Rn Rw Ow} (p : Fixed mem s₁ s)
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (ho : s'.owed = s.owed)
    (ht : placeTicks mem s'.rows =
      placeTicks mem s.rows) : Fixed mem s₁ s' :=
  p.of_owed hc (owedPlaces_congr ho) ht

/-- Two tables of one count whose rows agree in capacity, place by place. -/
theorem placeTicks_congr {t t' : Rw}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t)
    (agree : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n →
      ∀ u : Usize, u.val < n.val → ∃ o o',
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok o ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u = ok o' ∧
        o.map (capTicks mem) = o'.map (capTicks mem)) :
    placeTicks mem t' = placeTicks mem t := by
  have counts : TcpLayerTopTimersBurst.rowsCount mem t' = TcpLayerTopTimersBurst.rowsCount mem t := by
    unfold TcpLayerTopTimersBurst.rowsCount
    generalize mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = read at count ⊢
    subst count
    rfl
  funext k
  unfold placeTicks
  rw [counts]
  by_cases read : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n
  · obtain ⟨n, read⟩ := read
    rw [TcpLayerTopTimersBurst.rowsCount_of_eq mem t n read]
    split
    · next inside =>
      let u : Usize := UScalar.ofNatCore k (Nat.lt_trans inside n.hBounds)
      have at_ : u.val = k := UScalar.ofNatCore_val_eq _
      obtain ⟨o, o', before, after, same⟩ := agree n read u (by rw [at_]; exact inside)
      rw [← at_]
      exact rowVal_congr mem t t' (capTicks mem) u before after same
    · rfl
  · have none_ : TcpLayerTopTimersBurst.rowsCount mem t = 0 := by
      unfold TcpLayerTopTimersBurst.rowsCount; exact dite_eq_right read
    rw [none_, ite_eq_right (Nat.not_lt_zero k), ite_eq_right (Nat.not_lt_zero k)]

/-- `row_mut`'s write-back of a row where it read one, or of nothing where it read
nothing, keeps the count. -/
theorem count_back (laws : TcpStorageLaws mem) {t : Rw} {i : Usize}
    {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back))
    (o' : Option (conn.Conn Bf Rn)) (same : o.isSome = o'.isSome) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back o') =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t := by
  cases o with
  | none =>
    cases o' with
    | none => rw [laws.rows.2.2.2 t i back hmut]
    | some _ => cases same
  | some c =>
    cases o' with
    | none => cases same
    | some c' => exact (laws.rows.2.1 t i c back hmut c').1

/-- A row written back where `row_mut` read one keeps the count. -/
theorem count_some (laws : TcpStorageLaws mem) {t : Rw} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back))
    (row' : conn.Conn Bf Rn) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row')) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t :=
  count_back laws hmut (some row') rfl

/-- Nothing written back where `row_mut` read nothing keeps the count. -/
theorem count_none (laws : TcpStorageLaws mem) {t : Rw} {i : Usize}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back none) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t :=
  count_back laws hmut none rfl

/-- `row_mut`'s write-back of nothing where it read nothing, or of a row with
the send buffer storage of the row it read, keeps `placeTicks`. -/
theorem ticks_back (laws : TcpStorageLaws mem) {t : Rw} {i : Usize}
    {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back))
    (o' : Option (conn.Conn Bf Rn)) (same : o.map (capTicks mem) = o'.map (capTicks mem)) :
    placeTicks mem (back o') =
      placeTicks mem t := by
  cases o with
  | none =>
    cases o' with
    | none => rw [laws.rows.2.2.2 t i back hmut]
    | some _ => cases same
  | some c =>
    cases o' with
    | none => cases same
    | some c' =>
      have hs : capTicks mem c' = capTicks mem c := (Option.some.inj same).symm
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 t i c back hmut c'
      obtain ⟨o0, back0, hrow, hmut0⟩ := laws.rows.1 t i
      rw [hmut0] at hmut
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj hmut
      refine placeTicks_congr hcnt fun _ _ u _ => ?_
      rw [hread u]
      by_cases hu : u = i
      · subst hu
        refine ⟨some c, some c', hrow, by simp, ?_⟩
        simp only [Option.map_some, Option.some.injEq]
        exact hs.symm
      · obtain ⟨o1, back1, hrow1, -⟩ := laws.rows.1 t u
        exact ⟨o1, o1, hrow1, by simp [hu, hrow1], rfl⟩

/-- A row written back where `row_mut` read one, with its send buffer
storage, keeps `placeTicks`. -/
theorem ticks_some (laws : TcpStorageLaws mem) {t : Rw} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back))
    {row' : conn.Conn Bf Rn} (hs : row'.send_buffer.storage = row.send_buffer.storage) :
    placeTicks mem (back (some row')) =
      placeTicks mem t :=
  ticks_back laws hmut (some row') (by simp [capTicks, hs])

/-- Nothing written back where `row_mut` read nothing keeps `placeTicks`. -/
theorem ticks_none (laws : TcpStorageLaws mem) {t : Rw} {i : Usize}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back)) :
    placeTicks mem (back none) =
      placeTicks mem t :=
  ticks_back laws hmut none rfl

/-- `as_mut`'s write-back of a slice of the length it read keeps the owed places. -/
theorem owedPlaces_back (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {v v' : Slice fictionet_layer_tcp.Owed} {back : Slice fictionet_layer_tcp.Owed → Ow}
    (hm : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (v, back))
    (hlen : v'.length = v.length) (ho : s'.owed = back v') :
    owedPlaces mem s' = owedPlaces mem s := by
  obtain ⟨v0, back0, hr, hm0, hb⟩ := laws.owed s.owed
  rw [hm0] at hm
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hm
  have hr' : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s'.owed = ok v' := by
    rw [ho]; exact hb v' hlen
  rw [owedPlaces_of_eq mem hr', owedPlaces_of_eq mem hr, hlen]

end TcpLayerNoHangs
