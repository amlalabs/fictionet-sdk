import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Walk

/-! # The frame of `Fixed`

`Fixed mem s₁ s`: the host `s` has the row count and the owed places of
`s₁`. The rows are written only through `row_mut`, whose write-back of a row
where it read one, or of nothing where it read nothing, keeps the count
(`RowsLawful`: `count_back`, `count_some`, `count_none`); the owed arena only
through `as_mut`, whose write-back of a slice of the length it read keeps the
places `as_ref` reads (`SliceLawful`: `owedPlaces_back`).

* `Fixed.of_frame`: the row count and the owed arena kept;
* `Fixed.of_owed`: the row count kept, the owed places kept;
* `fixed_walk`: walks a call's `do` block to its exits, each the host the
  fact is about with at most a row written back (`fixed_close`). -/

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

/-- The row count and the owed places kept. -/
theorem Fixed.of_owed {s₁ s s' : Tcp M Bf Rn Rw Ow} (p : Fixed mem s₁ s)
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (ho : owedPlaces mem s' = owedPlaces mem s) : Fixed mem s₁ s' :=
  ⟨(rowCount_congr hc).trans p.1, ho.trans p.2⟩

/-- **The frame of `Fixed`**: the row count and the owed arena kept. -/
theorem Fixed.of_frame {s₁ s s' : Tcp M Bf Rn Rw Ow} (p : Fixed mem s₁ s)
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (ho : s'.owed = s.owed) : Fixed mem s₁ s' :=
  p.of_owed hc (owedPlaces_congr ho)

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

set_option hygiene false in
/-- Close an exit of a walk: the state is the host `hq` is about, with at most
a row written back where `row_mut` read it (a hypothesis in context). -/
macro "fixed_close" : tactic => `(tactic| first
  | exact hq
  | exact hq.of_frame rfl rfl
  | exact hq.of_frame (TcpLayerNoHangs.count_some laws (by assumption) _) rfl
  | exact hq.of_frame (TcpLayerNoHangs.count_none laws (by assumption)) rfl
  | exact hq.of_frame (TcpLayerNoHangs.count_back laws (by assumption) _
      (by first | rfl | (subst_vars; rfl))) rfl)

set_option hygiene false in
/-- Walk `h : <do block> = ok r` to its exits and close each with `fixed_close`;
`step` is tried first at every point, for the calls the walk must not enter. -/
macro "fixed_walk_with " step:tacticSeq : tactic => `(tactic| (
  repeat' (first
    | $step
    | (have hp := Library.ok_pair_inj h; obtain ⟨-, rfl⟩ := hp); fixed_close
    | (have hp := Library.ok_inj h; subst hp); fixed_close
    | with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs
    | with_reducible (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (simp only [Aeneas.Std.uncurry_apply_pair] at h)
    | (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs
    | (split at h)
    | (dsimp only at h))))

/-- Walk `h : <do block> = ok r` to its exits and close each with `fixed_close`. -/
macro "fixed_walk" : tactic => `(tactic| fixed_walk_with fail)
