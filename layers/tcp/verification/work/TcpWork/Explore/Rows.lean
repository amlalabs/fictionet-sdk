import FictionetLayerTcp.Groups.Prepared
import StorageLaws
import TcpWork.Explore.Shrinks

/-! # Every row of a table within what a plan reads

`RowsWork R E F S s`: each row of `s`'s table has `RowWork R E F S`. On
lawful rows (`RowsLawful`) a row read for writing is the row read, and
writing a row back changes only its own place: a table whose rows keep
`RowWork` keeps it when one row is written back with `RowWork`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type}

/-- Every row of table `t` has `RowWork R E F S`. -/
def TableWork (mem : memory.Memory M Bf Rn Rw Ow) (R E F S : Nat) (t : Rw) : Prop :=
  ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some row) →
    RowWork R E F S row

/-- Every row of `s`'s table has `RowWork R E F S`. -/
abbrev RowsWork (mem : memory.Memory M Bf Rn Rw Ow) (R E F S : Nat) (s : Tcp M Bf Rn Rw Ow) :
    Prop :=
  TableWork mem R E F S s.rows

variable {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  {R E F S : Nat}

include hRows in
/-- A row read for writing is the row read. -/
theorem row_of_row_mut {t : Rw} {i : Usize} {o : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok o := by
  obtain ⟨o', back', hr, hm'⟩ := hRows.1 t i
  rw [hm] at hm'
  simp only [ok.injEq, Prod.mk.injEq] at hm'
  rw [hr, hm'.1]

include hRows in
/-- A row of a table whose rows keep `RowWork`, read for writing, has it. -/
theorem RowsWork.row_mut {s : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s) {i : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, back)) : RowWork R E F S row :=
  hW i row (row_of_row_mut hRows hm)

include hRows in
/-- Writing back a row with `RowWork` keeps `RowsWork`. -/
theorem RowsWork.back {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s) {i : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, back))
    (hrows : s'.rows = back (some row')) (hrow' : RowWork R E F S row') :
    RowsWork mem R E F S s' := by
  intro j r hj
  obtain ⟨-, hread⟩ := hRows.2.1 s.rows i row back hm row'
  rw [hrows, hread j] at hj
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte, ok.injEq, Option.some.injEq] at hj
    rw [← hj]
    exact hrow'
  · simp only [hji, ↓reduceIte] at hj
    exact hW j r hj

include hRows in
/-- Writing back nothing where there was no row keeps the table. -/
theorem RowsWork.back_none {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s) {i : Usize}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (none, back))
    (hrows : s'.rows = back none) : RowsWork mem R E F S s' := by
  intro j r hj
  rw [hrows, hRows.2.2.2 s.rows i back hm] at hj
  exact hW j r hj

/-- A table with the same rows keeps `RowsWork`. -/
theorem RowsWork.of_rows {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s)
    (hrows : s'.rows = s.rows) : RowsWork mem R E F S s' := by
  intro j r hj
  rw [hrows] at hj
  exact hW j r hj

include hRows in
/-- Writing a row back keeps the table's count. -/
theorem count_back {t : Rw} {i : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row')) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t :=
  (hRows.2.1 t i row back hm row').1

/-- Table `t'` has `t`'s count, and each of its rows shrinks from the row in
the same place of `t`. -/
def TableKeeps (mem : memory.Memory M Bf Rn Rw Ow) (t t' : Rw) : Prop :=
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t ∧
    ∀ j r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = ok (some r') →
      ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∧
        Shrinks r r'

theorem TableKeeps.refl (t : Rw) : TableKeeps mem t t :=
  ⟨rfl, fun _ r' h => ⟨r', h, Shrinks.refl r'⟩⟩

theorem TableKeeps.of_eq {t t' : Rw} (h : t' = t) : TableKeeps mem t t' := by
  subst h
  exact TableKeeps.refl _

theorem TableKeeps.trans {a b c : Rw} (h1 : TableKeeps mem a b) (h2 : TableKeeps mem b c) :
    TableKeeps mem a c := by
  refine ⟨h2.1.trans h1.1, ?_⟩
  intro j r'' hc
  obtain ⟨r', hb, s2⟩ := h2.2 j r'' hc
  obtain ⟨r, ha, s1⟩ := h1.2 j r' hb
  exact ⟨r, ha, s1.trans s2⟩

include hRows in
/-- Writing back a row that shrinks from the row read keeps the table. -/
theorem TableKeeps.back {t : Rw} {i : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (hs : Shrinks row row') :
    TableKeeps mem t (back (some row')) := by
  obtain ⟨hcount, hread⟩ := hRows.2.1 t i row back hm row'
  refine ⟨hcount, ?_⟩
  intro j r hj
  rw [hread j] at hj
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte, ok.injEq, Option.some.injEq] at hj
    subst hji
    exact ⟨row, row_of_row_mut hRows hm, hj ▸ hs⟩
  · simp only [hji, ↓reduceIte] at hj
    exact ⟨r, hj, Shrinks.refl r⟩

include hRows in
/-- Writing back nothing where there was no row keeps the table. -/
theorem TableKeeps.back_none {t : Rw} {i : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (none, back)) : TableKeeps mem t (back none) := by
  rw [hRows.2.2.2 t i back hm]
  exact TableKeeps.refl _

include hRows in
/-- `TableKeeps.back` for a read kept as a pair `p`. -/
theorem TableKeeps.back_pair {t : Rw} {i : Usize}
    {p : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw)} {row row' : conn.Conn Bf Rn}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok p)
    (ho : p.1 = some row) (hs : Shrinks row row') : TableKeeps mem t (p.2 (some row')) := by
  obtain ⟨o, back⟩ := p
  simp only at ho
  subst ho
  exact TableKeeps.back hRows hm hs

include hRows in
/-- `TableKeeps.back_none` for a read kept as a pair `p`. -/
theorem TableKeeps.back_pair_none {t : Rw} {i : Usize}
    {p : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw)}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok p)
    (ho : p.1 = none) : TableKeeps mem t (p.2 none) := by
  obtain ⟨o, back⟩ := p
  simp only at ho
  subst ho
  exact TableKeeps.back_none hRows hm

include hRows in
/-- Writing back the row read keeps the table. -/
theorem TableKeeps.back_pair_self {t : Rw} {i : Usize}
    {p : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw)}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok p) :
    TableKeeps mem t (p.2 p.1) := by
  obtain ⟨o, back⟩ := p
  cases o with
  | none => exact TableKeeps.back_none hRows hm
  | some row => exact TableKeeps.back hRows hm (Shrinks.refl row)

/-- A table of rows with `RowWork` keeps it in a table that keeps it. -/
theorem TableWork.keeps {t t' : Rw} (hT : TableWork mem R E F S t)
    (hk : TableKeeps mem t t') : TableWork mem R E F S t' := by
  intro j r' hj
  obtain ⟨r, hr, hs⟩ := hk.2 j r' hj
  exact (hT j r hr).shrink hs

theorem RowsWork.table {s s' : Tcp M Bf Rn Rw Ow} (hW : RowsWork mem R E F S s)
    (hk : TableKeeps mem s.rows s'.rows) : RowsWork mem R E F S s' :=
  TableWork.keeps hW hk

include hRows in
/-- A row read for writing from a table with `RowWork`, and anything that
shrinks from it, has `RowWork`. -/
theorem TableWork.read {t : Rw} (hT : TableWork mem R E F S t) {i : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (hs : Shrinks row row') : RowWork R E F S row' :=
  (hT i row (row_of_row_mut hRows hm)).shrink hs

include hRows in
/-- `TableWork.read` for a read kept as a pair `p`. -/
theorem TableWork.read_pair {t : Rw} (hT : TableWork mem R E F S t) {i : Usize}
    {p : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw)} {row row' : conn.Conn Bf Rn}
    (hm : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok p)
    (ho : p.1 = some row) (hs : Shrinks row row') : RowWork R E F S row' := by
  obtain ⟨o, back⟩ := p
  simp only at ho
  subst ho
  exact TableWork.read hRows hT hm hs

end fictionet_layer_tcp.Counted

open Lean Meta Elab Tactic in
/-- Close `TableKeeps mem A B` by a chain back from `B` to `A`: a hypothesis
`TableKeeps mem C B` or `B = C`, or `B` a row written back (`back (some r')` or
`back none`) into a table `C` read by `row_mut`, then `TableKeeps mem A C`;
`A` itself ends it. A row written back leaves `Shrinks r r'` to prove. -/
elab "table_chain " hr:ident : tactic => do
  let mut fuel := 24
  while fuel > 0 do
    fuel := fuel - 1
    try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
    let done ← withMainContext do
      let g ← getMainGoal
      let tgt ← whnfR (← instantiateMVars (← g.getType))
      unless tgt.isAppOf ``fictionet_layer_tcp.Counted.TableKeeps do
        throwError "table_chain: not a TableKeeps goal"
      let args := tgt.getAppArgs
      let a := args[args.size - 2]!
      let b := args[args.size - 1]!
      if ← withReducible (isDefEq a b) then
        evalTactic (← `(tactic| exact fictionet_layer_tcp.Counted.TableKeeps.refl _))
        return true
      -- A hypothesis that ends at `b`.
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← whnfR (← instantiateMVars d.type)
        if ty.isAppOf ``fictionet_layer_tcp.Counted.TableKeeps then
          let targs := ty.getAppArgs
          if ← isDefEq targs[targs.size - 1]! b then
            let hstx ← Term.exprToSyntax (mkFVar d.fvarId)
            evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_ $hstx))
            return false
      -- `b` a row written back.
      let bf := b.getAppFn
      if bf.isFVar && b.getAppNumArgs == 1 then
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          let ty := (← instantiateMVars d.type).cleanupAnnotations
          let some (_, _, rhs) := ty.eq? | continue
          unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
          let pr := rhs.getArg! 1
          unless pr.isAppOfArity ``Prod.mk 4 do continue
          unless pr.getArg! 3 == bf do continue
          let hstx ← Term.exprToSyntax (mkFVar d.fvarId)
          let x := b.appArg!
          if x.isAppOfArity ``Option.none 1 then
            evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_
              (fictionet_layer_tcp.Counted.TableKeeps.back_none $hr $hstx)))
          else
            evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_
              (fictionet_layer_tcp.Counted.TableKeeps.back $hr $hstx ?_)))
          return false
      -- `b` a row written back by the back function of a read kept as a pair.
      if b.getAppFn.isConstOf ``Prod.snd && b.getAppNumArgs == 4 then
        let p := b.getArg! 2
        let x := b.getArg! 3
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          let ty := (← instantiateMVars d.type).cleanupAnnotations
          let some (_, _, rhs) := ty.eq? | continue
          unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
          unless rhs.getArg! 1 == p do continue
          let hstx ← Term.exprToSyntax (mkFVar d.fvarId)
          if x.isAppOfArity ``Option.none 1 then
            evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_
              (fictionet_layer_tcp.Counted.TableKeeps.back_pair_none $hr $hstx (by assumption))))
          else if x.isAppOfArity ``Prod.fst 3 then
            evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_
              (fictionet_layer_tcp.Counted.TableKeeps.back_pair_self $hr $hstx)))
          else
            evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_
              (fictionet_layer_tcp.Counted.TableKeeps.back_pair $hr $hstx (by assumption) ?_)))
          return false
      -- An equation `b = c`: a step that keeps the table as it is.
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let some (_, l, _) := (← instantiateMVars d.type).cleanupAnnotations.eq? | continue
        if ← withReducible (isDefEq l b) then
          let hstx ← Term.exprToSyntax (mkFVar d.fvarId)
          evalTactic (← `(tactic| refine fictionet_layer_tcp.Counted.TableKeeps.trans ?_
            (fictionet_layer_tcp.Counted.TableKeeps.of_eq $hstx)))
          return false
      throwError "table_chain: no step from {b} in {← ppGoal g}"
    if done then break
