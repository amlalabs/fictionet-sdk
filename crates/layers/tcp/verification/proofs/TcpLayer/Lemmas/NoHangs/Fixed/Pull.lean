import TcpLayer.Lemmas.NoHangs.Fixed.HostKept
import TcpLayer.Lemmas.Close.Pull

/-! # `pull` keeps the row table

`pull_report` walks the rows, unmarking a pending row that holds no report
(`skim`), and takes the first report it finds (`take_report`, which changes
the row's reports alone). Neither touches a send buffer, a mark or a row's ends, so the
table is kept: `TableKept.skimmed`, `TableKept.loopOut`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopClosePull
open TcpLayerSackInv (tablePlaces tablePlaces_of_read)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope}

theorem placeTicks_skimmed (laws : TcpStorageLaws mem) {t t' : Rw} {lo hi : Nat}
    (hs : Skimmed mem t t' lo hi) :
    placeTicks mem t' =
      placeTicks mem t := by
  refine placeTicks_congr hs.1 fun _ _ u _ => ?_
  obtain ⟨o, _, hrow, -⟩ := laws.rows.1 t u
  by_cases hin : lo ≤ u.val ∧ u.val < hi
  · obtain ⟨o', hrow0, -, hrow'⟩ := (hs.2 u).1 hin.1 hin.2
    rw [hrow, ok.injEq] at hrow0
    subst hrow0
    refine ⟨o, skim o, hrow, hrow', ?_⟩
    cases o with
    | none => rfl
    | some r =>
      simp only [skim]
      split <;> rfl
  · exact ⟨o, o, hrow, by rw [(hs.2 u).2 hin]; exact hrow, rfl⟩

/-- A skim changes no scoreboard. -/
private theorem tablePlaces_skimmed {t t' : Rw} {lo hi : Nat}
    (hs : Skimmed mem t t' lo hi) : tablePlaces mem t' = tablePlaces mem t := by
  funext u
  by_cases inside : lo ≤ u.val ∧ u.val < hi
  · obtain ⟨old, before, -, after⟩ := (hs.2 u).1 inside.1 inside.2
    rw [tablePlaces_of_read after, tablePlaces_of_read before]
    cases old with
    | none => rfl
    | some row => dsimp only [skim]; split <;> rfl
  · unfold tablePlaces
    rw [(hs.2 u).2 inside]

theorem TableKept.skimmed (laws : TcpStorageLaws mem) {seat : TcpRowKept.Seat} {t t' : Rw} {lo hi : Nat}
    (hs : Skimmed mem t t' lo hi) : TableKept mem seat t t' := by
  refine ⟨hs.1, placeTicks_skimmed laws hs, tablePlaces_skimmed hs, fun i row' read => ?_⟩
  by_cases inside : lo ≤ i.val ∧ i.val < hi
  · obtain ⟨old, before, -, after⟩ := (hs.2 i).1 inside.1 inside.2
    have same := Library.ok_inj (after.symm.trans read)
    cases old with
    | none => cases same
    | some row =>
      refine ⟨row, before, ?_⟩
      dsimp only [skim] at same
      split at same <;> (obtain rfl := Option.some.inj same; exact ⟨.same rfl rfl, .same rfl, .same rfl⟩)
  · exact ⟨row', ((hs.2 i).2 inside).symm.trans read, .same rfl rfl, id, .same rfl⟩

theorem TableKept.loopOut (laws : TcpStorageLaws mem) {seat : TcpRowKept.Seat} {t t' : Rw} {b b' : Bool} {count at_ : Usize}
    {p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)}
    (out : LoopOut mem t b count at_ p t' b') : TableKept mem seat t t' := by
  rcases out with ⟨-, -, hs⟩ | ⟨i, r, rep, rs, tr, hlo, hic, hs, hr, -, -, -, hct, hrow', -, -⟩
  · exact .skimmed laws hs
  · have htr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr i = ok (.some r) := by
      rw [(hs.2 i).2 (by omega)]; exact hr
    refine (TableKept.skimmed laws hs).trans ⟨hct, placeTicks_congr hct fun _ _ u _ => ?_, funext fun u => ?_,
      fun u row' read => ?_⟩
    · obtain ⟨o, _, hrow, -⟩ := laws.rows.1 tr u
      by_cases hu : u = i
      · subst hu
        exact ⟨.some r, .some { r with reports := rs }, htr, by rw [hrow' u]; simp, rfl⟩
      · exact ⟨o, o, hrow, by rw [hrow' u]; simp only [hu, ↓reduceIte]; exact hrow, rfl⟩
    · by_cases at_ : u = i
      · subst at_
        rw [tablePlaces_of_read ((hrow' u).trans (ite_eq_left rfl)), tablePlaces_of_read htr]
        rfl
      · unfold tablePlaces
        rw [hrow' u, ite_eq_right at_]
    · rw [hrow' u] at read
      split at read
      · next at_ =>
        obtain rfl := Option.some.inj (Library.ok_inj read)
        exact ⟨r, at_ ▸ htr, .same rfl rfl, .same rfl, .same rfl⟩
      · exact ⟨row', read, .same rfl rfl, id, .same rfl⟩

/-- **The trait's `pull` keeps the host.** -/
theorem pull_kept (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64} {n : Usize} {pl}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (p : HostKept mem scope s₁ s) (e : (tcpTakes mem).pull s now = ok (pl, s')) : HostKept mem scope s₁ s' := by
  have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
  change (tcpTakes mem).pull s now = _ at spec
  rw [spec] at e
  split at e
  · obtain ⟨p', t, b', e', out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows
      (if s.clock.val < (TcpLayerStepClock.clockAt now).val then
        { s with clock := TcpLayerStepClock.clockAt now } else s) n
      (by split <;> exact hcnt)
    rw [e'] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have table := TableKept.loopOut (seat := default) laws out
    split at table <;> split <;> exact p.of_frame (table.mono
      ⟨fun _ _ _ => False.elim, False.elim, False.elim, False.elim, False.elim, False.elim⟩)
  · rw [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have := (TcpLayerTopClosePull.quietClock_between s now).1
    exact p.of_frame (.refl s.rows)

end TcpLayerNoHangs
