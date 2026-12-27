import TcpLayer.Lemmas.NoHangs.RowSums
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # Clearing deferral marks keeps `mssBudget`

`clear_deferred_mssBudget_eq`: `Tcp::clear_deferred` (lib.rs) leaves every row
as the walk's clear of it (`clear_deferred_spec`), which writes only `owes`
and the cold mask (`walkRow_eq`): each row's state and send MSS are kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersDeferred (walkRow walkRow_eq cleared)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem rowMssBudget_walkRow {B E : Type} (b : Bool) (r : conn.Conn B E) :
    rowMssBudget (walkRow b r) = rowMssBudget r := by
  obtain ⟨o, c, heq⟩ := walkRow_eq b r
  rw [heq]
  rfl

theorem clear_deferred_mssBudget_eq
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hc' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrows' : ∀ i row', SlotSome mem (cleared s t') i row' ↔
      ∃ row, SlotSome mem s i row ∧
        row' = walkRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row) :
    mssBudget mem (cleared s t') = mssBudget mem s := by
  set b := (s.deferred_mask &&& DEFERRED_ROWS) != 0#u8
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n :=
    hc'.trans hcnt
  change sumRows mem t' rowMssBudget = sumRows mem s.rows rowMssBudget
  apply TcpLayerNoHangs.sumRows_congr mem s.rows t' _ n hcnt hcnt'
  intro u hu
  obtain ⟨o, _, ho, _⟩ := hRows.1 s.rows u
  obtain ⟨o', _, ho', _⟩ := hRows.1 t' u
  refine ⟨o, o', ho, ho', ?_⟩
  cases o with
  | some r =>
    obtain ⟨_, _, _, hr'⟩ := (hrows' u (walkRow b r)).2 ⟨r, ⟨n, hcnt, hu, ho⟩, rfl⟩
    have e : o' = some (walkRow b r) := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u = _ at hr'
      rw [ho'] at hr'
      exact ok_inj hr'
    subst e
    simp only [Option.map_some, rowMssBudget_walkRow]
  | none =>
    cases o' with
    | none => rfl
    | some r' =>
      exfalso
      obtain ⟨_, ⟨_, _, _, hr0⟩, _⟩ := (hrows' u r').1 ⟨n, hcnt', hu, ho'⟩
      rw [ho] at hr0
      cases ok_inj hr0

end TcpLayerTopTimersBurst
