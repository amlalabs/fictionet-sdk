import TcpLayer.Lemmas.SameRows.TakeGeneral
import TcpLayer.Lemmas.SameRows.TakePredicted
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.Take

/-! Native TCP receive congruence across row-agreeing tables (`RowsAgree`) for
`take_unfiled` and `take`.

Every theorem preserves the exact returned answer, every non-row field of `Tcp`
(all 18 non-row fields including `flows`, `too_big`, `owed` FIFO, cookie state,
`reports_owed`, and `device_mtu`), and `RowsAgree` on the
returned row tables, requiring only `RowsLawful rowOps` (with `TcpStorageLaws`
convenience wrappers via `laws.rows`) and zero row extensionality.

Separable boundary outside this module: `.Upward (.Error _ _)` (`Tcp.report`,
ICMP-only error handling), which is handled separately from unicast segment
arrival. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpLayerSameRows

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local macro "peel_all " r:ident : tactic =>
  `(tactic| repeat (refine step_bind_rows $r (fun _ $r => ?_); try dsimp only at $r ⊢))

/-- `Tcp.take_unfiled` scans via `find_for`, attempts `take_predicted` and
`file`, and falls back to `take_general_looked` with `.Missing` or `.Found at_`. -/
theorem tcp_take_unfiled_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {traffic : U8} {now : U64} {mtu : U32} {ans : Arrived}
    (run : Tcp.take_unfiled tcp host network bytes syns traffic now mtu = ok (ans, next)) :
    ∃ written,
      Tcp.take_unfiled tcp { host with rows := other } network bytes syns traffic now mtu =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at run ⊢
  peel_all run
  obtain ⟨found, hFind, run⟩ := Library.bind_ok_inv run
  rw [tcp_find_for_rows same hFind, bind_ok]
  cases found with
  | none =>
    dsimp only at run ⊢
    exact tcp_take_general_looked_rows law same run
  | some at_ =>
    dsimp only at run ⊢
    obtain ⟨⟨opt, mid⟩, hPred, run⟩ := Library.bind_ok_inv run
    obtain ⟨midRows, hPredOther, hMidAgree⟩ := tcp_take_predicted_rows law same hPred
    rw [hPredOther, bind_ok]
    simp only [uncurry_apply_pair] at run ⊢
    cases opt with
    | none =>
      exact tcp_take_general_looked_rows law hMidAgree run
    | some taken =>
      dsimp only at run ⊢
      peel_all run
      refine step_ite_rows run (fun run => ?_) (fun run => ?_)
      · peel_all run
        obtain ⟨filed, hF, run⟩ := Library.bind_ok_inv run
        obtain ⟨hFOther, hFiledAgree⟩ := tcp_file_rows hMidAgree hF
        rw [hFOther, bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨midRows, rfl, hFiledAgree⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨midRows, rfl, hMidAgree⟩

/-- `Tcp.take` steps the clock, checks fixed-header fast-path eligibility,
tries `find_filed` + `take_predicted` (or `take_unfiled`), and falls back to
`take_general_looked` on `.Found at_` or `.Unlooked`. -/
theorem tcp_take_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {traffic : U8} {now : U64} {mtu : U32} {ans : Arrived}
    (run : Tcp.take tcp host network bytes syns traffic now mtu = ok (ans, next)) :
    ∃ written,
      Tcp.take tcp { host with rows := other } network bytes syns traffic now mtu =
        ok (ans, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.take_eq] at run ⊢
  obtain ⟨⟨now1, s1⟩, hClk, run⟩ := Library.bind_ok_inv run
  obtain ⟨hClkOther, hClkAgree⟩ := tcp_step_clock_rows same hClk
  rw [hClkOther, bind_ok]
  dsimp only at run ⊢
  refine step_ite_rows run (fun run => ?_) (fun run => ?_)
  · peel_all run
    refine step_ite_rows run (fun run => ?_) (fun run => ?_)
    · obtain ⟨filed, hFind, run⟩ := Library.bind_ok_inv run
      rw [tcp_find_filed_rows hClkAgree hFind, bind_ok]
      cases filed with
      | none =>
        dsimp only at run ⊢
        exact tcp_take_unfiled_rows law hClkAgree run
      | some at_ =>
        dsimp only at run ⊢
        obtain ⟨⟨opt, s2⟩, hPred, run⟩ := Library.bind_ok_inv run
        obtain ⟨s2Rows, hPredOther, hS2Agree⟩ := tcp_take_predicted_rows law hClkAgree hPred
        rw [hPredOther, bind_ok]
        simp only [uncurry_apply_pair] at run ⊢
        cases opt with
        | none =>
          exact tcp_take_general_looked_rows law hS2Agree run
        | some taken =>
          dsimp only at run ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨s2Rows, rfl, hS2Agree⟩
    · exact tcp_take_general_looked_rows law hClkAgree run
  · exact tcp_take_general_looked_rows law hClkAgree run

#print axioms tcp_take_unfiled_rows
#print axioms tcp_take_rows

end TcpLayerSameRows
