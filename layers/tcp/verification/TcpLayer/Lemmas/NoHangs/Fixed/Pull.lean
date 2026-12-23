import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Lemmas.Close.Pull

/-! # `pull` keeps the rows' share of `tcpTicks`

`pull_report` walks the rows, unmarking a pending row that holds no report
(`skim`), and takes the first report it finds (`take_report`, which changes
the row's reports alone). Neither touches a send buffer, so the rows keep
their capacities: `placeTicks_skimmed`, `loopOut_ticks`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopClosePull

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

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

theorem loopOut_ticks (laws : TcpStorageLaws mem) {t t' : Rw} {b b' : Bool} {count at_ : Usize}
    {p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)}
    (out : LoopOut mem t b count at_ p t' b') :
    placeTicks mem t' =
      placeTicks mem t := by
  rcases out with ⟨-, -, hs⟩ | ⟨i, r, rep, rs, tr, hlo, hic, hs, hr, -, -, -, hct, hrow', -, -⟩
  · exact placeTicks_skimmed laws hs
  · rw [← placeTicks_skimmed laws hs]
    refine placeTicks_congr hct fun _ _ u _ => ?_
    obtain ⟨o, _, hrow, -⟩ := laws.rows.1 tr u
    by_cases hu : u = i
    · subst hu
      have htr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr u =
          ok (some r) := by
        rw [(hs.2 u).2 (by omega)]; exact hr
      refine ⟨some r, some { r with reports := rs }, htr, by rw [hrow' u]; simp, rfl⟩
    · exact ⟨o, o, hrow, by rw [hrow' u]; simp only [hu, ↓reduceIte]; exact hrow, rfl⟩

end TcpLayerNoHangs
