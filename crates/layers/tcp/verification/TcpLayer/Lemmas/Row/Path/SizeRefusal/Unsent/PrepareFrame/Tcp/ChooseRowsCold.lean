import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Offer
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop

/-! # `Tcp::choose_rows_cold` on two hosts whose tables differ in one row's path MSS

Its loop offers rows (`offer_rel`) until one is chosen or every row was
seen: by induction on the rows left to see, the two hosts answer alike.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem choose_rows_cold_loop_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (now : U64) :
    ∀ (n : Nat) (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (count j seen : Usize),
      count.val - seen.val ≤ n → RowsPath mem at_ pm s.rows t' →
      RelOk (PairR mem at_ pm) (Tcp.choose_rows_cold_loop mem s now count j seen)
        (Tcp.choose_rows_cold_loop mem { s with rows := t' } now count j seen)
  | 0, s, t', count, j, seen, hn, hP => by
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, TcpEffect.Tcp.choose_rows_cold_loop_eq]
    rel_run mem at_ pm
    all_goals (exfalso; usize_omega)
  | n + 1, s, t', count, j, seen, hn, hP => by
    have ih := choose_rows_cold_loop_rel (at_ := at_) (pm := pm) lawful now n
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, TcpEffect.Tcp.choose_rows_cold_loop_eq]
    rel_run mem at_ pm
    all_goals
      refine ih _ _ _ _ _ ?_ ?_
      · usize_omega
      · rows_close

theorem choose_rows_cold_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t')
    (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.choose_rows_cold mem s now)
      (Tcp.choose_rows_cold mem { s with rows := t' } now) := by
  unfold Tcp.choose_rows_cold
  rel_run mem at_ pm
  all_goals
    refine choose_rows_cold_loop_rel mem lawful now _ _ _ _ _ _ (le_refl _) ?_
    rows_close

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (choose_rows_cold_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _)
          (fun _ _ _ _ => ?_)); rows_close))

end TcpLayerPrepareFrame
