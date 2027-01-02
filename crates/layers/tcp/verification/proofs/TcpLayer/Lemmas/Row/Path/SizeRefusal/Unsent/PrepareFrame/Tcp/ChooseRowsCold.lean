import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Offer
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.RowWaits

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

private theorem row_waits_rel {at_ : Usize} {pm : U64} (reply : Bool) (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (j : Usize) :
    RelOk (fun a b => b = a) (if reply then Tcp.row_waits mem s j else ok false)
      (if reply then Tcp.row_waits mem { s with rows := t' } j else ok false) := by
  cases reply with
  | false => exact relOk_ok rfl
  | true =>
    intro waits run
    obtain ⟨row, read, -⟩ := bind_ok_inv' run
    refine ⟨_, TcpEffect.Tcp.row_waits_rows read (hP.row j row read) ?_ run, rfl⟩
    cases row with
    | none => rfl
    | some row => simp only [Option.map_some, slotRow]; split <;> rfl

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      (refine relOk_bind_rel (row_waits_rel (at_ := $ix) (pm := $pm) $mm _ _ _ ?_ _)
          (fun _ _ same => ?_) <;> first | subst same | rows_close))

theorem choose_rows_cold_loop_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (now : U64) (reply : Bool) :
    ∀ (n : Nat) (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (count j seen : Usize),
      count.val - seen.val ≤ n → RowsPath mem at_ pm s.rows t' →
      RelOk (PairR mem at_ pm) (Tcp.choose_rows_cold_loop mem s now reply count j seen)
        (Tcp.choose_rows_cold_loop mem { s with rows := t' } now reply count j seen)
  | 0, s, t', count, j, seen, hn, hP => by
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, TcpEffect.Tcp.choose_rows_cold_loop_eq]
    rel_run mem at_ pm
    all_goals (exfalso; usize_omega)
  | n + 1, s, t', count, j, seen, hn, hP => by
    have ih := choose_rows_cold_loop_rel (at_ := at_) (pm := pm) lawful now reply n
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, TcpEffect.Tcp.choose_rows_cold_loop_eq]
    simp only [TcpEffect.Tcp.coldOffer, TcpEffect.Tcp.coldNext]
    rel_run mem at_ pm
    all_goals
      refine ih _ _ _ _ _ ?_ ?_
      · usize_omega
      · rows_close

theorem choose_rows_cold_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t')
    (now : U64) (reply : Bool) :
    RelOk (PairR mem at_ pm) (Tcp.choose_rows_cold mem s now reply)
      (Tcp.choose_rows_cold mem { s with rows := t' } now reply) := by
  unfold Tcp.choose_rows_cold
  rel_run mem at_ pm
  all_goals
    refine choose_rows_cold_loop_rel mem lawful now _ _ _ _ _ _ _ (le_refl _) ?_
    rows_close

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (choose_rows_cold_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _ _)
          (fun _ _ _ _ => ?_)); rows_close))

end TcpLayerPrepareFrame
