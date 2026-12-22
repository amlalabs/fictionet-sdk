import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.OfferAfterTick
import FictionetLayerTcp.Groups.Tcp_offer

/-! # `Tcp::offer` on two hosts whose tables differ in one row's path MSS

It reads the row's timers, `owes`, reset and state, never its path MSS,
and plans it (`plan_row`) or hands it to `offer_after_tick` or
`offer_reset`: on the two hosts it answers alike.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem offer_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (j : Usize) (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.offer mem s j now) (Tcp.offer mem { s with rows := t' } j now) := by
  unfold Tcp.offer
  rel_run mem at_ pm

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (offer_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _ _) (fun _ _ _ _ => ?_));
        rows_close))

end TcpLayerPrepareFrame
