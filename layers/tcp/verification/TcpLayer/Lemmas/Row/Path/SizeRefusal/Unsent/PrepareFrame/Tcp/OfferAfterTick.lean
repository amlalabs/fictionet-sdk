import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.OfferReset
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.plan_row
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.tick_if_not_deferred
import FictionetLayerTcp.Groups.tick_if_not_deferred
import FictionetLayerTcp.Groups.Tcp_offer_after_tick

/-! # `Tcp::offer_after_tick` on two hosts whose tables differ in one row's path MSS

It ticks the row (`tick_if_not_deferred`), writes it back, reads it again
and plans it (`plan_row`); none of them reads the path MSS, so on the two
hosts it answers alike.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem offer_after_tick_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (j : Usize) (now eff : U64) :
    RelOk (PairR mem at_ pm) (Tcp.offer_after_tick mem s j now eff)
      (Tcp.offer_after_tick mem { s with rows := t' } j now eff) := by
  unfold Tcp.offer_after_tick
  rel_run mem at_ pm

macro_rules
  | `(tactic| rel_call $mm $ix $pm) => `(tactic|
      ((refine offer_after_tick_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _ _ _); rows_close))

end TcpLayerPrepareFrame
