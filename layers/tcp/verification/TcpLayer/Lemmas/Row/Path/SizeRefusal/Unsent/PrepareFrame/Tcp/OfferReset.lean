import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Clock
import FictionetLayerTcp.Groups.Tcp_offer_reset

/-! # `Tcp::offer_reset` on two hosts whose tables differ in one row's path MSS

It reads the row's reset and state, never its path MSS, and writes back the
row with its reset taken: on the two hosts it answers alike.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem offer_reset_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (j : Usize) (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.offer_reset mem s j now) (Tcp.offer_reset mem { s with rows := t' } j now) := by
  unfold Tcp.offer_reset
  rel_run mem at_ pm

macro_rules
  | `(tactic| rel_call $mm $ix $pm) => `(tactic|
      ((refine offer_reset_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _ _); rows_close))

end TcpLayerPrepareFrame
