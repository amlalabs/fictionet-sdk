import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Sim
import FictionetLayerTcp.Groups.seq_clock_at
import FictionetLayerTcp.Groups.Tcp_owe_with_ts
import FictionetLayerTcp.Groups.Tcp_step_clock

/-! # Host steps that leave the row table alone

`Tcp::step_clock`, `Tcp::queue_owed` and `Tcp::owe_with_ts` read and write
the clock and the owed queue, never the row table: on two hosts that differ
only in their tables they answer alike.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem step_clock_rel {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.step_clock mem s now) (Tcp.step_clock mem { s with rows := t' } now) := by
  unfold Tcp.step_clock
  rel_run mem at_ pm

theorem queue_owed_rel {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (owed : Owed) :
    RelOk (PairR mem at_ pm) (Tcp.queue_owed mem s owed) (Tcp.queue_owed mem { s with rows := t' } owed) := by
  unfold Tcp.queue_owed
  rel_run mem at_ pm

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (queue_owed_rel (at_ := $ix) (pm := $pm) $mm _ _ ?_ _) (fun _ _ _ _ => ?_)); rows_close))

theorem owe_with_ts_rel {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') (ends : conn.Ends) (reply : arrive.Reply) (tos : U8)
    (hop_limit : Option U8) (ts_present : Bool) (ts_val ts_ecr : U32) :
    RelOk (HostPath mem at_ pm)
      (Tcp.owe_with_ts mem s ends reply tos hop_limit ts_present ts_val ts_ecr)
      (Tcp.owe_with_ts mem { s with rows := t' } ends reply tos hop_limit ts_present ts_val ts_ecr) := by
  unfold Tcp.owe_with_ts
  rel_run mem at_ pm

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (step_clock_rel (at_ := $ix) (pm := $pm) $mm _ _ ?_ _) (fun _ _ _ _ => ?_)); rows_close))

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_host $mm (owe_with_ts_rel (at_ := $ix) (pm := $pm) $mm _ _ ?_ _ _ _ _ _ _ _) (fun _ _ _ => ?_)); rows_close))

end TcpLayerPrepareFrame
