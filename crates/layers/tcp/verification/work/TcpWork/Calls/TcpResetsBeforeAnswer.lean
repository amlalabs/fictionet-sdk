import FictionetLayerTcpCounted.Tcp_resets_before_answer
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpWork.Calls.CookieTcpConfirmsCookie
import TcpWork.Calls.TcpFindFiled
import TcpWork.Calls.TcpFindFor
import TcpWork.Calls.TcpFlushResetsFirst
import TcpWork.Calls.TcpResetsFirst
import TcpWork.Hosts.HeldSteps

/-! # The work of `Tcp.resets_before_answer`

The row of the segment found and ticked, and found again if the timers ended its connection; a cookie checked; and two
scans of the `n` rows for the resets that leave before the answer. The rows stay within what a row step costs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {P : conn.Conn Bf Rn → Prop} {n : Std.Usize}
  {F K L : Nat}

private theorem count_eq {t : Rw} {m : Std.Usize}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok m) (held : RowsHeld mem P n t) : m = n :=
  (Library.ok_inj (held.count.symm.trans read)).symm

private theorem flush_held (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) {self s1 : _root_.fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {at_ : Std.Usize}
    {ends : conn.Ends} (held : RowsHeld mem P n self.rows)
    (run : _root_.fictionet_layer_tcp.Tcp.flush_resets_first mem self at_ ends = ok s1) : RowsHeld mem P n s1.rows := by
  refine TcpEffect.flush_resets_first_induct (P := fun t => RowsHeld mem P n t.rows) run
    (fun {a b i} moved held => ?_) held
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem a i b).mp moved with
  | vacant slot => exact held_vacant laws slot held
  | quiet slot => exact held_write laws slot held (held_row laws slot held)
  | owed slot _ owe =>
    have wrote := held_write (row' := TcpLayerFlushRowReset.flushed _) laws slot held
      (rw.parts' (held_row laws slot held) rfl rfl rfl rfl rfl)
    rcases (TcpEffect.owe_with_ts_effect ..).mp owe with _ | _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> exact wrote

variable (self : Tcp M Bf Rn Rw Ow) (now : Std.U64) (endpoints : fictionet_interface_datagrams.DatagramEndpoints)
  (segment : Slice Std.U8)

theorem Tcp.resets_before_answer.work
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) (hh : RowsHeld mem P n self.rows) :
    Bounded (Tcp.resets_before_answer mem self now endpoints segment) (36 * n.val + 1110) := by
  have r_clock := @rule_clock _ _ _ _ _ mem P n
  have r_tick := @rule_tick _ _ _ _ _ mem P n F K L laws rw
  unfold Tcp.resets_before_answer
  bound_walk_some
  all_goals (try held_forward [r_clock, r_tick])
  all_goals (try held_close rw)
  all_goals (try first
    | have same := count_eq ‹_› (Tcp.step_clock_held ‹_› hh)
    | have same := count_eq ‹_› (Tcp.tick_row_for_take_held laws rw ‹_› (Tcp.step_clock_held ‹_› hh)))
  bound_prep
  all_goals scalar_tac

theorem Tcp.resets_before_answer_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) {self s1 : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    {endpoints : fictionet_interface_datagrams.DatagramEndpoints} {segment : Slice Std.U8} {ready : Bool} {c : Nat}
    (run : (Tcp.resets_before_answer mem self now endpoints segment).run = ok ((ready, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  refine TcpEffect.resets_before_answer_keeps (P := fun t => RowsHeld mem P n t.rows) hh (fun held step => ?_)
    (fun held tick => ?_) (flush_held laws rw) ((Tcp.resets_before_answer.erase mem self now endpoints segment _).mpr ⟨c, run⟩)
  · exact Tcp.step_clock_held ((Tcp.step_clock.erase ..).mp step).choose_spec held
  · exact Tcp.tick_row_for_take_held laws rw ((Tcp.tick_row_for_take.erase ..).mp tick).choose_spec held

end fictionet_layer_tcp.Counted
