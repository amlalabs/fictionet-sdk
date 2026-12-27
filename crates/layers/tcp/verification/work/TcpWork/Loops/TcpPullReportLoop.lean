import FictionetLayerTcpCounted.tcp_report_of
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_pull_report_loop

/-! # Rounds of `Tcp.pull_report_loop`

One index a round below `count`: at most `(2 + conn.Conn.take_report.cost + tcp_report_of.cost)`
    steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.pull_report_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type
    _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (b : Bool) (count :
    Std.Usize) («at» : Std.Usize) :
    Bounded (Tcp.pull_report_loop memoryMemoryInst t b count «at») (((count).val - «at».val) * (2 +
        conn.Conn.take_report.cost + tcp_report_of.cost)) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t b «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.pull_report_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t b, Bounded (Tcp.pull_report_loop memoryMemoryInst t b count nxt) (((count).val -
        nxt.val) * (2 + conn.Conn.take_report.cost + tcp_report_of.cost)) :=
      fun t b => ih _ (by scalar_tac) t b nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
