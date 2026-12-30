import FictionetLayerTcpCounted.Tcp_earliest_near_max_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import TcpWork.Hosts.EarliestNearMax
import FictionetLayerTcpCounted.Tcp_earliest_deferred_loop0

/-! # Rounds of `Tcp.earliest_deferred_loop`

One row a round below `count`: at most nine steps (the row read and its
deadline, `conn.Timers.after_put_off`), and at most one
`output.Conn.plan`, whose work enters as a bound `P` for every row of the
table (the walk reads the rows and changes none). At the
end, `Tcp.earliest_near_max` walks the same table again
(`Tcp.earliest_near_max.work`), so the table's row count is a premise. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.earliest_deferred_loop0_rounds_le
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (i : Std.U64) (t : Clause0_Rows) (t1 : Clause0_Owed) (i1 i2 behind : Std.Usize)
    (a : Array Std.U8 32#usize) (o : Option cookie.CookieCodec) (o1 : Option Std.U64) (cm : Std.U32)
    (i3 : Std.U64) (i4 : Std.Usize) (p : Prepared) (b : output.Built) (b1 b2 : Bool)
    (o2 : Option fictionet_interface_datagrams.TooBig) (mtu : Std.U32) (micros : Std.U64) (i5 : Std.U8) (i6 : Std.U64) (text_untimed : Bool) (i7 : Std.U64)
    (a1 : Array (Array Std.U32 4#usize) 256#usize) (bs : memory.BufferSizes) (time_advanced has_deferred_rows : Bool) (floor : Std.U64)
    (ring_free : Bool)
    (count : Std.Usize) (wake : Std.U64) («at» : Std.Usize) (P : Nat)
    (planWork : ∀ j row,
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some row) →
      ∀ r, Bounded (output.Conn.plan
        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }) P)
    (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
      ok count) :
    Bounded (Tcp.earliest_deferred_loop0 memoryMemoryInst i t t1 i1 i2 behind a o o1 cm i3 i4 p b b1 b2 o2 mtu micros i5
        i6 text_untimed i7 a1 bs time_advanced has_deferred_rows floor ring_free count wake «at»)
      ((count.val - «at».val) * (9 + P) + (2 + count.val * (2 + alive.Conn.idle_on.cost))) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing wake «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.earliest_deferred_loop0]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep : (count.val - «at».val) * (9 + P) = (count.val - nxt.val) * (9 + P) + (9 + P) :=
      Counted.mul_step (9 + P) hnxtv (by scalar_tac)
    have IH : ∀ wake, Bounded (Tcp.earliest_deferred_loop0 memoryMemoryInst i t t1 i1 i2 behind a o o1 cm i3
        i4 p b b1 b2 o2 mtu micros i5 i6 text_untimed i7 a1 bs time_advanced has_deferred_rows floor ring_free count wake nxt)
        ((count.val - nxt.val) * (9 + P) + (2 + count.val * (2 + alive.Conn.idle_on.cost))) :=
      fun wake => ih _ (by scalar_tac) wake nxt rfl
    clear ih
    bound_walk_split
    bound_prep
    all_goals omega
  · bound_walk_split
    bound_prep
    all_goals omega

theorem Tcp.earliest_deferred_loop1_rounds_le
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (i : Std.U64) (t : Clause0_Rows) (t1 : Clause0_Owed) (i1 i2 behind : Std.Usize)
    (a : Array Std.U8 32#usize) (o : Option cookie.CookieCodec) (o1 : Option Std.U64) (cm : Std.U32)
    (i3 : Std.U64) (i4 : Std.Usize) (p : Prepared) (b : output.Built) (b1 b2 : Bool)
    (o2 : Option fictionet_interface_datagrams.TooBig) (mtu : Std.U32) (micros : Std.U64) (i5 : Std.U8) (i6 : Std.U64) (text_untimed : Bool) (i7 : Std.U64)
    (a1 : Array (Array Std.U32 4#usize) 256#usize) (bs : memory.BufferSizes) (time_advanced has_deferred_rows : Bool) (floor : Std.U64)
    (ring_free : Bool)
    (count : Std.Usize) (wake : Std.U64) («at» : Std.Usize) (P : Nat)
    (planWork : ∀ j row,
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some row) →
      ∀ r, Bounded (output.Conn.plan
        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }) P)
    (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
      ok count) :
    Bounded (Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 cm i3 i4 p b b1 b2 o2 mtu micros i5
        i6 text_untimed i7 a1 bs time_advanced has_deferred_rows floor ring_free count wake «at»)
      ((count.val - «at».val) * (9 + P) + (2 + count.val * (2 + alive.Conn.idle_on.cost))) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing wake «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.earliest_deferred_loop1]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep : (count.val - «at».val) * (9 + P) = (count.val - nxt.val) * (9 + P) + (9 + P) :=
      Counted.mul_step (9 + P) hnxtv (by scalar_tac)
    have IH : ∀ wake, Bounded (Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 cm i3
        i4 p b b1 b2 o2 mtu micros i5 i6 text_untimed i7 a1 bs time_advanced has_deferred_rows floor ring_free count wake nxt)
        ((count.val - nxt.val) * (9 + P) + (2 + count.val * (2 + alive.Conn.idle_on.cost))) :=
      fun wake => ih _ (by scalar_tac) wake nxt rfl
    clear ih
    bound_walk_split
    bound_prep
    all_goals omega
  · bound_walk_split
    bound_prep
    all_goals omega

end fictionet_layer_tcp.Counted
