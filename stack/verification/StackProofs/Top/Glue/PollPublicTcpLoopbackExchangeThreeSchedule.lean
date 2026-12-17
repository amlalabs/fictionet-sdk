import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeOpenThree
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop

/-! # Native three-slot bare-IP TCP turn and closed-slot scheduling -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp

open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β}
    {target : Result β} (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]
  exact rest

/-- Scanning the native closed spare row finds no segment and leaves the host
unchanged. The wake value comes from the row's native reset. -/
theorem loopback_three_spare_quiet (host : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (closed : spare.incarnation.state = .Closed) (owes : spare.owes = false)
    (wake : spare.incarnation.timers.wake = seq.FAR) (now : U64) :
    Tcp.offer vecTcpMemory host 2#usize now = ok (none, host) := by
  have read : (loopbackThreeTcpRows r0 r1 spare).slice.val[(2#usize).val]? = some spare := rfl
  have restore : alloc.vec.Vec.mk ((loopbackThreeTcpRows r0 r1 spare).slice.set_opt
      2#usize (some spare)) = loopbackThreeTcpRows r0 r1 spare := rfl
  rw [TcpEffect.Tcp.offer_eq, rows, loopback_vec_row_mut, Std.bind_ok, Std.uncurry_apply_pair, read]
  simp [TcpLayerTier1.offerWakeActive, closed, owes, wake, restore]
  cases host
  cases rows
  rfl

private theorem choose_len_three_start (host : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : Usize) (current : host.turn = turn) (within : turn < 3#usize) :
    Tcp.choose_len vecTcpMemory host 0#u64 =
      TcpEffect.Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host 3#usize turn turn := by
  have clock : seq.clock_at 0#u64 = ok 0#u64 := by
    unfold seq.clock_at
    rw [ite_eq_left (by unfold seq.FAR core.num.U64.MAX U64.rMax; decide)]
  have count : tcpRows.count host.rows = ok 3#usize := by
    rw [rows]
    change (do
      let table ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref
        (loopbackThreeTcpRows r0 r1 spare)
      ok table.len) = _
    exact thenOk rfl rfl
  rw [TcpEffect.Tcp.choose_len_eq]
  apply thenOk clock
  rw [owed, deferred]
  rw [ite_eq_right (by decide : ¬ (((0#usize : Usize) > 0#usize) || (0#u8 != 0#u8)) = true)]
  apply thenOk count
  rw [ite_eq_left (by decide : (3#usize : Usize) > 0#usize)]
  apply thenOk (a := turn) (by rw [current, ite_eq_left within])
  rfl

/-- At initial turn zero, a quiet listener leaves the opening client's SYN as
the first segment. -/
theorem loopback_three_choose_client_from_zero
    (host chosen : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = 0#usize) (len : Usize)
    (quiet : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host))
    (client : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (some len, chosen)) :
    Tcp.choose_len vecTcpMemory host 0#u64 = ok (some len, chosen) := by
  rw [choose_len_three_start host r0 r1 spare rows owed deferred 0#usize turn (by decide),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 0#usize 0#usize
      (by decide) (by decide)]
  apply thenOk2 quiet
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  apply thenOk (a := 1#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_right (by decide : ¬ (1#usize : Usize) = 0#usize),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 0#usize 1#usize
      (by decide) (by decide)]
  exact thenOk2 client rfl

/-- After client output advances the native turn to 2, the scheduler examines
the original closed spare and wraps to the server at row 0. -/
theorem loopback_three_choose_server_from_spare
    (host chosen : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = 2#usize) (len : Usize)
    (closed : spare.incarnation.state = .Closed) (owes : spare.owes = false)
    (wake : spare.incarnation.timers.wake = seq.FAR)
    (server : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (some len, chosen)) :
    Tcp.choose_len vecTcpMemory host 0#u64 = ok (some len, chosen) := by
  rw [choose_len_three_start host r0 r1 spare rows owed deferred 2#usize turn (by decide),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 2#usize 2#usize
      (by decide) (by decide)]
  apply thenOk2 (loopback_three_spare_quiet host r0 r1 spare rows closed owes wake 0#u64)
  apply thenOk (StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl)
  apply thenOk (a := 0#usize) (by rw [ite_eq_left rfl])
  rw [ite_eq_right (by decide : ¬ (0#usize : Usize) = 2#usize),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 2#usize 0#usize
      (by decide) (by decide)]
  exact thenOk2 server rfl

/-- With turn one, the client's next segment is selected before examining the
spare slot. -/
theorem loopback_three_choose_client_from_one
    (host chosen : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = 1#usize) (len : Usize)
    (client : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (some len, chosen)) :
    Tcp.choose_len vecTcpMemory host 0#u64 = ok (some len, chosen) := by
  rw [choose_len_three_start host r0 r1 spare rows owed deferred 1#usize turn (by decide),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 1#usize 1#usize
      (by decide) (by decide)]
  exact thenOk2 client rfl

/-- The quiet scan starting from the closed spare follows slots 2, 0, 1 and
returns to turn 2 without changing any row. -/
theorem loopback_three_choose_quiet_from_spare
    (host : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = 2#usize)
    (closed : spare.incarnation.state = .Closed) (owes : spare.owes = false)
    (wake : spare.incarnation.timers.wake = seq.FAR)
    (server : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host))
    (client : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (none, host)) :
    Tcp.choose_len vecTcpMemory host 0#u64 = ok (none, { host with prepared := .Nothing }) := by
  rw [choose_len_three_start host r0 r1 spare rows owed deferred 2#usize turn (by decide),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 2#usize 2#usize
      (by decide) (by decide)]
  apply thenOk2 (loopback_three_spare_quiet host r0 r1 spare rows closed owes wake 0#u64)
  apply thenOk (StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl)
  apply thenOk (a := 0#usize) (by rw [ite_eq_left rfl])
  rw [ite_eq_right (by decide : ¬ (0#usize : Usize) = 2#usize),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 2#usize 0#usize
      (by decide) (by decide)]
  apply thenOk2 server
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  apply thenOk (a := 1#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_right (by decide : ¬ (1#usize : Usize) = 2#usize),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 2#usize 1#usize
      (by decide) (by decide)]
  apply thenOk2 client
  apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  apply thenOk (a := 2#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_left rfl]

/-- The quiet scan starting from slot 1 examines the original closed spare
before returning to slot 0, preserving the full table. -/
theorem loopback_three_choose_quiet_from_one
    (host : AppVecTcpHost) (r0 r1 spare : LoopbackTcpRow)
    (rows : host.rows = loopbackThreeTcpRows r0 r1 spare)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = 1#usize)
    (closed : spare.incarnation.state = .Closed) (owes : spare.owes = false)
    (wake : spare.incarnation.timers.wake = seq.FAR)
    (server : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host))
    (client : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (none, host)) :
    Tcp.choose_len vecTcpMemory host 0#u64 = ok (none, { host with prepared := .Nothing }) := by
  rw [choose_len_three_start host r0 r1 spare rows owed deferred 1#usize turn (by decide),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 1#usize 1#usize
      (by decide) (by decide)]
  apply thenOk2 client
  apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  apply thenOk (a := 2#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_right (by decide : ¬ (2#usize : Usize) = 1#usize),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 1#usize 2#usize
      (by decide) (by decide)]
  apply thenOk2 (loopback_three_spare_quiet host r0 r1 spare rows closed owes wake 0#u64)
  apply thenOk (StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl)
  apply thenOk (a := 0#usize) (by rw [ite_eq_left rfl])
  rw [ite_eq_right (by decide : ¬ (0#usize : Usize) = 1#usize),
    TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host 3#usize 1#usize 0#usize
      (by decide) (by decide)]
  apply thenOk2 server
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  apply thenOk (a := 1#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_left rfl]

#print axioms loopback_three_spare_quiet
#print axioms loopback_three_choose_client_from_zero
#print axioms loopback_three_choose_server_from_spare
#print axioms loopback_three_choose_client_from_one
#print axioms loopback_three_choose_quiet_from_spare
#print axioms loopback_three_choose_quiet_from_one

end StackGlue.Poll
