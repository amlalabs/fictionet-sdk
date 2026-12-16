import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # Scheduling the first data packet and the actual quiet scan that follows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem bindOneOk {α β : Type} {run : Result α} {a : α} {f : α → Result β}
    {target : Result β} (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem bindPairOk {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]
  exact rest

/-- The first scan begins at the native turn for each table size. -/
def loopbackEchoClientTurn (extra : Option LoopbackTcpRow) : Usize :=
  match extra with | none => 0#usize | some _ => 2#usize

private def scanCount (extra : Option LoopbackTcpRow) : Usize :=
  match extra with | none => 2#usize | some _ => 3#usize

private theorem choose_start (host : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf r0 r1 extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = loopbackEchoClientTurn extra) :
    Tcp.choose_len vecTcpMemory host 0#u64 = Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host (scanCount extra)
      (loopbackEchoClientTurn extra) (loopbackEchoClientTurn extra) := by
  have clock : seq.clock_at 0#u64 = ok 0#u64 := by
    unfold seq.clock_at
    rw [ite_eq_left (by unfold seq.FAR core.num.U64.MAX U64.rMax; decide)]
  have count : tcpRows.count host.rows = ok (scanCount extra) := by
    rw [rows]
    exact loopbackTcpRowsOf_count r0 r1 extra
  have positive : scanCount extra > 0#usize := by
    cases extra with
    | none => decide
    | some _ => change (3#usize : Usize) > 0#usize; decide
  have startsInside : loopbackEchoClientTurn extra < scanCount extra := by
    cases extra with
    | none => decide
    | some _ => change (2#usize : Usize) < 3#usize; decide
  rw [TcpEffect.Tcp.choose_len_eq]
  apply bindOneOk clock
  rw [owed, deferred, ite_eq_right (by decide : ¬ (((0#usize : Usize) > 0#usize) || (0#u8 != 0#u8)) = true)]
  apply bindOneOk count
  rw [ite_eq_left positive]
  exact bindOneOk (by rw [turn, ite_eq_left startsInside]) rfl

private theorem walk_quiet (host : AppVecTcpHost) (count start cursor next step : Usize)
    (startIn : start.val < count.val) (cursorIn : cursor.val < count.val)
    (call : Tcp.offer vecTcpMemory host cursor 0#u64 = ok (none, host))
    (increment : cursor + 1#usize = ok next) (advance : (if next = count then 0#usize else next) = step) :
    Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host count start cursor =
      if step = start then ok (none, { host with prepared := .Nothing })
      else Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host count start step := by
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host count start cursor startIn cursorIn]
  apply bindPairOk call
  apply bindOneOk increment
  apply bindOneOk (a := step)
  · split <;> simp_all
  · rfl

private theorem walk_chosen (host chosen : AppVecTcpHost) (count start cursor len : Usize)
    (startIn : start.val < count.val) (cursorIn : cursor.val < count.val)
    (call : Tcp.offer vecTcpMemory host cursor 0#u64 = ok (some len, chosen)) :
    Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host count start cursor = ok (some len, chosen) := by
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 host count start cursor startIn cursorIn]
  exact bindPairOk call rfl

/-- The first native scan skips the quiet server and optional spare, then visits slot 1. -/
theorem loopback_echo_choose_client (host chosen : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = loopbackEchoClientTurn extra)
    (serverQuiet : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host))
    (spareQuiet : extra.isSome = true → Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host))
    (len : Usize) (clientCall : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (some len, chosen)) :
    Tcp.choose_len vecTcpMemory host 0#u64 = ok (some len, chosen) := by
  rw [choose_start host server client extra rows owed deferred turn]
  cases extra with
  | none =>
    change Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host 2#usize 0#usize 0#usize = _
    rw [walk_quiet host 2#usize 0#usize 0#usize 1#usize 1#usize (by decide) (by decide)
      serverQuiet (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) (by decide), ite_eq_right (by decide)]
    exact walk_chosen host chosen 2#usize 0#usize 1#usize len (by decide) (by decide) clientCall
  | some spare =>
    change Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host 3#usize 2#usize 2#usize = _
    rw [walk_quiet host 3#usize 2#usize 2#usize 3#usize 0#usize (by decide) (by decide)
      (spareQuiet rfl) (StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl) (by decide), ite_eq_right (by decide),
      walk_quiet host 3#usize 2#usize 0#usize 1#usize 1#usize (by decide) (by decide)
        serverQuiet (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) (by decide), ite_eq_right (by decide)]
    exact walk_chosen host chosen 3#usize 2#usize 1#usize len (by decide) (by decide) clientCall

/-- The same visited slots produce a quiet native prepare after the data emission. -/
theorem loopback_echo_prepare_after_client (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (turn : host.turn = loopbackEchoClientTurn extra) (prepared : host.prepared = .Nothing)
    (serverQuiet : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host))
    (spareQuiet : extra.isSome = true → Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host))
    (clientQuiet : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (none, host)) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
      ok (none, host) := by
  have choose : Tcp.choose_len vecTcpMemory host 0#u64 = ok (none, { host with prepared := .Nothing }) := by
    rw [choose_start host server client extra rows owed deferred turn]
    cases extra with
    | none =>
      change Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host 2#usize 0#usize 0#usize = _
      rw [walk_quiet host 2#usize 0#usize 0#usize 1#usize 1#usize (by decide) (by decide)
        serverQuiet (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) (by decide), ite_eq_right (by decide),
        walk_quiet host 2#usize 0#usize 1#usize 2#usize 0#usize (by decide) (by decide)
          clientQuiet (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) (by decide), ite_eq_left rfl]
    | some spare =>
      change Tcp.chooseLenWalk₁ vecTcpMemory 0#u64 host 3#usize 2#usize 2#usize = _
      rw [walk_quiet host 3#usize 2#usize 2#usize 3#usize 0#usize (by decide) (by decide)
        (spareQuiet rfl) (StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl) (by decide), ite_eq_right (by decide),
        walk_quiet host 3#usize 2#usize 0#usize 1#usize 1#usize (by decide) (by decide)
          serverQuiet (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) (by decide), ite_eq_right (by decide),
        walk_quiet host 3#usize 2#usize 1#usize 2#usize 2#usize (by decide) (by decide)
          clientQuiet (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) (by decide), ite_eq_left rfl]
  rw [TcpEffect.Tcp.layer_prepare_eq]
  apply bindPairOk choose
  have restore : ({ host with prepared := .Nothing } : AppVecTcpHost) = host := by rw [← prepared]
  rw [restore]

#print axioms loopback_echo_choose_client
#print axioms loopback_echo_prepare_after_client

end StackGlue.Poll
