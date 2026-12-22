import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import StackProofs.Top.Glue.PollPublicNetListenerHeadline
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_leaving
import FictionetStack.Groups.sockets_tcp_icmp_message
import FictionetStack.Groups.sockets_tcp_TcpSockets_settle_pending
import FictionetStack.Groups.sockets_upper_SocketSet_finish_egress_poll
import FictionetStack.Groups.sockets_tcp_TcpSockets_any_leaving_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_one
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_reports

/-! # Bare-IP loopback post-handshake anchor and `finish_egress_poll` helpers

Builds on `PollPublicTcpLoopbackPollRunners` to provide:
1. Concrete `finish_egress_poll` lemmas covering non-pending polls, pending
   polls while slot `0` is still leaving (`LastAck`), and the settling poll
   where slot `0` settles from `Use.Leaving` to `Use.Free` (`pending := false`).
2. Post-handshake `LoopbackTcpEstablishedRowFields`,
   `LoopbackListenerReplenishTail` (supporting both two-row `fullUnarmed` and
   three-row `withRearm` fixtures), and `LoopbackTcpEstablishedPairAnchor`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

/-! ### Concrete `finish_egress_poll` helpers (no-pending, still-leaving, settling) -/

theorem finish_egress_poll_no_pending (ss : AppVecSockets)
    (hTouched : ss.tcp.touched = true) (hRoom : ss.tcp.room_given = false)
    (hPend : ss.tcp.pending = false) :
    sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
      ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported),
        { ss with
          tcp := { ss.tcp with touched := false, called := false, reported := false }
          arrived_changed := false }) := by
  unfold sockets.upper.SocketSet.finish_egress_poll
  rw [hTouched, ite_eq_left rfl]
  apply thenOk2 (a := ss.tcp.epoch) (b := false)
    (by rw [hRoom, ite_eq_right (by decide : ¬ false = true)])
  rw [hPend, ite_eq_right (by decide : ¬ false = true)]
  congr 1; simp [hRoom, hPend]

private theorem pull_reports_quiet (ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (now : U64) (hNoRep : ts.host.reports_owed = false) :
    sockets.tcp.TcpSockets.pull_reports vecTcpSocketsMemory ts now = ok (false, ts) := by
  unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  rw [hNoRep]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]

private theorem vec_tcp_leaving_eq
    (ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (at_ : Usize) {e : sockets.TcpEntry} (hAt : ts.entries.val[at_.val]? = some e) :
    sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts at_ =
      ok (match e.state with | .Leaving => true | _ => false) := by
  unfold sockets.tcp.TcpSockets.leaving
  rw [show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice from rfl, Std.bind_ok]
  have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice at_ = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    change ok ts.entries.val[at_.val]? = _; rw [hAt]
  rw [hGet, Std.bind_ok]; dsimp only; cases e.state <;> rfl

private theorem vec_tcp_rows_of_count
    {ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed)} {n : Usize}
    (hCnt : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ts.host.rows = ok n) :
    sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ts = ok n := by
  unfold sockets.tcp.TcpSockets.rows Tcp.memory
  rw [Std.bind_ok]; exact hCnt

/-- List of TCP entries for two-row (`none`) and three-row (`some e2`) fixtures. -/
def loopbackEntriesList (e0 e1 : sockets.TcpEntry) : Option sockets.TcpEntry → List sockets.TcpEntry
  | none => [e0, e1]
  | some e2 => [e0, e1, e2]

/-- Entry count for two-row (`none`) and three-row (`some e2`) fixtures. -/
def loopbackEntriesCount : Option sockets.TcpEntry → Usize
  | none => 2#usize
  | some _ => 3#usize

/-- When `pending = true`, slot `0` is `Use.Leaving` with `Tcp.settle 0 = ok (false, host)`,
no other slot is `Leaving`, and `reports_owed = false`, `finish_egress_poll`
leaves `entries` and `host` unchanged and keeps `pending = true`. -/
theorem finish_egress_poll_leaving_slot0_open (ss : AppVecSockets)
    (e0 e1 : sockets.TcpEntry) (e2Opt : Option sockets.TcpEntry)
    (hTouched : ss.tcp.touched = true) (hRoom : ss.tcp.room_given = false)
    (hPend : ss.tcp.pending = true) (hNoRep : ss.tcp.host.reports_owed = false)
    (hRowCnt : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ss.tcp.host.rows =
      ok (loopbackEntriesCount e2Opt))
    (hEntries : ss.tcp.entries.val = loopbackEntriesList e0 e1 e2Opt)
    (hE0 : e0.state = .Leaving) (hE1 : e1.state ≠ .Leaving)
    (hE2 : ∀ e2, e2Opt = some e2 → e2.state ≠ .Leaving)
    (hSettle0 : Tcp.settle vecTcpMemory ss.tcp.host 0#usize = ok (false, ss.tcp.host)) :
    sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
      ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported),
        { ss with
          tcp := { ss.tcp with
            touched := false, called := false, reported := false, pending := true }
          arrived_changed := false }) := by
  let ts0 := { ss.tcp with touched := false, called := false, reported := false }
  have hAt0 : ss.tcp.entries.val[0]? = some e0 := by rw [hEntries]; cases e2Opt <;> rfl
  have hAt1 : ss.tcp.entries.val[1]? = some e1 := by rw [hEntries]; cases e2Opt <;> rfl
  have hLeav0 : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts0 0#usize = ok true := by
    rw [vec_tcp_leaving_eq ts0 0#usize hAt0, hE0]
  have hLeav1 : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts0 1#usize = ok false := by
    rw [vec_tcp_leaving_eq ts0 1#usize hAt1]
    cases hS : e1.state with | Leaving => exact (hE1 hS).elim | Free => rfl | Named => rfl
  have hRowsLen : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ts0 = ok (loopbackEntriesCount e2Opt) :=
    vec_tcp_rows_of_count hRowCnt
  have hSettle0' : Tcp.settle vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts0.host 0#usize =
      ok (false, ts0.host) := hSettle0
  have hAny : sockets.tcp.TcpSockets.any_leaving vecTcpSocketsMemory ts0 = ok true := by
    unfold sockets.tcp.TcpSockets.any_leaving
    rw [hRowsLen, Std.bind_ok, sockets.tcp.TcpSockets.any_leaving_loop]
    rcases e2Opt with _ | e2
    · rw [show loopbackEntriesCount none = 2#usize from rfl,
        ite_eq_left (by decide : (0#usize : Usize) < 2#usize), hLeav0, Std.bind_ok, ite_eq_left rfl]
    · rw [show loopbackEntriesCount (some e2) = 3#usize from rfl,
        ite_eq_left (by decide : (0#usize : Usize) < 3#usize), hLeav0, Std.bind_ok, ite_eq_left rfl]
  have hSweep : sockets.tcp.TcpSockets.sweep_leaving vecTcpSocketsMemory ts0 ts0.now = ok (false, ts0) := by
    unfold sockets.tcp.TcpSockets.sweep_leaving
    rw [pull_reports_quiet ts0 ts0.now hNoRep, Std.bind_ok, Std.uncurry_apply_pair,
      hRowsLen, Std.bind_ok]
    rcases e2Opt with _ | e2
    · rw [show loopbackEntriesCount none = 2#usize from rfl,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize),
        hLeav0, Std.bind_ok, ite_eq_left rfl, hSettle0',
        Std.bind_ok, Std.uncurry_apply_pair, ite_eq_right (by decide : ¬ false = true),
        Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair,
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
        Std.bind_ok, sockets.tcp.TcpSockets.sweep_leaving_loop,
        ite_eq_left (by decide : (1#usize : Usize) < 2#usize), hLeav1, Std.bind_ok,
        ite_eq_right (by decide : ¬ false = true), Std.bind_ok, Std.uncurry_apply_pair,
        StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)]
    · have hLeav2 : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts0 2#usize = ok false := by
        have hAt2 : ts0.entries.val[2]? = some e2 := by
          change ss.tcp.entries.val[2]? = some e2; rw [hEntries]; rfl
        rw [vec_tcp_leaving_eq ts0 2#usize hAt2]
        cases hS : e2.state with | Leaving => exact (hE2 e2 rfl hS).elim | Free => rfl | Named => rfl
      rw [show loopbackEntriesCount (some e2) = 3#usize from rfl,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (0#usize : Usize) < 3#usize),
        hLeav0, Std.bind_ok, ite_eq_left rfl, hSettle0',
        Std.bind_ok, Std.uncurry_apply_pair, ite_eq_right (by decide : ¬ false = true),
        Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair,
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
        Std.bind_ok, sockets.tcp.TcpSockets.sweep_leaving_loop,
        ite_eq_left (by decide : (1#usize : Usize) < 3#usize), hLeav1, Std.bind_ok,
        ite_eq_right (by decide : ¬ false = true), Std.bind_ok, Std.uncurry_apply_pair,
        StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.sweep_leaving_loop,
        ite_eq_left (by decide : (2#usize : Usize) < 3#usize), hLeav2, Std.bind_ok,
        ite_eq_right (by decide : ¬ false = true), Std.bind_ok, Std.uncurry_apply_pair,
        StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_right (by decide : ¬ (3#usize : Usize) < 3#usize)]
  unfold sockets.upper.SocketSet.finish_egress_poll
  rw [hTouched, ite_eq_left rfl]
  apply thenOk2 (a := ss.tcp.epoch) (b := false)
    (by rw [hRoom, ite_eq_right (by decide : ¬ false = true)])
  rw [hPend, ite_eq_left rfl]
  have hTsEq : ({ ss.tcp with
      touched := false, called := false, reported := false,
      epoch := ss.tcp.epoch, room_given := false } : _) = ts0 := by
    dsimp only [ts0]; rw [hRoom]
  rw [hTsEq]
  unfold sockets.tcp.TcpSockets.settle_pending
  rw [hSweep, Std.bind_ok, Std.uncurry_apply_pair, hAny, Std.bind_ok, ite_eq_left rfl, Std.bind_ok]

/-- Settling poll `finish_egress_poll`: when `pending = true`, slot `0` is
`Use.Leaving` with `Tcp.settle 0 = ok (true, hostReset)`, no other slot is
`Leaving`, `count ≠ 0`, and `reports_owed = false`, `finish_egress_poll` resets
row `0` via `hostReset`, transitions `entries[0].state` to `Use.Free`
(preserving `generation` and `tag`), and clears `pending := false`. -/
theorem finish_egress_poll_leaving_slot0_settles (ss : AppVecSockets)
    (hostReset : AppVecTcpHost) (e0 e1 : sockets.TcpEntry) (e2Opt : Option sockets.TcpEntry)
    (hTouched : ss.tcp.touched = true) (hRoom : ss.tcp.room_given = false)
    (hPend : ss.tcp.pending = true) (hNoRep : ss.tcp.host.reports_owed = false)
    (hCountNz : ss.tcp.count ≠ 0#usize)
    (hRowCnt : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ss.tcp.host.rows =
      ok (loopbackEntriesCount e2Opt))
    (hRowCntReset : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hostReset.rows =
      ok (loopbackEntriesCount e2Opt))
    (hEntries : ss.tcp.entries.val = loopbackEntriesList e0 e1 e2Opt)
    (hE0 : e0.state = .Leaving) (hE1 : e1.state ≠ .Leaving)
    (hE2 : ∀ e2, e2Opt = some e2 → e2.state ≠ .Leaving)
    (hSettle0 : Tcp.settle vecTcpMemory ss.tcp.host 0#usize = ok (true, hostReset)) :
    let e0Free : sockets.TcpEntry := { e0 with state := .Free }
    let entries' : alloc.vec.Vec sockets.TcpEntry :=
      alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 0#usize (some e0Free))
    sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
      ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported),
        { ss with
          tcp := { ss.tcp with
            host := hostReset, entries := entries',
            touched := false, called := false, reported := false, pending := false }
          arrived_changed := false }) ∧
    entries'.val = loopbackEntriesList e0Free e1 e2Opt := by
  intro e0Free entries'
  have hEntries'Val : entries'.val = loopbackEntriesList e0Free e1 e2Opt := by
    show (ss.tcp.entries.slice.set_opt 0#usize (some e0Free)).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    change ss.tcp.entries.val.set 0 e0Free = _
    rw [hEntries]; cases e2Opt <;> rfl
  have hAt0 : ss.tcp.entries.val[0]? = some e0 := by rw [hEntries]; cases e2Opt <;> rfl
  have hAt0' : entries'.val[0]? = some e0Free := by rw [hEntries'Val]; cases e2Opt <;> rfl
  have hAt1' : entries'.val[1]? = some e1 := by rw [hEntries'Val]; cases e2Opt <;> rfl
  let ts0 := { ss.tcp with touched := false, called := false, reported := false }
  let ts1 := { ts0 with host := hostReset, entries := entries' }
  have hLeav0 : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts0 0#usize = ok true := by
    rw [vec_tcp_leaving_eq ts0 0#usize hAt0, hE0]
  have hLeav0' : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts1 0#usize = ok false := by
    rw [vec_tcp_leaving_eq ts1 0#usize hAt0']
  have hLeav1' : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts1 1#usize = ok false := by
    rw [vec_tcp_leaving_eq ts1 1#usize hAt1']
    cases hS : e1.state with | Leaving => exact (hE1 hS).elim | Free => rfl | Named => rfl
  have hRowsLen : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ts0 = ok (loopbackEntriesCount e2Opt) :=
    vec_tcp_rows_of_count hRowCnt
  have hRowsLen1 : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ts1 = ok (loopbackEntriesCount e2Opt) :=
    vec_tcp_rows_of_count hRowCntReset
  have hSettle0' : Tcp.settle vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts0.host 0#usize =
      ok (true, hostReset) := hSettle0
  have hMut0 : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts0.entries.slice 0#usize = ok (some e0, fun y => ts0.entries.slice.set_opt 0#usize y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
    change ok (ss.tcp.entries.val[0]?, _) = _; rw [hAt0]
  have hAny : sockets.tcp.TcpSockets.any_leaving vecTcpSocketsMemory ts1 = ok false := by
    unfold sockets.tcp.TcpSockets.any_leaving
    rw [hRowsLen1, Std.bind_ok]
    rcases e2Opt with _ | e2
    · rw [show loopbackEntriesCount none = 2#usize from rfl,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize),
        hLeav0', Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_left (by decide : (1#usize : Usize) < 2#usize),
        hLeav1', Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)]
    · have hLeav2' : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts1 2#usize = ok false := by
        have hAt2 : ts1.entries.val[2]? = some e2 := by
          change entries'.val[2]? = some e2; rw [hEntries'Val]; rfl
        rw [vec_tcp_leaving_eq ts1 2#usize hAt2]
        cases hS : e2.state with | Leaving => exact (hE2 e2 rfl hS).elim | Free => rfl | Named => rfl
      rw [show loopbackEntriesCount (some e2) = 3#usize from rfl,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_left (by decide : (0#usize : Usize) < 3#usize),
        hLeav0', Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_left (by decide : (1#usize : Usize) < 3#usize),
        hLeav1', Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_left (by decide : (2#usize : Usize) < 3#usize),
        hLeav2', Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.any_leaving_loop, ite_eq_right (by decide : ¬ (3#usize : Usize) < 3#usize)]
  have hSweep : sockets.tcp.TcpSockets.sweep_leaving vecTcpSocketsMemory ts0 ts0.now = ok (true, ts1) := by
    unfold sockets.tcp.TcpSockets.sweep_leaving
    rw [pull_reports_quiet ts0 ts0.now hNoRep, Std.bind_ok, Std.uncurry_apply_pair,
      hRowsLen, Std.bind_ok]
    have hAsMut : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts0.entries =
        ok (ts0.entries.slice, fun s => alloc.vec.Vec.mk s) := rfl
    rcases e2Opt with _ | e2
    · rw [show loopbackEntriesCount none = 2#usize from rfl,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize),
        hLeav0, Std.bind_ok, ite_eq_left rfl, hSettle0',
        Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left rfl, hAsMut, Std.bind_ok,
        Std.uncurry_apply_pair, hMut0, Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only; rw [Std.bind_ok, Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok,
        Std.uncurry_apply_pair, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
      change sockets.tcp.TcpSockets.sweep_leaving_loop vecTcpSocketsMemory ts1 true 2#usize 1#usize = _
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (1#usize : Usize) < 2#usize),
        hLeav1', Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
        Std.uncurry_apply_pair, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)]
    · have hLeav2' : sockets.tcp.TcpSockets.leaving vecTcpSocketsMemory ts1 2#usize = ok false := by
        have hAt2 : ts1.entries.val[2]? = some e2 := by
          change entries'.val[2]? = some e2; rw [hEntries'Val]; rfl
        rw [vec_tcp_leaving_eq ts1 2#usize hAt2]
        cases hS : e2.state with | Leaving => exact (hE2 e2 rfl hS).elim | Free => rfl | Named => rfl
      rw [show loopbackEntriesCount (some e2) = 3#usize from rfl,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (0#usize : Usize) < 3#usize),
        hLeav0, Std.bind_ok, ite_eq_left rfl, hSettle0',
        Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left rfl, hAsMut, Std.bind_ok,
        Std.uncurry_apply_pair, hMut0, Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only; rw [Std.bind_ok, Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok,
        Std.uncurry_apply_pair, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
      change sockets.tcp.TcpSockets.sweep_leaving_loop vecTcpSocketsMemory ts1 true 3#usize 1#usize = _
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (1#usize : Usize) < 3#usize),
        hLeav1', Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
        Std.uncurry_apply_pair, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_left (by decide : (2#usize : Usize) < 3#usize),
        hLeav2', Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
        Std.uncurry_apply_pair, StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl, Std.bind_ok,
        sockets.tcp.TcpSockets.sweep_leaving_loop, ite_eq_right (by decide : ¬ (3#usize : Usize) < 3#usize)]
  refine ⟨?_, hEntries'Val⟩
  unfold sockets.upper.SocketSet.finish_egress_poll
  rw [hTouched, ite_eq_left rfl]
  apply thenOk2 (a := ss.tcp.epoch) (b := false)
    (by rw [hRoom, ite_eq_right (by decide : ¬ false = true)])
  rw [hPend, ite_eq_left rfl]
  have hTsEq : ({ ss.tcp with
      touched := false, called := false, reported := false,
      epoch := ss.tcp.epoch, room_given := false } : _) = ts0 := by
    dsimp only [ts0]; rw [hRoom]
  rw [hTsEq]
  unfold sockets.tcp.TcpSockets.settle_pending
  rw [hSweep, Std.bind_ok, Std.uncurry_apply_pair, hAny, Std.bind_ok,
    ite_eq_right (by decide : ¬ false = true), ite_eq_right hCountNz, Std.bind_ok]

/-! ### Post-handshake established pair anchor (two-row and three-row) -/

/-- Exact post-handshake `Established` row state reached on a bare-IP loopback
connection (`192.0.2.1`, MTU `1500`, `MSS = 1460`, `WS = 0`, `8192`-byte empty
send/receive rings, `now = 0`, quiet). -/
structure LoopbackTcpEstablishedRowFields (row : LoopbackTcpRow)
    (localPort remotePort : U16) (sendSeq recvNext : U64) : Prop where
  state : row.incarnation.state = .Established
  orphaned : row.orphaned = false
  owes : row.owes = false
  changed : row.changed = false
  now : row.now = 0#u64
  reset : row.reset = .None
  reportsPending : row.reports.pending = false
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := localPort, remote_port := remotePort }
  ackOwed : row.incarnation.ack_owed = false
  idle : row.incarnation.idle = .Off
  resend : row.incarnation.resend = .No
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  coldMask : row.incarnation.cold_mask = 0#u8
  sendIssNe : row.incarnation.send.next ≠ row.incarnation.send.iss
  sendUna : row.incarnation.send.una = sendSeq
  sendNext : row.incarnation.send.next = sendSeq
  sendMax : row.incarnation.send.max = sendSeq
  sendWindow : row.incarnation.send.window = 8192#u64
  sendFin : row.incarnation.send.fin = .None
  recvNextEq : row.incarnation.recv.next = recvNext
  recvEdge : row.incarnation.recv.edge.val = recvNext.val + 8192
  recvFin : row.incarnation.recv.fin = false
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  stampsOff : row.incarnation.agreed.stamps = .Off
  ecnOff : row.incarnation.agreed.ecn = .Off
  ackDelayZero : row.settings.ack_delay_ms = 0#u64
  congNone : row.incarnation.congestion.recovery = .None
  noPathRetry : row.flight.retry_end = 0#u64
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
    ok row.incarnation.tx_max_len
  sendBufStart : row.send_buffer.start = 0#usize
  sendBufLen : row.send_buffer.len = 0#usize
  sendBufCap : row.send_buffer.storage.val.length = 8192
  recvBufStart : row.recv_buffer.start = 0#usize
  recvBufLen : row.recv_buffer.len = 0#usize
  recvBufCap : row.recv_buffer.storage.val.length = 8192
  earlyLen : row.early.len = 0#usize
  sackedLen : row.sacked.len = 0#usize
  seqBound : sendSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val
  recvBound : recvNext.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val
  timersIdle : row.incarnation.timers.retransmit = seq.FAR ∧
    row.incarnation.timers.persist = seq.FAR ∧
    row.incarnation.timers.time_wait = seq.FAR ∧
    row.incarnation.timers.ack = seq.FAR ∧
    row.incarnation.timers.idle = seq.FAR ∧
    row.incarnation.timers.wake = seq.FAR
  keepAliveAtFar : row.incarnation.keep_alive_at = seq.FAR
  userTimeoutAtFar : row.incarnation.user_timeout_at = seq.FAR
  cwndReady : 1460 ≤ row.incarnation.congestion.cwnd.val

/-- Optional third slot distinguishing the two-row full/unarmed post-accept
fixture (`handoffFullUnarmed`) from the three-row replenished-listener fixture
(`handoffWithRearm`). -/
inductive LoopbackListenerReplenishTail (serverPort : U16) where
  | fullUnarmed
  | withRearm (listenRow : LoopbackTcpRow) (freshEntry : sockets.TcpEntry)
      (hFresh : sockets.TcpHandle)
      (hState : listenRow.incarnation.state = .Listen)
      (hOrph : listenRow.orphaned = false)
      (hOwes : listenRow.owes = false)
      (hReset : listenRow.reset = .None)
      (hRep : listenRow.reports.pending = false)
      (hBound : listenRow.bound = .V4 bareIpLoopbackCidr.address)
      (hPort : listenRow.incarnation.ends.local_port = serverPort)
      (hEntryNamed : freshEntry.state = .Named)
      (hHandleRow : hFresh.row = 2#u32)
      (hHandleTag : hFresh.tag = freshEntry.tag)
      (hTagNz : hFresh.tag ≠ 0#u64)

def LoopbackListenerReplenishTail.extraRow {serverPort : U16} :
    LoopbackListenerReplenishTail serverPort → Option LoopbackTcpRow
  | .fullUnarmed => none
  | .withRearm r _ _ _ _ _ _ _ _ _ _ _ _ _ => some r

def LoopbackListenerReplenishTail.extraEntry {serverPort : U16} :
    LoopbackListenerReplenishTail serverPort → Option sockets.TcpEntry
  | .fullUnarmed => none
  | .withRearm _ e _ _ _ _ _ _ _ _ _ _ _ _ => some e

/-- Reached post-handshake bare-IP loopback `Established` server/client pair
anchor (`row 0` accepted server, `row 1` client, optional `row 2` replenished
listener), independent of how the 3-way handshake was discharged. -/
structure LoopbackTcpEstablishedPairAnchor (serverPort clientPort : U16)
    (tail : LoopbackListenerReplenishTail serverPort) where
  iface0 : iface.InterfaceOf R0 MB0
  ss0 : AppVecSockets
  serverRow0 : LoopbackTcpRow
  clientRow0 : LoopbackTcpRow
  serverEntry0 : sockets.TcpEntry
  clientEntry0 : sockets.TcpEntry
  hAccepted : sockets.TcpHandle
  hClient : sockets.TcpHandle
  serverSeq0 : U64
  clientSeq0 : U64
  portsNe : serverPort ≠ clientPort
  quiet0 : BareIpLoopbackStackQuiet iface0.stack
  iface0Now : iface0.now = loopbackZeroInstant
  iface0Changed : iface0.changed = false
  ss0ConfigGen : ss0.config_gen = iface0.stack.config_gen
  hostRows : ss0.tcp.host.rows = loopbackTcpRowsOf serverRow0 clientRow0 tail.extraRow
  hostClock : ss0.tcp.host.clock = 0#u64
  hostMtu : ss0.tcp.host.device_mtu = 1500#u32
  hostOwedLen : ss0.tcp.host.owed_len = 0#usize
  hostDeferredMask : ss0.tcp.host.deferred_mask = 0#u8
  hostPrepared : ss0.tcp.host.prepared = .Nothing
  hostReportsOwed : ss0.tcp.host.reports_owed = false
  hostCookieNone : ss0.tcp.host.cookie_sent_at = none
  tcpNow : ss0.tcp.now = 0#u64
  tcpDueAt : ss0.tcp.due_at = 0#u64
  tcpPending : ss0.tcp.pending = false
  tcpRoomGiven : ss0.tcp.room_given = false
  tcpEntries : ss0.tcp.entries.val = loopbackEntriesList serverEntry0 clientEntry0 tail.extraEntry
  tcpCount : ss0.tcp.count = match tail with | .fullUnarmed => 2#usize | .withRearm .. => 3#usize
  udpCount : ss0.udp.count = 0#usize
  udpSendErr : ss0.udp.udp.send_error = none
  serverEntryNamed : serverEntry0.state = .Named
  serverEntryOpened : serverEntry0.opened = some serverRow0.generation
  serverEntryGenLt : serverEntry0.generation < core.num.U32.MAX
  clientEntryNamed : clientEntry0.state = .Named
  clientEntryOpened : clientEntry0.opened = some clientRow0.generation
  hAcceptedRow : hAccepted.row = 0#u32
  hAcceptedTag : hAccepted.tag = serverEntry0.tag
  hAcceptedTagOf : sockets.tag_of ss0.tcp.set serverEntry0.generation = ok hAccepted.tag
  hAcceptedTagNz : hAccepted.tag ≠ 0#u64
  hClientRow : hClient.row = 1#u32
  hClientTag : hClient.tag = clientEntry0.tag
  hClientTagNz : hClient.tag ≠ 0#u64
  serverEst : LoopbackTcpEstablishedRowFields serverRow0 serverPort clientPort serverSeq0 clientSeq0
  clientEst : LoopbackTcpEstablishedRowFields clientRow0 clientPort serverPort clientSeq0 serverSeq0
  lookupAccepted : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss0.tcp hAccepted = ok (.Ok 0#usize)
  lookupClient : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss0.tcp hClient = ok (.Ok 1#usize)
  recvNameAccepted : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ss0.tcp 0#usize =
    ok (.Ok { row := 0#usize, generation := serverRow0.generation })

#print axioms finish_egress_poll_no_pending
#print axioms finish_egress_poll_leaving_slot0_open
#print axioms finish_egress_poll_leaving_slot0_settles

end StackGlue.Poll
