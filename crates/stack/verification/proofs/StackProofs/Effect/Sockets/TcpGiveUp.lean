import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_SocketSet_release_tcp
import FictionetStack.Groups.sockets_SocketSet_remove_tcp
import FictionetStack.Groups.sockets_TcpHandle
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_if_settled
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_TcpSockets_name_at
import FictionetStack.Groups.sockets_tcp_TcpSockets_release
import Library
import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Effect.Sockets.TcpSettle

/-! `leave`, `free_if_settled`, `remove` and `release` of `TcpSockets`, and the public `remove_tcp` and
`release_tcp`, the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {i : Usize}

/-- The entry of a socket its owner gave up. -/
def entryLeft (e : sockets.TcpEntry) : sockets.TcpEntry :=
  { e with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }

theorem tcpSockets_leave_iff :
    sockets.tcp.TcpSockets.leave tcp s i = ok b ↔
      ∃ es back, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back) ∧
        b = { s with
          entries := back (es.set_opt i (es[i]?.map entryLeft)), count := core.num.Usize.saturating_sub s.count 1#usize,
          pending := true, due_at := 0#u64, input := true, touched := true } := by
  unfold sockets.tcp.TcpSockets.leave
  constructor
  · intro run
    obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
    refine ⟨es, back, lent, ?_⟩
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok, lift, tcpSockets_mark_input_eq] at run
    obtain ⟨_, write, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    cases here : es[i]? <;> (rw [here] at write; cases Library.ok_inj write; rfl)
  · rintro ⟨es, back, lent, rfl⟩
    simp only [lent, uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok, lift, tcpSockets_mark_input_eq]
    cases es[i]? <;> simp only [Std.bind_ok, Option.map_none, Option.map_some, entryLeft]

/-- The reports are taken and the row is settled; the entry is made free where it answers that
the row is over. -/
theorem tcpSockets_free_if_settled_iff :
    sockets.tcp.TcpSockets.free_if_settled tcp s i = ok b ↔
      ∃ more mid did host, sockets.tcp.TcpSockets.pull_reports tcp s s.now = ok (more, mid) ∧
        TcpSettled tcp mid.host i did host ∧
        ((did = false ∧ b = { mid with host }) ∨
          (did = true ∧ ∃ es back,
            tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut mid.entries = ok (es, back) ∧
            b = { mid with
              host, entries := back (es.set_opt i (es[i]?.map fun e => { e with state := .Free })) })) := by
  unfold sockets.tcp.TcpSockets.free_if_settled
  constructor
  · intro run
    obtain ⟨⟨more, mid⟩, pull, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨did, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨host, settled, rfl⟩ := tcpSockets_settle_iff.mp settle
    simp only [uncurry_apply_pair] at run
    refine ⟨more, mid, did, host, pull, settled, ?_⟩
    cases did with
    | false => exact .inl ⟨rfl, (Library.ok_inj run).symm⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
      refine .inr ⟨rfl, es, back, lent, ?_⟩
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      cases here : es[i]? <;> (rw [here] at run; exact (Library.ok_inj run).symm)
  · rintro ⟨more, mid, did, host, pull, settled, ends⟩
    have settle := tcpSockets_settle_iff.mpr ⟨_, settled, rfl⟩
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, es, back, lent, rfl⟩
    · simp only [pull, settle, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · simp only [pull, settle, lent, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, core.slice.Slice.get_mut]
      cases es[i]? <;> rfl

/-- The row is aborted, its entry left, and freed if the row is over. -/
theorem tcpSockets_remove_iff :
    sockets.tcp.TcpSockets.remove tcp s i = ok b ↔
      ∃ aborted host mid,
        fictionet_layer_tcp.stream.Tcp.abort_at tcp.fictionet_layer_tcpmemoryMemoryInst s.host s.now i =
          ok (aborted, host) ∧
        sockets.tcp.TcpSockets.leave tcp { s with host, called := aborted.getD false || s.called } i = ok mid ∧
        sockets.tcp.TcpSockets.free_if_settled tcp mid i = ok b := by
  unfold sockets.tcp.TcpSockets.remove
  constructor
  · intro run
    obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
    refine ⟨aborted, host, ?_⟩
    rcases aborted with _ | _ | _ <;>
      simp only [uncurry_apply_pair, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run <;>
      obtain ⟨mid, left, freed⟩ := Library.bind_ok_inv run <;> exact ⟨mid, abort, left, freed⟩
  · rintro ⟨aborted, host, mid, abort, left, freed⟩
    rcases aborted with _ | _ | _ <;>
      simp only [Option.getD_none, Option.getD_some, Bool.false_or, Bool.true_or] at left <;>
      simp only [abort, left, freed, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- The layer is told RELEASE under the name the entry opened, and the row gives back the memory it needs no more. A row
it does not take, and an entry that opened none, is removed. -/
theorem tcpSockets_release_iff :
    sockets.tcp.TcpSockets.release tcp s i = ok b ↔
      (sockets.tcp.TcpSockets.name_at tcp s i = ok none ∧ sockets.tcp.TcpSockets.remove tcp s i = ok b) ∨
      ∃ socketName answer host, sockets.tcp.TcpSockets.name_at tcp s i = ok (some socketName) ∧
        fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst s.host s.now (.Release socketName) =
          ok (answer, host) ∧
        ((answer = .Taken ∧ ∃ left next, sockets.tcp.TcpSockets.leave tcp { s with host, called := true } i = ok left ∧
            TcpGaveBack tcp left.host i next ∧ b = { left with host := next }) ∨
          (answer ≠ .Taken ∧ sockets.tcp.TcpSockets.remove tcp { s with host } i = ok b)) := by
  unfold sockets.tcp.TcpSockets.release
  constructor
  · intro run
    obtain ⟨named, name_, run⟩ := Library.bind_ok_inv run
    cases named with
    | none =>
      simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      exact .inl ⟨name_, run⟩
    | some socketName =>
      obtain ⟨⟨_, _⟩, call, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨answer, host⟩, release, call⟩ := Library.bind_ok_inv call
      refine .inr ⟨socketName, answer, host, name_, release, ?_⟩
      cases answer <;> simp only [Std.bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at call <;>
        obtain ⟨rfl, rfl⟩ := call <;>
        simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run <;>
        first
        | exact .inr ⟨nofun, run⟩
        | (obtain ⟨left, leave, run⟩ := Library.bind_ok_inv run
           obtain ⟨next, back, rfl⟩ := tcpSockets_give_memory_back_iff.mp run
           exact .inl ⟨rfl, left, next, leave, back, rfl⟩)
  · rintro (⟨name_, removed⟩ | ⟨socketName, answer, host, name_, release, ⟨rfl, _, _, left, back, rfl⟩ | ⟨other, removed⟩⟩)
    · simp only [name_, removed, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · simp only [name_, release, left, tcpSockets_give_memory_back_iff.mpr ⟨_, back, rfl⟩, Std.bind_ok,
        uncurry_apply_pair, ↓reduceIte]
    · cases answer <;> first
        | exact absurd rfl other
        | simp only [name_, release, removed, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

section

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.TcpHandle}
  {answer : core.result.Result Unit sockets.InvalidHandle}

/-- A handle the table does not know is refused and changes nothing. -/
theorem socketSet_remove_tcp_iff :
    sockets.SocketSet.remove_tcp tcp udp ss handle = ok (answer, after) ↔
      (sockets.tcp.TcpSockets.row_of tcp ss.tcp handle = ok (.Err ()) ∧ answer = .Err () ∧ after = ss) ∨
      ∃ slot ts, sockets.tcp.TcpSockets.row_of tcp ss.tcp handle = ok (.Ok slot) ∧
        sockets.tcp.TcpSockets.remove tcp ss.tcp slot = ok ts ∧ answer = .Ok () ∧ after = { ss with tcp := ts } := by
  unfold sockets.SocketSet.remove_tcp
  constructor
  · intro run
    obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
    cases found with
    | Err refused =>
      cases refused
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
      obtain ⟨rfl, rfl⟩ := run
      exact .inl ⟨row, rfl, rfl⟩
    | Ok slot =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨ts, removed, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .inr ⟨slot, ts, row, removed, rfl, rfl⟩
  · rintro (⟨row, rfl, rfl⟩ | ⟨slot, ts, row, removed, rfl, rfl⟩)
    · rw [row]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · rw [row]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, removed]

/-- A handle the table does not know is refused and changes nothing. -/
theorem socketSet_release_tcp_iff :
    sockets.SocketSet.release_tcp tcp udp ss handle = ok (answer, after) ↔
      (sockets.tcp.TcpSockets.row_of tcp ss.tcp handle = ok (.Err ()) ∧ answer = .Err () ∧ after = ss) ∨
      ∃ slot ts, sockets.tcp.TcpSockets.row_of tcp ss.tcp handle = ok (.Ok slot) ∧
        sockets.tcp.TcpSockets.release tcp ss.tcp slot = ok ts ∧ answer = .Ok () ∧ after = { ss with tcp := ts } := by
  unfold sockets.SocketSet.release_tcp
  constructor
  · intro run
    obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
    cases found with
    | Err refused =>
      cases refused
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
      obtain ⟨rfl, rfl⟩ := run
      exact .inl ⟨row, rfl, rfl⟩
    | Ok slot =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨ts, released, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .inr ⟨slot, ts, row, released, rfl, rfl⟩
  · rintro (⟨row, rfl, rfl⟩ | ⟨slot, ts, row, released, rfl, rfl⟩)
    · rw [row]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · rw [row]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, released]

end

end StackEffect
