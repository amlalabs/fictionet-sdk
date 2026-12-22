import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import StackProofs.Effect.Sockets.TcpPullReports
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import FictionetStack.Groups.sockets_tcp_TcpSockets_any_leaving_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_settle_pending

/-! `TcpSockets.sweep_leaving` and `settle_pending`, the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The walk over the places from `i` on. At each entry that is leaving the layer's `settle` is asked;
the entry is made free where it answers that the row is over. `had` and `freed` say whether an entry was
made free before and after the walk. -/
inductive Swept (tcp : sockets.TcpMemory TM TE B G C O) (rows : Usize) :
    Bool → Usize → TcpSocks → Bool → TcpSocks → Prop
  | over {had i} {s : TcpSocks} (done : ¬ i < rows) : Swept tcp rows had i s had s
  | stays {had i next freed} {s b : TcpSocks} (inside : i < rows) (add : i + 1#usize = ok next)
      (leaving : sockets.tcp.TcpSockets.leaving tcp s i = ok false)
      (rest : Swept tcp rows had next s freed b) : Swept tcp rows had i s freed b
  | owes {had i next host freed} {s b : TcpSocks} (inside : i < rows) (add : i + 1#usize = ok next)
      (leaving : sockets.tcp.TcpSockets.leaving tcp s i = ok true)
      (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst s.host i = ok (false, host))
      (rest : Swept tcp rows had next { s with host } freed b) : Swept tcp rows had i s freed b
  | frees {had i next host es back freed} {s b : TcpSocks} (inside : i < rows) (add : i + 1#usize = ok next)
      (leaving : sockets.tcp.TcpSockets.leaving tcp s i = ok true)
      (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst s.host i = ok (true, host))
      (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back))
      (rest : Swept tcp rows true next
        { s with host, entries := back (es.set_opt i (es[i]?.map fun e => { e with state := .Free })) } freed b) :
      Swept tcp rows had i s freed b

variable {s b : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {freed : Bool}

private theorem sweep_loop_iff {rows i : Usize} {had : Bool} :
    sockets.tcp.TcpSockets.sweep_leaving_loop tcp s had rows i = ok (freed, b) ↔ Swept tcp rows had i s freed b := by
  constructor
  · suffices all : ∀ s had i res, sockets.tcp.TcpSockets.sweep_leaving_loop tcp s had rows i = ok res →
        Swept tcp rows had i s res.1 res.2 from all s had i (freed, b)
    apply sockets.tcp.TcpSockets.sweep_leaving_loop.fixpoint_induct tcp rows
      (motive := fun loop => ∀ s had i res, loop s had i = ok res → Swept tcp rows had i s res.1 res.2)
    · exact Loop.answers_admissible3 _
    · intro loop ih s had i res run
      dsimp only at run
      split at run
      · rename_i inside
        obtain ⟨leaves, leaving, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨mid, _⟩, swept, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
        have rest := ih _ _ _ _ run
        cases leaves with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at swept
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj swept
          exact .stays inside add leaving rest
        | true =>
          simp only [↓reduceIte] at swept
          obtain ⟨⟨done, host⟩, settle, swept⟩ := Library.bind_ok_inv swept
          simp only [uncurry_apply_pair] at swept
          obtain ⟨⟨_, _, _⟩, wrote, swept⟩ := Library.bind_ok_inv swept
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj swept
          cases done with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at wrote
            obtain ⟨rfl, rfl, rfl⟩ := wrote
            exact .owes inside add leaving settle rest
          | true =>
            simp only [↓reduceIte] at wrote
            obtain ⟨⟨es, back⟩, lent, wrote⟩ := Library.bind_ok_inv wrote
            simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at wrote
            obtain ⟨_, write, wrote⟩ := Library.bind_ok_inv wrote
            simp only [ok.injEq, Prod.mk.injEq] at wrote
            obtain ⟨rfl, rfl, rfl⟩ := wrote
            refine .frees inside add leaving settle lent ?_
            cases here : es[i]? <;> (rw [here] at write; cases Library.ok_inj write; exact rest)
      · rename_i done
        cases Library.ok_inj run
        exact .over done
  · intro swept
    induction swept with
    | over done => rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_right done]
    | stays inside add leaving _ ih =>
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_left inside]
      simp only [leaving, add, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, ih]
    | owes inside add leaving settle _ ih =>
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_left inside]
      simp only [leaving, settle, add, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, ih]
    | @frees _ i _ _ es _ _ _ _ inside add leaving settle lent _ ih =>
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_left inside]
      cases here : es[i]? <;>
        simp_all only [Std.bind_ok, ↓reduceIte, uncurry_apply_pair, core.slice.Slice.get_mut, Option.map_none,
          Option.map_some]

theorem tcpSockets_sweep_leaving_iff :
    sockets.tcp.TcpSockets.sweep_leaving tcp s now = ok (freed, b) ↔
      ∃ more mid rows, sockets.tcp.TcpSockets.pull_reports tcp s now = ok (more, mid) ∧
        sockets.tcp.TcpSockets.rows tcp mid = ok rows ∧ Swept tcp rows false 0#usize mid freed b := by
  unfold sockets.tcp.TcpSockets.sweep_leaving
  constructor
  · intro run
    obtain ⟨⟨more, mid⟩, pull, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
    exact ⟨more, mid, rows, pull, count, sweep_loop_iff.mp run⟩
  · rintro ⟨more, mid, rows, pull, count, swept⟩
    simp only [pull, count, Std.bind_ok, uncurry_apply_pair, sweep_loop_iff.mpr swept]

/-- The sweep at the table's own time, and the mark after it: up while an entry is leaving, or, with no
socket named, while the layer asks to be woken. -/
theorem tcpSockets_settle_pending_iff :
    sockets.tcp.TcpSockets.settle_pending tcp s = ok b ↔
      ∃ freed mid any, sockets.tcp.TcpSockets.sweep_leaving tcp s s.now = ok (freed, mid) ∧
        sockets.tcp.TcpSockets.any_leaving tcp mid = ok any ∧
        ((any = true ∧ b = { mid with pending := true }) ∨
          (any = false ∧ mid.count = 0#usize ∧ ∃ due,
            fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              tcp.fictionet_layer_tcpmemoryMemoryInst mid.host = ok due ∧
            b = { mid with pending := due != core.num.U64.MAX }) ∨
          (any = false ∧ mid.count ≠ 0#usize ∧ b = { mid with pending := false })) := by
  unfold sockets.tcp.TcpSockets.settle_pending
  constructor
  · intro run
    obtain ⟨⟨freed, mid⟩, sweep, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨any, asked, run⟩ := Library.bind_ok_inv run
    refine ⟨freed, mid, any, sweep, asked, ?_⟩
    cases any with
    | true => exact .inl ⟨rfl, (Library.ok_inj run).symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      split at run
      · rename_i none_
        obtain ⟨due, wake, run⟩ := Library.bind_ok_inv run
        exact .inr (.inl ⟨rfl, none_, due, wake, (Library.ok_inj run).symm⟩)
      · rename_i some_
        exact .inr (.inr ⟨rfl, some_, (Library.ok_inj run).symm⟩)
  · rintro ⟨freed, mid, any, sweep, asked, ⟨rfl, rfl⟩ | ⟨rfl, none_, due, wake, rfl⟩ | ⟨rfl, some_, rfl⟩⟩
    · simp only [sweep, asked, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
    · simp only [sweep, asked, none_, wake, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · simp only [sweep, asked, some_, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

end StackEffect
