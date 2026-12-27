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
the entry is made free where it answers that the row is over. -/
inductive Swept (tcp : sockets.TcpMemory TM TE B G C O) (rows : Usize) : Usize → TcpSocks → TcpSocks → Prop
  | over {i} {s : TcpSocks} (done : ¬ i < rows) : Swept tcp rows i s s
  | stays {i next} {s b : TcpSocks} (inside : i < rows) (add : i + 1#usize = ok next)
      (leaving : sockets.tcp.TcpSockets.leaving tcp s i = ok false)
      (rest : Swept tcp rows next s b) : Swept tcp rows i s b
  | owes {i next host} {s b : TcpSocks} (inside : i < rows) (add : i + 1#usize = ok next)
      (leaving : sockets.tcp.TcpSockets.leaving tcp s i = ok true)
      (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst s.host i = ok (false, host))
      (rest : Swept tcp rows next { s with host } b) : Swept tcp rows i s b
  | frees {i next host es back} {s b : TcpSocks} (inside : i < rows) (add : i + 1#usize = ok next)
      (leaving : sockets.tcp.TcpSockets.leaving tcp s i = ok true)
      (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst s.host i = ok (true, host))
      (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back))
      (rest : Swept tcp rows next
        { s with host, entries := back (es.set_opt i (es[i]?.map fun e => { e with state := .Free })) } b) :
      Swept tcp rows i s b

variable {s b : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {reported : Bool}

private theorem sweep_loop_iff {rows i : Usize} :
    sockets.tcp.TcpSockets.sweep_leaving_loop tcp s rows i = ok b ↔ Swept tcp rows i s b := by
  constructor
  · suffices all : ∀ s i res, sockets.tcp.TcpSockets.sweep_leaving_loop tcp s rows i = ok res →
        Swept tcp rows i s res from all s i b
    apply sockets.tcp.TcpSockets.sweep_leaving_loop.fixpoint_induct tcp rows
      (motive := fun loop => ∀ s i res, loop s i = ok res → Swept tcp rows i s res)
    · exact Loop.answers_admissible2 _
    · intro loop ih s i res run
      dsimp only at run
      split at run
      · rename_i inside
        obtain ⟨leaves, leaving, run⟩ := Library.bind_ok_inv run
        obtain ⟨mid, swept, run⟩ := Library.bind_ok_inv run
        obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
        have rest := ih _ _ _ run
        cases leaves with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at swept
          obtain rfl := Library.ok_inj swept
          exact .stays inside add leaving rest
        | true =>
          simp only [↓reduceIte] at swept
          obtain ⟨⟨done, host⟩, settle, swept⟩ := Library.bind_ok_inv swept
          simp only [uncurry_apply_pair] at swept
          obtain ⟨⟨_, _⟩, wrote, swept⟩ := Library.bind_ok_inv swept
          obtain rfl := Library.ok_inj swept
          cases done with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at wrote
            obtain ⟨rfl, rfl⟩ := wrote
            exact .owes inside add leaving settle rest
          | true =>
            simp only [↓reduceIte] at wrote
            obtain ⟨⟨es, back⟩, lent, wrote⟩ := Library.bind_ok_inv wrote
            simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at wrote
            obtain ⟨_, write, wrote⟩ := Library.bind_ok_inv wrote
            simp only [ok.injEq, Prod.mk.injEq] at wrote
            obtain ⟨rfl, rfl⟩ := wrote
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
      simp only [leaving, add, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ih]
    | owes inside add leaving settle _ ih =>
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_left inside]
      simp only [leaving, settle, add, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, ih]
    | @frees i _ _ es _ _ _ inside add leaving settle lent _ ih =>
      rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_left inside]
      cases here : es[i]? <;>
        simp_all only [Std.bind_ok, ↓reduceIte, uncurry_apply_pair, core.slice.Slice.get_mut, Option.map_none,
          Option.map_some]

/-- The layer's reports are pulled, then the walk goes over the places. The answer says whether there was
a report. -/
theorem tcpSockets_sweep_leaving_iff :
    sockets.tcp.TcpSockets.sweep_leaving tcp s now = ok (reported, b) ↔
      ∃ mid rows, sockets.tcp.TcpSockets.pull_reports tcp s now = ok (reported, mid) ∧
        sockets.tcp.TcpSockets.rows tcp mid = ok rows ∧ Swept tcp rows 0#usize mid b := by
  unfold sockets.tcp.TcpSockets.sweep_leaving
  constructor
  · intro run
    obtain ⟨⟨_, mid⟩, pull, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, walk, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨mid, rows, pull, count, sweep_loop_iff.mp walk⟩
  · rintro ⟨mid, rows, pull, count, swept⟩
    simp only [pull, count, Std.bind_ok, uncurry_apply_pair, sweep_loop_iff.mpr swept]

/-- The sweep at the table's own time, and the mark after it: up while an entry is leaving, or, with no
socket named, while the layer asks to be woken. The answer says whether the sweep found a report. -/
theorem tcpSockets_settle_pending_iff :
    sockets.tcp.TcpSockets.settle_pending tcp s = ok (reported, b) ↔
      ∃ mid any, sockets.tcp.TcpSockets.sweep_leaving tcp s s.now = ok (reported, mid) ∧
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
    obtain ⟨⟨_, mid⟩, sweep, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨any, asked, run⟩ := Library.bind_ok_inv run
    cases any with
    | true =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨mid, _, sweep, asked, .inl ⟨rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      split at run
      · rename_i none_
        obtain ⟨due, wake, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨mid, _, sweep, asked, .inr (.inl ⟨rfl, none_, due, wake, rfl⟩)⟩
      · rename_i some_
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨mid, _, sweep, asked, .inr (.inr ⟨rfl, some_, rfl⟩)⟩
  · rintro ⟨mid, any, sweep, asked, ⟨rfl, rfl⟩ | ⟨rfl, none_, due, wake, rfl⟩ | ⟨rfl, some_, rfl⟩⟩
    · simp only [sweep, asked, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
    · simp only [sweep, asked, none_, wake, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · simp only [sweep, asked, some_, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- The layer has a report to hand up when the sweep asks it. -/
def SweepHasReport (tcp : sockets.TcpMemory TM TE B G C O) (s : TcpSocks) : Prop :=
  ∃ pulled host,
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      tcp.fictionet_layer_tcpmemoryMemoryInst s.host s.now = ok (pulled, host) ∧ pulled ≠ .Nothing

/-- The sweep answers true exactly when the layer had a report to hand up. -/
theorem tcpSockets_settle_pending_reported
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (reported, b)) :
    reported = true ↔ SweepHasReport tcp s := by
  obtain ⟨_, _, sweep, _⟩ := tcpSockets_settle_pending_iff.mp run
  obtain ⟨_, _, pull, _⟩ := tcpSockets_sweep_leaving_iff.mp sweep
  obtain ⟨_, one⟩ : ∃ mid, sockets.tcp.TcpSockets.pull_one tcp s s.now = ok (reported, mid) := by
    rcases tcpSockets_pull_reports_iff.mp pull with ⟨rfl, one⟩ | ⟨rfl, _, one, _⟩ <;> exact ⟨_, one⟩
  obtain ⟨pulled, host, layer, told⟩ := tcpSockets_pull_one_iff.mp one
  have had : reported = true ↔ pulled ≠ .Nothing := by
    rcases pulled with notice | _ | _ <;> (try rcases notice with _ | _ | _) <;> simp [told.1]
  rw [had]
  constructor
  · exact fun some_ => ⟨pulled, host, layer, some_⟩
  · rintro ⟨_, _, again, some_⟩
    rwa [(Library.ok_pair_inj (layer.symm.trans again)).1]

end StackEffect
