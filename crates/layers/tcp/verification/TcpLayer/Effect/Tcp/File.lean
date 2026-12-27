import TcpLayer.Effect.Tcp.FileLoop
import TcpLayer.Effect.Tcp.FlowHolds
import CoreProofs.Lemmas.Loop.For
import TcpLayer.Effect.Tcp.Constants

/-! The filing operation changes only its table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)
    (s : Tcp M B E R O) (at_ bucket : Usize)

/-- The filing loop reports whether an existing entry, a full table, or a write ended it. -/
inductive FilingOutcome where
  | named (way : Usize)
  | full
  | placed (way : Usize)

def readFiledWay (way : Usize) : Result Usize := do
  let a ← Array.index_usize s.flows bucket
  let i ← Array.index_usize a way
  lift (UScalar.cast .Usize i)

def writeFiledWay (way : Usize) : Result (Tcp M B E R O) := do
  let (a, back) ← Array.index_mut_usize s.flows bucket
  let i ← lift (UScalar.cast .U32 at_)
  let a1 ← Array.update a way i
  ok { s with flows := back a1 }

def nextFreeWay (named free way : Usize) : Result Usize :=
  if free = FLOW_WAYS then do
    let holds ← fictionet_layer_tcp.Tcp.flow_holds mem s named bucket
    if holds then ok free else ok way
  else ok free

inductive FileLoopRun : Usize → Usize → FilingOutcome → Tcp M B E R O → Prop where
  | named {free way : Usize} (below : way < FLOW_WAYS)
      (read : readFiledWay s bucket way = ok at_) :
      FileLoopRun free way (.named way) s
  | full {free way : Usize} (past : ¬ way < FLOW_WAYS) (full : ¬ free < FLOW_WAYS) :
      FileLoopRun free way .full s
  | placed {free way : Usize} {out : Tcp M B E R O}
      (past : ¬ way < FLOW_WAYS) (space : free < FLOW_WAYS)
      (write : writeFiledWay s at_ bucket free = ok out) :
      FileLoopRun free way (.placed free) out
  | more {free way named free1 next : Usize} {outcome : FilingOutcome} {out : Tcp M B E R O}
      (below : way < FLOW_WAYS) (read : readFiledWay s bucket way = ok named)
      (different : named ≠ at_) (choose : nextFreeWay mem s bucket named free way = ok free1)
      (advance : way + 1#usize = ok next)
      (tail : FileLoopRun free1 next outcome out) : FileLoopRun free way outcome out

inductive FileRun : Tcp M B E R O → Prop where
  | skipped (sentinel : Usize) (cast : lift (UScalar.cast .Usize FLOW_NONE) = ok sentinel)
      (large : at_ ≥ sentinel) : FileRun s
  | named (sentinel way : Usize) (cast : lift (UScalar.cast .Usize FLOW_NONE) = ok sentinel)
      (small : ¬ at_ ≥ sentinel)
      (loop : FileLoopRun mem s at_ bucket FLOW_WAYS 0#usize (.named way) s) : FileRun s
  | full (sentinel : Usize) (cast : lift (UScalar.cast .Usize FLOW_NONE) = ok sentinel)
      (small : ¬ at_ ≥ sentinel)
      (loop : FileLoopRun mem s at_ bucket FLOW_WAYS 0#usize .full s) : FileRun s
  | placed (sentinel way : Usize) {out : Tcp M B E R O}
      (cast : lift (UScalar.cast .Usize FLOW_NONE) = ok sentinel) (small : ¬ at_ ≥ sentinel)
      (loop : FileLoopRun mem s at_ bucket FLOW_WAYS 0#usize (.placed way) out) : FileRun out

private theorem file_loop_of_effect {free way : Usize} {out : Tcp M B E R O}
    {outcome : FilingOutcome} (run : FileLoopRun mem s at_ bucket free way outcome out) :
    fictionet_layer_tcp.Tcp.file_loop mem s at_ bucket free way = ok out := by
  induction run with
  | named below read =>
    rw [Tcp.file_loop_eq, ite_eq_left below]
    unfold readFiledWay at read
    obtain ⟨a, ha, read⟩ := Library.bind_ok_inv read
    obtain ⟨i, hi, read⟩ := Library.bind_ok_inv read
    simp only [ha, bind_ok, hi, read, ite_true]
  | full past full => rw [Tcp.file_loop_eq, ite_eq_right past, ite_eq_right full]
  | placed past space write =>
    rw [Tcp.file_loop_eq, ite_eq_right past, ite_eq_left space]
    exact write
  | more below read different choose advance tail ih =>
    rw [Tcp.file_loop_eq, ite_eq_left below]
    unfold readFiledWay at read
    obtain ⟨a, ha, read⟩ := Library.bind_ok_inv read
    obtain ⟨i, hi, read⟩ := Library.bind_ok_inv read
    rw [ha, bind_ok, hi, bind_ok, read, bind_ok, ite_eq_right different]
    unfold nextFreeWay at choose
    rw [choose, bind_ok, advance, bind_ok]
    exact ih

private theorem file_loop_effect_of_run (free way : Usize) (out : Tcp M B E R O)
    (run : fictionet_layer_tcp.Tcp.file_loop mem s at_ bucket free way = ok out) :
    ∃ outcome, FileLoopRun mem s at_ bucket free way outcome out := by
  generalize hk : FLOW_WAYS.val - way.val = k
  induction k generalizing free way with
  | zero =>
    have past : ¬ way < FLOW_WAYS := by change ¬ way.val < FLOW_WAYS.val; omega
    rw [Tcp.file_loop_eq, ite_eq_right past] at run
    by_cases space : free < FLOW_WAYS
    · rw [ite_eq_left space] at run
      exact ⟨.placed free, .placed past space run⟩
    · rw [ite_eq_right space] at run
      obtain rfl := Result.ok_injective run
      exact ⟨.full, .full past space⟩
  | succ k ih =>
    have below : way < FLOW_WAYS := by change way.val < FLOW_WAYS.val; omega
    rw [Tcp.file_loop_eq, ite_eq_left below] at run
    obtain ⟨a, ha, run⟩ := Library.bind_ok_inv run
    obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
    obtain ⟨named, hn, run⟩ := Library.bind_ok_inv run
    have read : readFiledWay s bucket way = ok named := by
      simp only [readFiledWay, ha, bind_ok, hi, hn]
    by_cases same : named = at_
    · rw [ite_eq_left same] at run
      obtain rfl := Result.ok_injective run
      exact ⟨.named way, .named below (same ▸ read)⟩
    · rw [ite_eq_right same] at run
      obtain ⟨free1, choose, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      obtain ⟨next', inc, val⟩ := Loop.loopIndex_next way FLOW_WAYS below
      rw [advance] at inc
      obtain rfl := Result.ok_injective inc
      obtain ⟨outcome, tail⟩ := ih free1 next run (by omega)
      exact ⟨outcome, .more below read same choose advance tail⟩

private theorem file_loop_no_write {free way : Usize} {outcome : FilingOutcome}
    {out : Tcp M B E R O} (run : FileLoopRun mem s at_ bucket free way outcome out)
    (notPlaced : ∀ j, outcome ≠ .placed j) : out = s := by
  induction run with
  | named => rfl
  | full => rfl
  | placed _ _ _ => exact False.elim (notPlaced _ rfl)
  | more _ _ _ _ _ _ ih => exact ih notPlaced

theorem file_run_sound {out : Tcp M B E R O} (run : FileRun mem s at_ bucket out) :
    fictionet_layer_tcp.Tcp.file mem s at_ bucket = ok out := by
  unfold fictionet_layer_tcp.Tcp.file
  cases run with
  | skipped sentinel cast large => rw [cast, bind_ok, ite_eq_left large]
  | named sentinel way cast small loop =>
    rw [cast, bind_ok, ite_eq_right small]
    exact file_loop_of_effect mem s at_ bucket loop
  | full sentinel cast small loop =>
    rw [cast, bind_ok, ite_eq_right small]
    exact file_loop_of_effect mem s at_ bucket loop
  | placed sentinel way cast small loop =>
    rw [cast, bind_ok, ite_eq_right small]
    exact file_loop_of_effect mem s at_ bucket loop

theorem file_effect {out : Tcp M B E R O} :
    fictionet_layer_tcp.Tcp.file mem s at_ bucket = ok out ↔ FileRun mem s at_ bucket out := by
  constructor
  · intro run
    unfold fictionet_layer_tcp.Tcp.file at run
    obtain ⟨sentinel, cast, run⟩ := Library.bind_ok_inv run
    by_cases large : at_ ≥ sentinel
    · rw [ite_eq_left large] at run
      obtain rfl := Result.ok_injective run
      exact .skipped sentinel cast large
    · rw [ite_eq_right large] at run
      obtain ⟨outcome, loop⟩ := file_loop_effect_of_run mem s at_ bucket FLOW_WAYS 0#usize out run
      cases outcome with
      | named way =>
        obtain rfl := file_loop_no_write mem s at_ bucket loop (by intro j h; cases h)
        exact .named sentinel way cast large loop
      | full =>
        obtain rfl := file_loop_no_write mem s at_ bucket loop (by intro j h; cases h)
        exact .full sentinel cast large loop
      | placed way => exact .placed sentinel way cast large loop
  · exact file_run_sound mem s at_ bucket

private theorem file_loop_frame {free way : Usize} {outcome : FilingOutcome}
    {out : Tcp M B E R O} (run : FileLoopRun mem s at_ bucket free way outcome out) :
    out = { s with flows := out.flows } := by
  induction run with
  | named => cases s; rfl
  | full => cases s; rfl
  | placed _ _ write =>
    unfold writeFiledWay at write
    obtain ⟨a, back, _, write⟩ := Library.bind_pair_ok_inv write
    obtain ⟨i, _, write⟩ := Library.bind_ok_inv write
    obtain ⟨a1, _, write⟩ := Library.bind_ok_inv write
    obtain rfl := Result.ok_injective write
    rfl
  | more _ _ _ _ _ _ ih => exact ih

theorem file_flows {out : Tcp M B E R O} (run : FileRun mem s at_ bucket out) :
    out = { s with flows := out.flows } := by
  cases run with
  | skipped => cases s; rfl
  | named => cases s; rfl
  | full => cases s; rfl
  | placed _ _ _ _ loop => exact file_loop_frame mem s at_ bucket loop

theorem file_flows_of_run {out : Tcp M B E R O}
    (run : fictionet_layer_tcp.Tcp.file mem s at_ bucket = ok out) :
    out = { s with flows := out.flows } :=
  file_flows mem s at_ bucket ((file_effect mem s at_ bucket).mp run)

private theorem file_loop_ok (free way : Usize)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bucketBound : bucket.val < 256) :
    ∃ out, fictionet_layer_tcp.Tcp.file_loop mem s at_ bucket free way = ok out := by
  generalize hk : FLOW_WAYS.val - way.val = k
  induction k generalizing free way with
  | zero =>
    have past : ¬ way < FLOW_WAYS := by change ¬ way.val < FLOW_WAYS.val; omega
    rw [Tcp.file_loop_eq, ite_eq_right past]
    by_cases space : free < FLOW_WAYS
    · rw [ite_eq_left space]
      obtain ⟨⟨a, back⟩, read, _⟩ := Library.ok_of_spec
        (Array.index_mut_usize_spec s.flows bucket (by simpa using bucketBound))
      rw [read, Library.bind_ok_pair]
      simp only [lift, bind_ok]
      obtain ⟨a1, write, _⟩ := Library.ok_of_spec
        (Array.update_spec a free (UScalar.cast .U32 at_) (by simpa [FLOW_WAYS_eq] using space))
      rw [write, bind_ok]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right space]
      exact ⟨_, rfl⟩
  | succ k ih =>
    have below : way < FLOW_WAYS := by change way.val < FLOW_WAYS.val; omega
    rw [Tcp.file_loop_eq, ite_eq_left below]
    obtain ⟨a, read, _⟩ := Library.ok_of_spec
      (Array.index_usize_spec s.flows bucket (by simpa using bucketBound))
    obtain ⟨i, readWay, _⟩ := Library.ok_of_spec
      (Array.index_usize_spec a way (by simpa [FLOW_WAYS_eq] using below))
    rw [read, bind_ok, readWay, bind_ok]
    simp only [lift, bind_ok]
    by_cases same : UScalar.cast .Usize i = at_
    · rw [ite_eq_left same]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right same]
      obtain ⟨next, advance, val⟩ := Loop.loopIndex_next way FLOW_WAYS below
      have choose : ∃ free1, nextFreeWay mem s bucket (UScalar.cast .Usize i) free way = ok free1 := by
        unfold nextFreeWay
        by_cases fresh : free = FLOW_WAYS
        · rw [ite_eq_left fresh]
          obtain ⟨b, hb⟩ := flow_holds_ok mem s (UScalar.cast .Usize i) bucket laws
          rw [hb, bind_ok]
          cases b <;> exact ⟨_, rfl⟩
        · rw [ite_eq_right fresh]
          exact ⟨_, rfl⟩
      obtain ⟨free1, choose⟩ := choose
      unfold nextFreeWay at choose
      rw [choose, bind_ok, advance, bind_ok]
      exact ih free1 next (by omega)

theorem file_ok
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (bucketBound : bucket.val < 256) :
    ∃ out, fictionet_layer_tcp.Tcp.file mem s at_ bucket = ok out := by
  unfold fictionet_layer_tcp.Tcp.file
  simp only [lift, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · exact file_loop_ok mem s at_ bucket FLOW_WAYS 0#usize laws bucketBound

end TcpEffect
