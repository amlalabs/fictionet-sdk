import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunNative
import UdpLayer.Inv.Sim

/-! # Every native read of `UdpSockets.pull_all`

`UdpPullAllReads` lists the pulls of one drain in native order, each with its
answer and the state it left, and ends with the read that found nothing. Its
stop rule is the native one: with one row the drain ends at the first
`Nothing`, and with several at the first `Nothing` that leaves `turn` where it
was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- The pulls of a drain from `u` to `out` before its last one, with the state
each left. `last` is the read that answered `Nothing`. `single` is whether the
table has one row. -/
inductive UdpPullAllReads (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (now : U64)
    (single : Bool) : UdpState → List (layer.Pulled Ab × UdpState) → UdpState → Prop
  | last {u out : UdpState} (read : (udpLayerTakes mem).pull u now = ok (.Nothing, out))
      (stop : single = true ∨ out.turn = u.turn) : UdpPullAllReads mem now single u [] out
  | step {u mid out : UdpState} {p : layer.Pulled Ab} {reads : List (layer.Pulled Ab × UdpState)}
      (read : (udpLayerTakes mem).pull u now = ok (p, mid))
      (more : p ≠ .Nothing ∨ (single = false ∧ mid.turn ≠ u.turn))
      (rest : UdpPullAllReads mem now single mid reads out) :
      UdpPullAllReads mem now single u ((p, mid) :: reads) out

/-- The reports of a list of answers, in order. -/
def udpPullReports (answers : List (layer.Pulled Ab)) : List Ab :=
  answers.filterMap fun p => match p with | .Up report => some report | _ => none

/-- What a drain loop has shown about its result: the reads it made, and the notes it took of
their reports. -/
private abbrev Drained (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64) (single : Bool)
    (s out : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∃ reads, UdpPullAllReads udp.fictionet_layer_udpmemoryMemoryInst now single s.udp reads out.udp ∧
    UdpSetAfter udp s out out.udp (udpPullReports (reads.map Prod.fst))

private theorem Drained.last {udp : sockets.UdpMemory UM UE U P Rows Addr} {now : U64} {single : Bool}
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (false, out))
    (stop : single = true ∨ out.udp.turn = s.udp.turn) : Drained udp now single s out := by
  obtain ⟨p, read, idle, noted⟩ := pull_once_inv once
  cases p with
  | Nothing => exact ⟨[], .last read stop, noted⟩
  | _ => cases idle

private theorem Drained.step {udp : sockets.UdpMemory UM UE U P Rows Addr} {now : U64} {single b : Bool}
    {s mid out : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (b, mid))
    (more : b = true ∨ (single = false ∧ mid.udp.turn ≠ s.udp.turn)) (rest : Drained udp now single mid out) :
    Drained udp now single s out := by
  obtain ⟨p, read, idle, noted⟩ := pull_once_inv once
  obtain ⟨reads, rest, others⟩ := rest
  refine ⟨(p, mid.udp) :: reads, .step read (more.imp_left ?_) rest, ?_⟩
  · rintro rfl rfl
    cases idle
  · cases p <;> exact noted.trans others

/-- One loop of `pull_single`, by the induction principle of its fixed point. -/
local macro "single_loop_reads" induct:term : tactic => `(tactic| (
  refine ($induct) ?_ ?_
  · exact Loop.answers_admissible1 _
  · intro loop ih u u' run
    obtain ⟨⟨b, u1⟩, once, run⟩ := Library.bind_ok_inv run
    cases b with
    | false => cases Library.ok_inj run; exact Drained.last once (.inl rfl)
    | true => exact Drained.step once (.inl rfl) (ih u1 u' run)))

/-- What native `pull_all` read. On one row whose first entry may go, native code
leaves the last read out: `last` is then the answer it would give, and it leaves
the state as it was. The entries take one note for each refusal among the reports. -/
theorem udp_pull_all_reads (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok out) :
    ∃ (rows : Usize) (reads : List (layer.Pulled Ab × UdpState)),
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows =
        ok rows ∧
      UdpPullAllReads udp.fictionet_layer_udpmemoryMemoryInst now (decide (rows = 1#usize)) s.udp reads out.udp ∧
      UdpSetAfter udp s out out.udp (udpPullReports (reads.map Prod.fst)) := by
  unfold sockets.udp.UdpSockets.pull_all at run
  obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
  suffices Drained udp now (decide (rows = 1#usize)) s out from
    let ⟨reads, done, noted⟩ := this; ⟨rows, reads, count, done, noted⟩
  split at run
  · rename_i single
    rw [decide_eq_true single]
    have loop0 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop0 udp u now = ok u' →
        Drained udp now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop0.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained udp now true u u'))
    have loop1 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop1 udp u now = ok u' →
        Drained udp now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop1.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained udp now true u u'))
    have loop2 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop2 udp u now = ok u' →
        Drained udp now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop2.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained udp now true u u'))
    have loop3 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop3 udp u now = ok u' →
        Drained udp now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop3.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained udp now true u u'))
    have loop4 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop4 udp u now = ok u' →
        Drained udp now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop4.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained udp now true u u'))
    unfold sockets.udp.UdpSockets.pull_single at run
    cases owed : s.udp.send_error with
    | some _ =>
      simp only [owed, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
      exact loop4 _ _ run
    | none =>
      simp only [owed, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
      by_cases clear : s.udp.deferred_at = core.num.U64.MAX
      · simp only [clear, ↓reduceIte] at run
        obtain ⟨place, row, run⟩ := Library.bind_ok_inv run
        cases place with
        | none =>
          exact loop0 _ _ run
        | some sock =>
          obtain ⟨front, head, run⟩ := Library.bind_ok_inv run
          cases front with
          | none =>
            exact loop1 _ _ run
          | some m =>
            obtain ⟨b, sendable, run⟩ := Library.bind_ok_inv run
            cases b with
            | true =>
              cases Library.ok_inj run
              rw [single] at count
              exact ⟨[], .last (UdpLayerSim.pull_sendable_single _ s.udp now sock m count row head owed clear sendable)
                (.inl rfl), .nil _ _⟩
            | false =>
              exact loop2 _ _ run
      · simp only [clear, ↓reduceIte] at run
        exact loop3 _ _ run
  · rename_i several
    rw [decide_eq_false several]
    rw [pull_heads_eq] at run
    have heads : ∀ st res, sockets.udp.UdpSockets.pull_heads_loop udp st now = ok res →
        Drained udp now false st (udpSetOf res) := by
      apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp now
        (motive := fun loop => ∀ st res, loop st = ok res → Drained udp now false st (udpSetOf res))
      · exact Loop.answers_admissible1 _
      · intro loop ih st res run
        obtain ⟨⟨b, u1⟩, once, run⟩ := Library.bind_ok_inv run
        cases b with
        | true => exact Drained.step once (.inl rfl) (ih u1 res run)
        | false =>
          change (if u1.udp.turn = st.udp.turn then _ else _) = ok res at run
          split at run
          · rename_i stays
            cases Library.ok_inj run; exact Drained.last once (.inr stays)
          · rename_i moved
            exact Drained.step once (.inr ⟨rfl, moved⟩) (ih u1 res run)
    obtain ⟨res, drain, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact heads s res drain

#print axioms udp_pull_all_reads

end StackGlue.Poll
