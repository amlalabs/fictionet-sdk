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

/-- One native `pull_once`: it says whether the pull answered anything. -/
private theorem pull_once_read (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : UdpState} {now : U64} {b : Bool} (run : sockets.udp.pull_once mem u now = ok (b, u')) :
    ∃ p, (udpLayerTakes mem).pull u now = ok (p, u') ∧ (b = false ↔ p = .Nothing) := by
  unfold sockets.udp.pull_once at run
  obtain ⟨⟨p, u1⟩, native, run⟩ := Library.bind_ok_inv run
  cases p <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨_, native, by simp⟩)

/-- What a drain loop has shown about its result. -/
private abbrev Drained (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (now : U64) (single : Bool)
    (u out : UdpState) : Prop :=
  ∃ reads, UdpPullAllReads mem now single u reads out

private theorem Drained.last {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {now : U64}
    {single : Bool} {u out : UdpState} (once : sockets.udp.pull_once mem u now = ok (false, out))
    (stop : single = true ∨ out.turn = u.turn) : Drained mem now single u out := by
  obtain ⟨p, read, idle⟩ := pull_once_read mem once
  obtain rfl := idle.mp rfl
  exact ⟨[], .last read stop⟩

private theorem Drained.step {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {now : U64}
    {single b : Bool} {u mid out : UdpState} (once : sockets.udp.pull_once mem u now = ok (b, mid))
    (more : b = true ∨ (single = false ∧ mid.turn ≠ u.turn)) (rest : Drained mem now single mid out) :
    Drained mem now single u out := by
  obtain ⟨p, read, idle⟩ := pull_once_read mem once
  obtain ⟨reads, rest⟩ := rest
  exact ⟨_, .step read (more.imp_left fun h none_ => by rw [idle.mpr none_] at h; cases h) rest⟩

/-- The result of the loop over several rows: the UDP state `u`, and the other
fields of `s`. -/
private def headsResult (s : sockets.udp.UdpSockets UM UE U P Rows Addr) (u : UdpState) :
    U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
      Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize × U64 × U64 ×
      fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
      UE × Usize × Usize × Usize × Usize × Usize :=
  (s.set, u.rows, u.turn, u.chosen, u.source4, u.source6, u.addresses, u.size4_max, u.size6_max,
    u.send_error, u.send_error_at, u.ephemeral_key, u.ephemeral_binds, u.deferred_at, u.bootstrap, u.too_big,
    s.entries, s.count, s.queue_entries, s.queue_bytes, s.payload4_max, s.payload6_max)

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
the state as it was. -/
theorem udp_pull_all_reads (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok out) :
    ∃ (rows : Usize) (reads : List (layer.Pulled Ab × UdpState)),
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows =
        ok rows ∧
      UdpPullAllReads udp.fictionet_layer_udpmemoryMemoryInst now (decide (rows = 1#usize)) s.udp reads out.udp ∧
      out = { s with udp := out.udp } := by
  unfold sockets.udp.UdpSockets.pull_all at run
  obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
  suffices Drained udp.fictionet_layer_udpmemoryMemoryInst now (decide (rows = 1#usize)) s.udp out.udp ∧
      out = { s with udp := out.udp } from
    let ⟨⟨reads, done⟩, frame⟩ := this; ⟨rows, reads, count, done, frame⟩
  split at run
  · rename_i single
    rw [decide_eq_true single]
    have loop0 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop0 udp u now = ok u' →
        Drained udp.fictionet_layer_udpmemoryMemoryInst now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop0.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained _ now true u u'))
    have loop1 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop1 udp u now = ok u' →
        Drained udp.fictionet_layer_udpmemoryMemoryInst now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop1.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained _ now true u u'))
    have loop2 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop2 udp u now = ok u' →
        Drained udp.fictionet_layer_udpmemoryMemoryInst now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop2.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained _ now true u u'))
    have loop3 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop3 udp u now = ok u' →
        Drained udp.fictionet_layer_udpmemoryMemoryInst now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop3.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained _ now true u u'))
    have loop4 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop4 udp u now = ok u' →
        Drained udp.fictionet_layer_udpmemoryMemoryInst now true u u' := by
      single_loop_reads (sockets.udp.UdpSockets.pull_single_loop4.fixpoint_induct udp now
        (motive := fun loop => ∀ u u', loop u = ok u' → Drained _ now true u u'))
    unfold sockets.udp.UdpSockets.pull_single at run
    cases owed : s.udp.send_error with
    | some _ =>
      simp only [owed, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact ⟨loop4 _ _ drain, rfl⟩
    | none =>
      simp only [owed, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
      by_cases clear : s.udp.deferred_at = core.num.U64.MAX
      · simp only [clear, ↓reduceIte] at run
        obtain ⟨place, row, run⟩ := Library.bind_ok_inv run
        cases place with
        | none =>
          obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact ⟨loop0 _ _ drain, rfl⟩
        | some sock =>
          obtain ⟨front, head, run⟩ := Library.bind_ok_inv run
          cases front with
          | none =>
            obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
            exact ⟨loop1 _ _ drain, rfl⟩
          | some m =>
            obtain ⟨b, sendable, run⟩ := Library.bind_ok_inv run
            cases b with
            | true =>
              cases Library.ok_inj run
              rw [single] at count
              exact ⟨⟨[], .last (UdpLayerSim.pull_sendable_single _ s.udp now sock m count row head owed clear sendable)
                (.inl rfl)⟩, rfl⟩
            | false =>
              obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
              exact ⟨loop2 _ _ drain, rfl⟩
      · simp only [clear, ↓reduceIte] at run
        obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact ⟨loop3 _ _ drain, rfl⟩
  · rename_i several
    rw [decide_eq_false several]
    unfold sockets.udp.UdpSockets.pull_heads at run
    have heads : ∀ st res, sockets.udp.UdpSockets.pull_heads_loop udp st now = ok res →
        ∃ u, Drained udp.fictionet_layer_udpmemoryMemoryInst now false st.udp u ∧ res = headsResult st u := by
      apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp now
        (motive := fun loop => ∀ st res, loop st = ok res →
          ∃ u, Drained udp.fictionet_layer_udpmemoryMemoryInst now false st.udp u ∧ res = headsResult st u)
      · exact Loop.answers_admissible1 _
      · intro loop ih st res run
        obtain ⟨⟨b, u1⟩, once, run⟩ := Library.bind_ok_inv run
        cases b with
        | true =>
          obtain ⟨u, rest, frame⟩ := ih { st with udp := u1 } res run
          exact ⟨u, Drained.step once (.inl rfl) rest, frame⟩
        | false =>
          change (if u1.turn = st.udp.turn then _ else _) = ok res at run
          split at run
          · rename_i stays
            cases Library.ok_inj run; exact ⟨u1, Drained.last once (.inr stays), rfl⟩
          · rename_i moved
            obtain ⟨u, rest, frame⟩ := ih { st with udp := u1 } res run
            exact ⟨u, Drained.step once (.inr ⟨rfl, moved⟩) rest, frame⟩
    obtain ⟨res, drain, run⟩ := Library.bind_ok_inv run
    obtain ⟨u, done, rfl⟩ := heads s res drain
    cases Library.ok_inj run
    exact ⟨done, rfl⟩

#print axioms udp_pull_all_reads

end StackGlue.Poll
