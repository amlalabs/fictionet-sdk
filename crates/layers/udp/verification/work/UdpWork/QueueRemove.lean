import FictionetLayerUdpCounted.Socket_drop_send
import FictionetLayerUdpCounted.Queue_failed_v6_loop
import UdpLayer.Lemmas.QueueRemove
import UdpWork.QueueMoves

/-! # The work of taking a datagram out of a queue

`Queue.remove` closes the hole the datagram leaves: the run of octets beside it moves over its octets
(at most the queue's `T` octets) and the entries beside it move or are named anew (at most `E`).
`Queue.failed_v6` reads each entry at most once. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

universe u v

variable {M : Type u} {P : Type v}

/-- The queue holds at most `E` datagrams, in at most `T` octets of storage. -/
structure Queue.Within (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (T E : Nat) : Prop where
  /-- Its datagrams. -/
  entries : q.len.val ≤ E
  /-- Where its octets end. -/
  tail : q.tail.val ≤ T
  /-- Its storage. -/
  octets : ∀ p back, mutP.as_mut q.payload = ok (p, back) → p.length ≤ T

unseal Bounded in
/-- A run moves up inside the storage, in four steps an octet. -/
theorem Queue.move_up.work_le (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P)
    (from_ end_ gap : Usize) (some_ : 0 < gap.val) {T : Nat}
    (octets : ∀ p back, mutP.as_mut q.payload = ok (p, back) → p.length ≤ T) :
    Bounded (Queue.move_up refM mutM refP mutP q from_ end_ gap) (T * 4 + 1) := by
  intro q' cost run
  have rounds := (Queue.move_up.rounds_le refM mutM refP mutP q from_ end_ gap some_).run_le run
  rcases UdpQueue.move_up_end mutP ((Queue.move_up.erase refM mutM refP mutP q from_ end_ gap q').2 ⟨cost, run⟩) with
    done | ⟨pay, back, read, inside⟩
  · omega
  · have := octets pay back read
    omega

theorem Queue.close_run.work_le (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (before : Usize)
    {T E : Nat} (within : Queue.Within mutP q T E) (queued : before.val < q.len.val) :
    Bounded (Queue.close_run refM mutM refP mutP q before) (T * 4 + E * 5 + 5) := by
  have := within.entries
  have := within.tail
  have octets := within.octets
  have positive : ∀ gap : Usize, ¬ gap = 0#usize → 0 < gap.val := fun gap some_ => by scalar_tac
  have up := fun from_ end_ gap some_ => Queue.move_up.work_le refM mutM refP mutP q from_ end_ gap some_ octets
  have down := Queue.move_down.rounds_le refM mutM refP mutP q
  have kept := fun q' next end_ gap c => @Queue.move_down.len _ _ refM mutM refP mutP q q' next end_ gap c
  unfold Queue.close_run Queue.rebase Queue.move_entries
  bound_done_split

/-- Taking out one datagram. -/
theorem Queue.remove.work_le (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (before : Usize)
    {T E : Nat} (within : Queue.Within mutP q T E) :
    Bounded (Queue.remove refM mutM refP mutP q before) (T * 4 + E * 5 + 9) := by
  have close := fun queued => Queue.close_run.work_le refM mutM refP mutP q before within queued
  have inside : ¬ before ≥ q.len → before.val < q.len.val := Nat.lt_of_not_le
  unfold Queue.remove
  bound_done

/-- `failed_v6` reads each entry at most once. -/
theorem Queue.failed_v6_loop_rounds_le (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (before : Usize) :
    Bounded (Queue.failed_v6_loop refM mutM refP mutP before q) ((q.len.val - before.val) * 4 + 3) := by
  generalize hk : q.len.val - before.val = k
  induction k using Nat.strong_induction_on generalizing before with
  | _ k ih =>
  subst hk
  have queued : ∀ m c, (Queue.at refM mutM refP mutP q before).run = ok (some m, c) → before.val < q.len.val :=
    fun m c run => UdpQueue.at_some refM mutM refP mutP ((Queue.at.erase refM mutM refP mutP q before (some m)).2 ⟨c, run⟩)
  have IH : ∀ next : Usize, q.len.val - next.val < q.len.val - before.val →
      Bounded (Queue.failed_v6_loop refM mutM refP mutP next q) ((q.len.val - next.val) * 4 + 3) :=
    fun next less => ih _ less next rfl
  clear ih
  rw [Queue.failed_v6_loop]
  bound_walk_split
  bound_prep
  all_goals (clear IH; scalar_tac)

end fictionet_layer_udp.Counted

counted_work fictionet_layer_udp.Counted.Queue.failed_v6 {E : Nat} (_entries : self.len.val ≤ E)
counted_work fictionet_layer_udp.Counted.Socket.drop_send {T E : Nat}
  (within : fictionet_layer_udp.Counted.Queue.Within coreconvertAsMutPSliceU8Inst self.tx T E)
