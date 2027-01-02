import TcpLayer.Effect.Tcp.QueueOwedRing
import TcpLayer.Lemmas.Queue.Marks

/-! # The replies owed stay owed

`QueueStays s s'`: `s'` owes each reply that `s` owes in the same place, with its mark if it had one. Only a segment
that leaves, or is refused, takes a reply out of the queue. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' s'' : Tcp M Bf Rn Rw Ow}

/-- `s'` owes each reply of `s` in its place, with its mark if it had one. -/
def QueueStays (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst,
    OwedRing lw s → OwedRing lw s' ∧ s.owed_len.val ≤ s'.owed_len.val ∧
      ∀ nth < s.owed_len.val, ∀ owed, owedAt lw s nth = some owed →
        ∃ mark, owedAt lw s' nth = some { owed with goes_first := owed.goes_first || mark }

theorem QueueStays.of_same (owed : s'.owed = s.owed) (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    QueueStays mem s s' := fun lw ring =>
  ⟨⟨by rw [owed, start]; exact ring.start_lt, by rw [owed, len]; exact ring.len_le⟩, len ▸ le_rfl, fun nth _ item at_ =>
    ⟨false, by rw [Bool.or_false]; unfold owedAt at at_ ⊢; rwa [owed, start]⟩⟩

theorem QueueStays.trans (first : QueueStays mem s s') (second : QueueStays mem s' s'') : QueueStays mem s s'' := fun lw ring => by
  obtain ⟨ring, len, items⟩ := first lw ring
  obtain ⟨ring, len', items'⟩ := second lw ring
  refine ⟨ring, len.trans len', fun nth inside owed at_ => ?_⟩
  obtain ⟨mark, at_⟩ := items nth inside owed at_
  obtain ⟨mark', at_⟩ := items' nth (inside.trans_le len) _ at_
  exact ⟨mark || mark', by simpa only [Bool.or_assoc] using at_⟩

theorem QueueStays.of_queued {owed : Owed} {room : Bool} (run : Tcp.queue_owed mem s owed = ok (room, s')) : QueueStays mem s s' :=
  fun _ ring =>
    have queued := Tcp.queue_owed_spec ring run
    ⟨queued.ring, queued.len ▸ Nat.le_add_right .., fun nth inside _ at_ =>
      ⟨false, by rw [Bool.or_false]; exact (queued.places nth inside).trans at_⟩⟩

theorem QueueStays.of_marked {ends : conn.Ends} (run : Tcp.owed_go_first mem s ends = ok s') :
    QueueStays mem s s' := fun lw ring => by
  obtain ⟨owed, rfl, marked⟩ := owed_go_first_marks lw run
  have same : SameButMarks (lw.view owed) (lw.view s.owed) := marked.same
  refine ⟨⟨same.length ▸ ring.start_lt, same.length ▸ ring.len_le⟩, le_rfl, fun nth _ item at_ => ?_⟩
  unfold owedAt ringAt at at_ ⊢
  rw [same.length]
  exact marked.kept at_

end TcpEffect
