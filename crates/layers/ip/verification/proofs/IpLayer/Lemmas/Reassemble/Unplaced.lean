import IpLayer.Effect.Host.Room
import IpLayer.Inv.IpInv
import IpLayer.Lemmas.Reassemble.MoreFree

/-! # `Ip::unplaced`: whether a fragment finds no place

It is the rules' `Unplaced` (`unplaced_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **`Ip::unplaced`**: the datagram of `key` has no reassembly, and those on hand and the messages past the ring have
every slot. -/
theorem unplaced_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (table : ReasmInv mem cfg s.reasm q.reasm)
    (free : s.reasm.holding = s.reasm.count) (messages : q.messages = s.host.icmp.len.val)
    (ring : q.ring = s.host.icmp.most.val) (slots : q.slots = s.reasm.count.val) {key : reasm.Key}
    (canonical : KeyCanonical key) :
    ∃ none_, Ip.unplaced mem s key = ok none_ ∧ (none_ = true ↔ Whole.Unplaced q (keyOf key)) := by
  obtain ⟨kept, waits, kept_val⟩ := IpEffect.waiting_eq mem s.host.icmp
  rw [← messages, ← ring] at kept_val
  change kept.val = q.waiting at kept_val
  obtain ⟨_, _, at_, find⟩ := reasm_find_spec mem _ s.reasm q.reasm key table canonical
  have missing : at_ = s.reasm.count ↔ ∀ r, (keyOf key, r) ∉ q.reasm := by
    refine ⟨find.missing, fun gone => UScalar.eq_of_val_eq (Nat.le_antisymm find.le_count (Nat.le_of_not_lt fun inside => ?_))⟩
    obtain ⟨_, r, found⟩ := find.found inside
    exact gone r found.mem
  unfold Ip.unplaced Whole.Unplaced Whole.State.taken
  rw [waits, bind_ok, more_free_than_spec table free, bind_ok, find.ok_eq, bind_ok]
  by_cases none_waits : kept > 0#usize
  · have some_ : 0 < kept.val := none_waits
    by_cases free : kept.val + q.reasm.length < s.reasm.count.val
    · exact ⟨false, by simp [none_waits, free], by simp; omega⟩
    · exact ⟨decide (at_ = s.reasm.count), by simp only [none_waits, free, decide_false, Bool.false_eq_true, ↓reduceIte],
        by rw [decide_eq_true_iff, missing]; exact (and_iff_right ⟨by omega, by omega⟩).symm⟩
  · have none_ : ¬ 0 < kept.val := none_waits
    exact ⟨false, by simp only [none_waits, ↓reduceIte], by simp; omega⟩

end IpLayerReassemble
