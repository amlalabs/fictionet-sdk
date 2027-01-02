import LinkLayer.Lemmas.Arp.FreedAt
import LinkLayer.Lemmas.Arp.NextArp

/-! # `Link::rearm_arp`: the ARP timer set anew

The one place proofs read it. The timer goes to the next request due or, with no place free, to the time the
first place comes free, whichever is earlier (`rearm_arp_spec`). It changes the timer alone, on any memory
(`rearm_arp_frame`), and reads the table, the count of addresses and the clock alone (`rearm_arp_same`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What the ARP timer says where `Link::rearm_arp` puts it. -/
structure ArpRearmed (s : lm.State) : Prop where
  /-- It is no later than any lookup has something to do. -/
  retry : 0 < s.addresses_len.val → ∀ n ∈ s.neighbours.val, isPending n.kept → n.want = .Yes →
    s.arp_due.val ≤ activeAt (arpRetryAt n)
  /-- It is off, or some row's time: when its lookup has something to do, or when it comes free, if that is to come. -/
  reached : s.arp_due.val = U64.max ∨ ∃ n ∈ s.neighbours.val,
    isPending n.kept ∧ s.arp_due.val = activeAt (arpRetryAt n) ∨ s.now.val < arpFreeAt n ∧ s.arp_due.val = activeAt (arpFreeAt n)
  /-- Where each row is asked for or not free yet, it is no later than any comes free. -/
  free : 0 < s.addresses_len.val → (∀ n ∈ s.neighbours.val, isPending n.kept ∧ n.want = .Yes ∨ s.now.val < arpFreeAt n) →
    ∀ n ∈ s.neighbours.val, s.arp_due.val ≤ arpFreeAt n

theorem rearm_arp_spec (s : lm.State) :
    ∃ due, Link.rearm_arp lm.mem s = ok { s with arp_due := due } ∧
      (0 < s.neighbours.val.length → ArpRearmed { s with arp_due := due }) := by
  obtain ⟨next, nextRun, none_, any⟩ := next_arp_spec s
  obtain ⟨freed, freedRun, least, free⟩ := freed_at_spec { s with arp_due := next }
  unfold Link.rearm_arp
  rw [nextRun, Std.bind_ok, freedRun, Std.bind_ok]
  by_cases full : 0 < s.addresses_len.val ∧ s.now.val < freed.val
  · obtain ⟨asked, post⟩ := ask_at_spec { s with arp_due := next } freed
    have guard : (s.addresses_len > 0#usize && s.now < freed) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact full
    refine ⟨asked.arp_due, ?_, fun some_ => ⟨fun pos n there waits wanted => ?_, ?_, fun _ _ n there => ?_⟩⟩
    · simp only [guard, ↓reduceIte, post.run]
      rw [post.frame]
    · have := (any pos).below n there waits wanted
      have due := post.due_eq
      dsimp only at due ⊢
      omega
    · obtain ⟨first, member, at_⟩ := free.resolve_left fun none_ => some_.ne' (List.length_eq_zero_iff.mpr none_.1)
      rcases min_choice (activeAt freed.val) next.val with is | is
      · exact .inr ⟨first, member, .inr ⟨at_ ▸ full.2, at_ ▸ post.due_eq.trans is⟩⟩
      · have due := post.due_eq.trans is
        exact (any full.1).reached.imp due.trans fun ⟨n, there, waits, _, value⟩ => ⟨n, there, .inl ⟨waits, due.trans value⟩⟩
    · exact post.due_eq.trans_le (((min_le_left _ _).trans (activeAt_le _)).trans (least n there))
  · have guard : (s.addresses_len > 0#usize && s.now < freed) = false := by
      rw [Bool.eq_false_iff]
      simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]; exact full
    refine ⟨next, by simp only [guard, Bool.false_eq_true, ↓reduceIte],
      fun some_ => ⟨fun pos => (any pos).below, ?_, fun pos kept n there => ?_⟩⟩
    · rcases Nat.eq_zero_or_pos s.addresses_len.val with zero | pos
      · exact .inl (none_ zero)
      · exact (any pos).reached.imp_right fun ⟨n, there, waits, _, value⟩ => ⟨n, there, .inl ⟨waits, value⟩⟩
    · have sooner {m : Neighbour} (member : m ∈ s.neighbours.val) (open_ : isPending m.kept ∧ m.want = .Yes) :
          next.val ≤ arpFreeAt m :=
        (((any pos).below m member open_.1 open_.2).trans (activeAt_le _)).trans (arpRetryAt_le_free open_.1)
      rcases kept n there with open_ | late
      · exact sooner there open_
      · obtain ⟨first, member, at_⟩ := free.resolve_left fun none_ => some_.ne' (List.length_eq_zero_iff.mpr none_.1)
        have gone : arpFreeAt first ≤ s.now.val := at_ ▸ Nat.le_of_not_lt fun later => full ⟨pos, later⟩
        exact (sooner member ((kept first member).resolve_right gone.not_gt)).trans (gone.trans late.le)

/-- What `Link::rearm_arp` leaves is what `rearm_arp_spec` says. -/
theorem ArpRearmed.of_run {s s' : lm.State} (some_ : 0 < s.neighbours.val.length)
    (run : Link.rearm_arp lm.mem s = ok s') : ArpRearmed s' := by
  obtain ⟨_, again, set⟩ := rearm_arp_spec s
  exact Library.ok_inj (again.symm.trans run) ▸ set some_

/-- It changes the ARP timer alone. -/
theorem rearm_arp_frame {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} (run : Link.rearm_arp mem s = ok s') :
    ∃ due, s' = { s with arp_due := due } := by
  unfold Link.rearm_arp at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · unfold Link.ask_at at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run <;> cases Library.ok_inj run <;> exact ⟨_, rfl⟩
  · cases Library.ok_inj run; exact ⟨_, rfl⟩

/-- It reads the ARP table, the count of addresses and the clock alone. -/
theorem rearm_arp_same {s t s' : lm.State} (rows : t.neighbours = s.neighbours)
    (count : t.addresses_len = s.addresses_len) (now : t.now = s.now) (run : Link.rearm_arp lm.mem s = ok s') :
    Link.rearm_arp lm.mem t = ok { t with arp_due := s'.arp_due } := by
  unfold Link.rearm_arp at run ⊢
  obtain ⟨next, nextRun, run⟩ := Library.bind_ok_inv run
  rw [next_arp_same rows count, nextRun, Std.bind_ok]
  obtain ⟨freed, freedRun, run⟩ := Library.bind_ok_inv run
  rw [freed_at_same (s := { s with arp_due := next }) (t := { t with arp_due := next }) rows, freedRun, Std.bind_ok]
  rw [← count, ← now] at run
  split at run <;> rename_i full
  · rw [ite_eq_left full]
    unfold Link.ask_at at run ⊢
    obtain ⟨at_, atRun, run⟩ := Library.bind_ok_inv run
    rw [atRun, Std.bind_ok]
    dsimp only at run ⊢
    split at run <;> rename_i early <;> cases Library.ok_inj run
    · exact ite_eq_left early
    · exact ite_eq_right early
  · cases Library.ok_inj run
    exact ite_eq_right full

/-- With no lookup open and no request made, it is off. -/
theorem ArpRearmed.idle {s : lm.State} (set : ArpRearmed s)
    (idle : ∀ n ∈ s.neighbours.val, ¬ isPending n.kept ∧ n.asked = .Never) : s.arp_due = core.num.U64.MAX := by
  apply UScalar.eq_of_val_eq
  rw [u64_max_val]
  rcases set.reached with never | ⟨n, member, ⟨waits, -⟩ | ⟨late, -⟩⟩
  · exact never
  · exact absurd waits (idle n member).1
  · rw [arpFreeAt, ite_eq_right (idle n member).1, (idle n member).2] at late
    exact absurd late (Nat.not_lt_zero _)

end LinkLayerArp
