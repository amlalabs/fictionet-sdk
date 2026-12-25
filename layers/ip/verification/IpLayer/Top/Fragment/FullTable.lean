import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero

/-! # A fragment that finds no place

`full_none_due`: when every place is in use and the datagram has none, nothing in the table is past its
deadline. `frag6_no_slot`: such an IPv6 fragment is dropped, or it is one of an abandoned datagram, whose
reassembly stays as it was; only its place in the RFC table's list changes, and `ReasmInv.reordered` lets
it. `fragDrop6_of_read`: the reasons a fragment is dropped for its own sake are those the rule names. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A table that took in one more reassembly had a slot free for it. -/
theorem slot_was_free {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : List (Key × Reassembly)} {e : Key × Reassembly}
    (after : ReasmInv mem cfg r (q ++ [e])) : q.length < r.count.val := by
  have := reasm_length_le after
  rwa [List.length_append, List.length_singleton] at this

/-- With no reassembly of `k` left and every slot in use, `k` had none before the expiry either, since the slot of
one that ended is free. So none at all is left past its deadline. -/
theorem full_none_due {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : List (Key × Reassembly)} {k : Key} {t : Nat}
    (before : ReasmInv mem cfg r q) (left : q0 ⊆ q) (distinct : q0.Pairwise fun a b => a.1 ≠ b.1)
    (none_due : (∀ e, (k, e) ∉ q) → ∀ e ∈ q0, t < e.2.deadline)
    (gone : ∀ e, (k, e) ∉ q0) (full : r.count.val ≤ q0.length) : ∀ e ∈ q0, t < e.2.deadline :=
  none_due fun e held => by
    have apart : ((k, e) :: q0).Nodup :=
      List.nodup_cons.mpr ⟨gone e, distinct.imp fun hne same => hne (congrArg Prod.fst same)⟩
    have fewer := (List.subperm_of_subset apart (List.cons_subset.mpr ⟨held, left⟩)).length_le
    rw [List.length_cons] at fewer
    have := reasm_length_le before
    omega

end IpLayerExpire

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host drops a fragment without data, one whose Fragment header starts past octet 128, and one
whose data ends past the `room` of a slot, which is 1,460 octets or more where IPv6 runs. -/
theorem fragDrop6_of_read {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {p : List UInt8} {position room start length : Nat}
    (after_header : 40 ≤ position) (holds : 1280 ≤ c.mtu.val → 1460 ≤ room)
    (starts : (piece6 p (limit6 p) position).start = start)
    (carries : (piece6 p (limit6 p) position).bytes.length = length)
    (why : length = 0 ∨ 128 < position ∨ room < start + length) :
    FragDrop6 (hostOf c e4 e6 g4 g6) ipChoices p position := by
  rcases why with empty | far | long
  · exact Or.inl (List.eq_nil_of_length_eq_zero (carries.trans empty))
  · exact Or.inr (Or.inr (Or.inr ⟨128, rfl, far⟩))
  · by_cases runs : 1280 ≤ c.mtu.val
    · refine Or.inr (Or.inl ?_)
      have := holds runs
      unfold Fragment.finish; rw [starts, carries]; omega
    · exact Or.inr (Or.inr (Or.inl (Nat.lt_of_not_le runs)))

/-- The slots match the RFC table by its entries, not by their order. -/
theorem _root_.IpLayerReassemble.ReasmInv.reordered {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {cfg : HostConfig} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {before entries : List (Key × Reassembly)}
    (inv : ReasmInv mem cfg r before) (same : ∀ e, e ∈ entries ↔ e ∈ before)
    (distinct : entries.Pairwise fun a b => a.1 ≠ b.1) : ReasmInv mem cfg r entries where
  wf := inv.wf
  pairwise := distinct
  matchSlices ss bs slots octets := by
    obtain ⟨wake, matched, slot_of⟩ := inv.matchSlices ss bs slots octets
    exact ⟨wake,
      fun i below inside active =>
        let ⟨r, held, fits⟩ := matched i below inside active
        ⟨r, (same _).mpr held, fits⟩,
      fun k r held => slot_of k r ((same _).mp held)⟩

/-- The entries of a table after the one of `k` is taken out and put at the end. -/
private theorem mem_moved_last {entries : List (Key × Reassembly)} {k : Key} {r : Reassembly} (held : (k, r) ∈ entries)
    (distinct : entries.Pairwise fun a b => a.1 ≠ b.1) (e : Key × Reassembly) :
    e ∈ entries.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r)] ↔ e ∈ entries := by
  simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq]
  constructor
  · rintro (⟨here, _⟩ | rfl)
    · exact here
    · exact held
  · intro here
    by_cases keyed : e.1 = k
    · refine Or.inr ?_
      obtain ⟨key, r'⟩ := e
      obtain rfl : key = k := keyed
      rw [pairwise_unique_val distinct here held]
    · exact Or.inl ⟨here, keyed⟩

/-- A fragment without a slot: its datagram is new and every slot is in use, or its datagram is
abandoned, and nothing of it changes (RFC 5722 4). -/
theorem frag6_no_slot {cfg : HostConfig} {ch : Choices} {q : Whole.State} {now : Nat} {p : List UInt8}
    {group : Bool} {position field : Nat} (free : q.held = none) (well : WellFormed6 p)
    (addressed : Addressed6 cfg p)
    (walk : walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field)
    (queueable : Queueable cfg p (limit6 p) position) (distinct : q.reasm.Pairwise fun a b => a.1 ≠ b.1)
    (unexpired : ∀ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∈ q.reasm → now < r.deadline)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (no_slot : (∃ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∈ q.reasm ∧ r.abandoned = true) ∨
      ((∀ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∉ q.reasm) ∧
        q.slots ≤ q.reasm.length ∧ ∀ e ∈ q.reasm, now < e.2.deadline)) :
    Whole.Step cfg ch q (.dropFull6 now p group) q ∨
      (∃ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∈ q.reasm) ∧
      ∃ entries, (∀ e, e ∈ entries ↔ e ∈ q.reasm) ∧ (entries.Pairwise fun a b => a.1 ≠ b.1) ∧
        Whole.Step cfg ch q (.frag6 now p group position field) { q with reasm := entries } := by
  rcases no_slot with ⟨r, held, abandoned⟩ | ⟨absent, full, before⟩
  · refine Or.inr ⟨⟨r, held⟩, _, mem_moved_last held distinct,
      pairwise_append_fresh (pairwise_filter distinct _) _ r fun _ there => by
        simpa using (List.mem_filter.mp there).2, StepFrag6Facts.step (r' := r) ?_⟩
    exact
      { held_none := free, well_formed := well, addressed := addressed, walk := walk, queueable := queueable
        entry := Or.inr ⟨r, held, unexpired r held, Or.inl ⟨Or.inl abandoned, by rw [← abandoned]⟩⟩
        next_state := Or.inl ⟨unfinished _ held, rfl⟩ }
  · exact Or.inl (StepDropFull6Facts.step (position := position)
      { held_none := free, input := ⟨well, addressed, ⟨_, walk⟩, queueable⟩, full
        in_use := fun e there => ⟨fun keyed => absent e.2 (by rw [← keyed]; exact there), before e there⟩
        state_eq := rfl })

end IpLayerV6
