import IpLayer.Lemmas.Reassemble.Unplaced
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero

/-! # A fragment that finds no place

`full_none_due`: when every place is in use and the datagram has none, nothing in the table is past its
deadline. `frag6_no_slot`: a fragment of an abandoned datagram leaves the reassembly table unchanged.
`fragDrop6_of_read`: the reasons a fragment is dropped for its own sake are those the rule names. -/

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
theorem fragDrop6_of_read {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {p : List UInt8} {position room start length : Nat}
    (after_header : 40 ≤ position) (holds : 1280 ≤ c.mtu.val → 1460 ≤ room)
    (starts : (piece6 p (limit6 p) position).start = start)
    (carries : (piece6 p (limit6 p) position).bytes.length = length)
    (why : length = 0 ∨ 128 < position ∨ room < start + length) :
    FragDrop6 (hostOf c e4 e6 g4 g6) ipChoices q p position := by
  rcases why with empty | far | long
  · exact Or.inl (List.eq_nil_of_length_eq_zero (carries.trans empty))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨128, rfl, far⟩)))
  · by_cases runs : 1280 ≤ c.mtu.val
    · refine Or.inr (Or.inl ?_)
      have := holds runs
      unfold Fragment.finish; rw [starts, carries]; omega
    · exact Or.inr (Or.inr (Or.inl (Nat.lt_of_not_le runs)))

/-- A fragment of an abandoned datagram leaves the reassembly table unchanged (RFC 5722 4). -/
theorem frag6_no_slot {cfg : HostConfig} {ch : Choices} {q : Whole.State} {now : Nat} {p : List UInt8}
    {group : Bool} {position field : Nat} (free : q.held = none) (well : WellFormed6 p)
    (addressed : Addressed6 cfg p)
    (walk : walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field)
    (queueable : Queueable cfg p (limit6 p) position) (distinct : q.reasm.Pairwise fun a b => a.1 ≠ b.1)
    (unexpired : ∀ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∈ q.reasm → now < r.deadline)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (abandoned : ∃ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∈ q.reasm ∧ r.abandoned = true) :
    Whole.Step cfg ch q (.frag6 now p group position field) q := by
  obtain ⟨r, held, is_abandoned⟩ := abandoned
  set k := Key.v6 (source6 p) (destination6 p) (fragId p position)
  have keep_eq : q.keep k r = q.reasm := by
    unfold Whole.State.keep
    have hany : (q.reasm.any fun e => decide (e.1 = k)) = true :=
      List.any_eq_true.mpr ⟨(k, r), held, by simp⟩
    simp only [hany, ↓reduceIte]
    refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
    by_cases hk : e.1 = k
    · simp only [hk, ↓reduceIte]
      cases e with
      | mk k' r' =>
        dsimp only at hk
        subst hk
        exact congrArg (k, ·) (pairwise_unique_val distinct held he)
    · simp only [hk, ↓reduceIte]; rfl
  exact StepFrag6Facts.step (r' := r)
    { held_none := free, well_formed := well, addressed := addressed, walk := walk, queueable := queueable
      entry := Or.inr ⟨r, held, unexpired r held, Or.inl ⟨Or.inl is_abandoned, by rw [← is_abandoned]⟩⟩
      next_state := Or.inl ⟨unfinished _ held, by rw [keep_eq]⟩ }

end IpLayerV6
