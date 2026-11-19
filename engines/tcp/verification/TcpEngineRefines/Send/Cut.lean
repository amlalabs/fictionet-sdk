import TcpEngineRefines.Send.Extend

/-! # An acknowledgment cuts the packed text

`SendReach.cut ack` drops the entries an acknowledgment covers and trims
the first one it covers in part (RFC 9293 section 3.10.7.4). `Ranges::release`
drops the first `k = min text.length (ack - base)` octets of the retained
text. `cut_text` shows they agree on a packed, chained queue: the cut
queue's text is the old text less its first `k` octets, and the cut queue
is packed from `base + k`. `packed_le` then gives every surviving entry's
text start at or after `base + k`, which `sentView_shift` needs.
-/

namespace TcpEngineRefines

open TcpSpec TcpSpec.SendReach

/-- Every entry of a packed queue starts its text at or after the base. -/
theorem packed_le : ∀ (b : Int) (l : List Sent), Packed b l →
    ∀ s ∈ l, b ≤ s.start + (if s.syn then 1 else 0)
  | _, [], _, _, h => absurd h List.not_mem_nil
  | b, x :: rest, ⟨hx, _, hrest⟩, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · have := packed_le _ rest hrest s hs
      omega

/-- The octets of text an entry's own positions carry before `ack`. -/
theorem after_data (x : Sent) (ack : Int) (low : x.start ≤ ack) :
    (x.after ack).data = x.data.drop (ack - (x.start + (if x.syn then 1 else 0))).toNat := by
  simp only [Sent.after]
  congr 1
  cases x.syn <;> simp
  omega

theorem after_start_syn (x : Sent) (ack : Int) (low : x.start ≤ ack) :
    (x.after ack).start + (if (x.after ack).syn then 1 else 0) =
      x.start + (if x.syn then 1 else 0) + (ack - (x.start + (if x.syn then 1 else 0))).toNat := by
  simp only [Sent.after]
  by_cases hs : x.syn = true
  · by_cases h0 : (ack - x.start).toNat = 0
    · simp only [hs, h0, Bool.true_and, decide_true, ↓reduceIte]; omega
    · simp only [hs, h0, Bool.true_and, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

/-- RFC 9293 section 3.10.7.4: on a packed chain, the cut queue's text is
the old text less its first `k` octets, and it is packed from `base + k`. -/
theorem cut_text (ack : Int) : ∀ (b lo hi : Int) (l : List Sent), Packed b l →
    Chain lo hi l → lo ≤ ack → ack ≤ hi →
    (cut ack l).flatMap (·.data) =
        (l.flatMap (·.data)).drop (min (l.flatMap (·.data)).length (ack - b).toNat) ∧
      Packed (b + (min (l.flatMap (·.data)).length (ack - b).toNat : Nat)) (cut ack l)
  | b, lo, hi, [], _, chain, _, _ => by
    simp [cut, Packed]
  | b, lo, hi, x :: rest, ⟨hx, hfin, hrest⟩, ⟨xs, xp, tail⟩, low, high => by
    have hlen : (x.length : Int) = (if x.syn then 1 else 0) + x.data.length +
        (if x.fin then 1 else 0) := by
      simp only [Sent.length]; push_cast; ring
    by_cases keep : ack < x.start + x.length
    · -- The head survives, trimmed; the rest is untouched.
      have restCut := cut_above _ _ ack rest tail (by omega)
      have hcut : cut ack (x :: rest) = x.after ack :: rest := by
        unfold cut at restCut ⊢
        simp only [List.filter_cons, decide_eq_true keep, ite_true, List.map_cons, restCut]
      have small : (ack - b).toNat ≤ x.data.length := by
        by_cases hf : x.fin
        · simp only [hf, ↓reduceIte] at hlen; omega
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hlen; omega
      have hk : min (((x :: rest).flatMap (·.data)).length) (ack - b).toNat = (ack - b).toNat := by
        simp only [List.flatMap_cons, List.length_append]; omega
      rw [hcut, hk]
      have hd := after_data x ack (by omega)
      rw [hx] at hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, hd]
        rw [List.drop_append_of_le_length small]
      · rw [after_start_syn x ack (by omega), hx]
      · intro ne
        simp only [Sent.after, hfin ne, Bool.false_and]
      · rw [hd, List.length_drop]
        have e : b + ((ack - b).toNat : Int) + ((x.data.length - (ack - b).toNat : Nat) : Int) =
            b + x.data.length := by omega
        rw [e]; exact hrest
    · -- The head is dropped whole.
      have hcut : cut ack (x :: rest) = cut ack rest := by
        unfold cut
        simp only [List.filter_cons, decide_eq_false keep, Bool.false_eq_true, ite_false]
      have ih := cut_text ack (b + x.data.length) (lo + x.length) hi rest hrest tail
        (by omega) high
      have past : (x.data.length : Int) ≤ ack - b := by
        cases hf : x.fin <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hlen <;> omega
      have hk : min (((x :: rest).flatMap (·.data)).length) (ack - b).toNat =
          x.data.length + min ((rest.flatMap (·.data)).length) (ack - (b + x.data.length)).toNat := by
        simp only [List.flatMap_cons, List.length_append]; omega
      rw [hcut, hk]
      refine ⟨?_, ?_⟩
      · rw [ih.1, List.flatMap_cons, List.drop_append,
          List.drop_eq_nil_of_le (Nat.le_add_right x.data.length _)]
        simp
      · have e : b + ((x.data.length + min ((rest.flatMap (·.data)).length)
            (ack - (b + x.data.length)).toNat : Nat) : Int) =
            b + x.data.length + (min ((rest.flatMap (·.data)).length)
              (ack - (b + x.data.length)).toNat : Nat) := by push_cast; ring
        rw [e]; exact ih.2

#print axioms cut_text
#print axioms packed_le

end TcpEngineRefines
