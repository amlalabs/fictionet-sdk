import TcpProtoSpec.Progress
import RfcFormTcpReading

/-! # The retransmission timeout of a host that keeps it in whole milliseconds

`wholeRto` is the timeout RFC 6298 asks for after a log, in whole milliseconds: a measured one is
rounded up, and it is the host's own that is doubled. Only a sample or a timer that runs out moves
it, and starting data after a short SYN timeout. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerRtoWhole
variable {Message : Type}

/-- The timeout in whole milliseconds after a measurement. A microsecond is allowed for what the two
gather; none while SRTT and 4 * RTTVAR are whole, since then neither was ever rounded. -/
def measuredRto (p : RtoProfile) (srtt rttvar : Rat) : Rat :=
  let exact := srtt + max p.granularity (4 * rttvar)
  p.bound (if srtt.den = 1 ∧ (4 * rttvar).den = 1 then exact else (exact + 1 / 1000).ceil)

/-- The retransmission timeout of a host that has it in whole milliseconds, after the log. It is the host's own that is
doubled: "The host MUST set RTO <- RTO * 2" (RFC 6298 5.5). -/
def wholeRto (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Rat :=
  (prefixes tr).foldl (fun whole pe =>
    let before := rtoAfter p a pe.1
    let after := rtoAfter p a (pe.1 ++ [pe.2])
    if before.backoffs < after.backoffs then p.cap.elim (2 * whole) (min (2 * whole))
    else match pe.2, after.estimate with
      | .rtt .., some (srtt, rttvar) => measuredRto p srtt rttvar
      | _, _ => if after.rto = before.rto then whole else after.rto) p.initial

theorem wholeRto_snoc (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    wholeRto p a (tr ++ [e]) =
      if (rtoAfter p a tr).backoffs < (rtoAfter p a (tr ++ [e])).backoffs then
        p.cap.elim (2 * wholeRto p a tr) (min (2 * wholeRto p a tr))
      else match e, (rtoAfter p a (tr ++ [e])).estimate with
        | .rtt .., some (srtt, rttvar) => measuredRto p srtt rttvar
        | _, _ => if (rtoAfter p a (tr ++ [e])).rto = (rtoAfter p a tr).rto then wholeRto p a tr
          else (rtoAfter p a (tr ++ [e])).rto := by
  conv_lhs => unfold wholeRto
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem rtoAfter_snoc (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    rtoAfter p a (tr ++ [e]) = rtoStep p a (rtoAfter p a tr) (tr, e) := by
  conv_lhs => unfold rtoAfter
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- What an entry that is no sample does to the exact timeout: it backs it off, leaves it, or starts
data after a short SYN timeout, which can be done once. -/
theorem step_no_sample (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) {e : Entry Message}
    (noSample : e.isRtt = false) :
    (rtoAfter p a tr).backoffs ≤ (rtoAfter p a (tr ++ [e])).backoffs ∧
      ((rtoAfter p a (tr ++ [e])).backoffs = (rtoAfter p a tr).backoffs →
        ((rtoAfter p a (tr ++ [e])).rto = (rtoAfter p a tr).rto ∧
          (rtoAfter p a (tr ++ [e])).shortSyn = (rtoAfter p a tr).shortSyn) ∨
        ((rtoAfter p a tr).shortSyn = true ∧ (rtoAfter p a (tr ++ [e])).shortSyn = false)) := by
  rw [rtoAfter_snoc]
  generalize rtoAfter p a tr = st
  cases e with
  | rtt t r => cases noSample
  | timerExpired t =>
    unfold rtoStep
    dsimp only
    by_cases due : (earliestRtoPosition a tr).isSome = true
    · simp only [due, ↓reduceIte]
      split <;> exact ⟨by simp, fun same => by simp at same⟩
    · simp only [due, ↓reduceIte, Bool.false_eq_true]
      split
      · rename_i begins
        simp only [Bool.and_eq_true] at begins
        exact ⟨Nat.le_refl _, fun _ => Or.inr ⟨begins.1.1, rfl⟩⟩
      · exact ⟨Nat.le_refl _, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | _ =>
    unfold rtoStep
    dsimp only
    split
    · rename_i begins
      simp only [Bool.and_eq_true] at begins
      exact ⟨Nat.le_refl _, fun _ => Or.inr ⟨begins.1.1, rfl⟩⟩
    · exact ⟨Nat.le_refl _, fun _ => Or.inl ⟨rfl, rfl⟩⟩

theorem run_no_sample (p : RtoProfile) (a : Agreed) (tr es : List (Entry Message))
    (noSamples : ∀ e ∈ es, e.isRtt = false) :
    (rtoAfter p a tr).backoffs ≤ (rtoAfter p a (tr ++ es)).backoffs ∧
      ((rtoAfter p a (tr ++ es)).backoffs = (rtoAfter p a tr).backoffs →
        ((rtoAfter p a (tr ++ es)).rto = (rtoAfter p a tr).rto ∧
          (rtoAfter p a (tr ++ es)).shortSyn = (rtoAfter p a tr).shortSyn ∧
          wholeRto p a (tr ++ es) = wholeRto p a tr) ∨
        ((rtoAfter p a tr).shortSyn = true ∧ (rtoAfter p a (tr ++ es)).shortSyn = false)) := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨Nat.le_refl _, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
  | append_singleton pre e ih =>
    obtain ⟨grows, kept⟩ := ih fun x member => noSamples x (List.mem_append_left _ member)
    have noSample := noSamples e (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨grows', kept'⟩ := step_no_sample p a (tr ++ pre) noSample
    rw [← List.append_assoc]
    refine ⟨grows.trans grows', fun same => ?_⟩
    have first : (rtoAfter p a (tr ++ pre)).backoffs = (rtoAfter p a tr).backoffs := by omega
    have last : (rtoAfter p a (tr ++ pre ++ [e])).backoffs = (rtoAfter p a (tr ++ pre)).backoffs := by omega
    rcases kept first, kept' last with ⟨⟨rto, short, whole⟩ | ⟨was, is_⟩, ⟨rto', short'⟩ | ⟨was', is_'⟩⟩
    · refine Or.inl ⟨rto'.trans rto, short'.trans short, ?_⟩
      rw [wholeRto_snoc, ite_eq_right (by omega)]
      cases e <;> first | (cases noSample; done) | (simp only [rto', ↓reduceIte]; exact whole)
    · exact Or.inr ⟨by rw [← short]; exact was', is_'⟩
    · exact Or.inr ⟨was, by rw [short']; exact is_⟩
    · exact Or.inr ⟨was, is_'⟩

/-- A stretch without a sample that leaves the exact timeout as it was leaves the whole one too. -/
theorem wholeRto_same {p : RtoProfile} {a : Agreed} {tr es : List (Entry Message)}
    (same : rtoAfter p a (tr ++ es) = rtoAfter p a tr) (noSamples : ∀ e ∈ es, e.isRtt = false) :
    wholeRto p a (tr ++ es) = wholeRto p a tr := by
  rcases (run_no_sample p a tr es noSamples).2 (by rw [same]) with ⟨-, -, whole⟩ | ⟨was, is_⟩
  · exact whole
  · rw [same, was] at is_
    cases is_

/-- Two agreements with the same exact timeout after every part of the log have the same whole one. -/
theorem wholeRto_congr {p : RtoProfile} {a a' : Agreed} {tr : List (Entry Message)}
    (same : ∀ pre, pre <+: tr → rtoAfter p a pre = rtoAfter p a' pre) : wholeRto p a tr = wholeRto p a' tr := by
  induction tr using List.reverseRecOn with
  | nil => simp only [wholeRto, prefixes, prefixesAux, List.foldl_nil]
  | append_singleton pre e ih =>
    have head : pre <+: pre ++ [e] := ⟨[e], rfl⟩
    have whole := ih fun part inside => same part (inside.trans head)
    have before := same pre head
    have after := same (pre ++ [e]) (List.prefix_refl _)
    rw [wholeRto_snoc, wholeRto_snoc]
    generalize rtoAfter p a (pre ++ [e]) = x at after ⊢
    generalize rtoAfter p a pre = y at before ⊢
    generalize wholeRto p a pre = z at whole ⊢
    subst after before whole
    rfl

/-- What a host stores of its timeout: between the exact one and the whole one, and whether the SYN
timed out early. -/
theorem stored_kept {p : RtoProfile} {a : Agreed} {tr es : List (Entry Message)} {rto : Rat} {short : Bool}
    (same : rtoAfter p a (tr ++ es) = rtoAfter p a tr) (noSamples : ∀ e ∈ es, e.isRtt = false)
    (stored : (rtoAfter p a tr).rto ≤ rto ∧ short = (rtoAfter p a tr).shortSyn ∧ rto ≤ wholeRto p a tr) :
    (rtoAfter p a (tr ++ es)).rto ≤ rto ∧ short = (rtoAfter p a (tr ++ es)).shortSyn ∧
      rto ≤ wholeRto p a (tr ++ es) := by
  rw [wholeRto_same same noSamples, same]
  exact stored

end TcpLayerRtoWhole
