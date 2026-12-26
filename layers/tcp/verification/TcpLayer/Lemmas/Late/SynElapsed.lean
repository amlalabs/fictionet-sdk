import TcpLayer.Lemmas.Late.SynBackoff
import TcpLayer.Inv.TopInv.SynExpiry
import TcpLayer.Lemmas.Late.OtherReading

/-! # Elapsed time pays for SYN backoffs

Before an unacknowledged SYN, each expiry comes at least one RTO after the last
timer start or expiry. With no received segment, the RTO has grown by at most
the time elapsed since the first start. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)}

private theorem syn_rto_take_step {p : RtoProfile} {cap : Rat} (capped : p.cap = some cap)
    (samples : RttSamplesOk a tr) (young : (sndState a (proj tr)).synAcked = false)
    {j : Nat} {v : Entry Message} (at_ : tr[j]? = some v) :
    (rtoAfter p a (tr.take (j + 1))).rto =
      if synBackoff a (tr.take j) v then min cap (2 * (rtoAfter p a (tr.take j)).rto)
      else (rtoAfter p a (tr.take j)).rto := by
  have open_ := sndState_syn_unacked_take a tr young (j + 1)
  rw [List.take_add_one, at_] at open_ ⊢
  exact (syn_rto_step capped (no_rtt_before_syn_ack samples young (List.mem_of_getElem? at_)) open_).2

private theorem syn_rto_between {p : RtoProfile} {cap : Rat} (capped : p.cap = some cap)
    (samples : RttSamplesOk a tr) (young : (sndState a (proj tr)).synAcked = false)
    {k i : Nat} (less : k < i) (inside : i ≤ tr.length)
    (quiet : ∀ j, k < j → j < i → ∀ t, tr[j]? ≠ some (.timerExpired t)) :
    (rtoAfter p a (tr.take i)).rto = (rtoAfter p a (tr.take (k + 1))).rto := by
  have stays (j : Nat) (lo : k + 1 ≤ j) (hi : j ≤ i) :
      (rtoAfter p a (tr.take j)).rto = (rtoAfter p a (tr.take (k + 1))).rto := by
    induction j, lo using Nat.le_induction with
    | base => rfl
    | succ j lo h =>
      have jlt : j < tr.length := by omega
      have member : tr[j]? = some tr[j] := List.getElem?_eq_getElem jlt
      have no : synBackoff a (tr.take j) tr[j] = false := by
        cases is : tr[j] with
        | timerExpired t =>
          exact (quiet j (by omega) (by omega) t (member.trans (congrArg some is))).elim
        | _ => simp [synBackoff]
      simpa only [syn_rto_take_step capped samples young member, no, Bool.false_eq_true, ↓reduceIte] using h (by omega)
  exact stays i (by omega) (le_refl _)

/-- Entries that can begin the SYN timer without a preceding expiry. -/
def SynTimerStart : Entry Message → Prop
  | .sent x _ => x.seg.isSyn = true
  | .lowerDeferred .. => True
  | _ => False

private theorem syn_start_or_expiry {before : List (Entry Message)} {e : Entry Message}
    (arm : TcpLayerSynExpiry.Arm a before e) : SynTimerStart e ∨ ∃ t, e = .timerExpired t := by
  cases e <;> simp_all [TcpLayerSynExpiry.Arm, SynTimerStart]

/-- The expiry bound used by the elapsed-time estimate. The anchor is a
preceding record entry, and the interval is charged the full pre-expiry RTO. -/
def SynExpiryBound (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ (i t : Nat), tr[i]? = some (.timerExpired t) →
    ∃ k e, k < i ∧ tr[k]? = some e ∧ (SynTimerStart e ∨ ∃ t, e = .timerExpired t) ∧
      (∀ j, k < j → j < i → ∀ t, tr[j]? ≠ some (.timerExpired t)) ∧
      (e.time : Rat) + (rtoAfter p a (tr.take i)).rto ≤ t

theorem SynExpiryBound.of_expiries {p : RtoProfile}
    (timed : TcpLayerSynExpiry.Expiries p a tr) : SynExpiryBound p a tr := by
  intro i t expiry
  obtain ⟨k, e, ⟨found, arm, last⟩, due⟩ := timed i t expiry
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have before : k < i := inside.trans_le (by simp)
  refine ⟨k, e, before, (List.getElem?_take_of_lt before).symm.trans found, syn_start_or_expiry arm, ?_, due⟩
  intro j lo hi t expires
  exact last j lo _ ((List.getElem?_take_of_lt hi).trans expires) trivial

/-- The timer anchors and expiries lie in the common tail of two readings. -/
theorem SynExpiryBound.of_shared_tail {p : RtoProfile} {a₁ a₂ : Agreed}
    {front₁ front₂ tail : List (Entry Message)}
    (first : Uniq.Front front₁) (second : Uniq.Front front₂)
    (along : ∀ j, rtoAfter p a₁ (front₁ ++ tail.take j) = rtoAfter p a₂ (front₂ ++ tail.take j))
    (timed : TcpLayerSynExpiry.Expiries p a₁ (front₁ ++ tail)) :
    SynExpiryBound p a₂ (front₂ ++ tail) := by
  intro i t atExpiry
  have past : front₂.length ≤ i := by
    by_contra! early
    rw [List.getElem?_append_left early] at atExpiry
    have no := second.no_timer _ (List.mem_of_getElem? atExpiry)
    cases no
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le past
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at atExpiry
  have expiry₁ : (front₁ ++ tail)[front₁.length + n]? = some (.timerExpired t) := by
    rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨k, e, ⟨atAnchor, arm, latest⟩, due⟩ := timed _ _ expiry₁
  rw [List.take_length_add_append] at atAnchor arm latest due
  have anchorPast : front₁.length ≤ k := by
    by_contra! early
    rw [List.getElem?_append_left early] at atAnchor
    have member := List.mem_of_getElem? atAnchor
    have no := first.no_timer _ member
    cases e with
    | sent x more =>
      have sent : Event.sent x ∈ proj front₁ := List.mem_filterMap.mpr ⟨_, member, rfl⟩
      rcases first.first with nil | ⟨_, _, one⟩
      · simp [nil] at sent
      · simp [one] at sent
    | lowerDeferred | timerExpired => cases no
    | _ => cases arm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le anchorPast
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at atAnchor
  have less : m < n := ((List.getElem?_eq_some_iff.mp atAnchor).1).trans_le (by simp)
  refine ⟨front₂.length + m, e, by omega, ?_, syn_start_or_expiry arm, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact (List.getElem?_take_of_lt less).symm.trans atAnchor
  · intro j lo hi expired atLater
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show front₂.length ≤ j by omega)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at atLater
    have inside : d < n := by omega
    have native : (front₁ ++ tail.take n)[front₁.length + d]? = some (.timerExpired expired) := by
      rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_take_of_lt inside]
    exact latest _ (by omega) _ native trivial
  · rwa [List.take_length_add_append, ← along]

private theorem expiry_after_dial {p : RtoProfile} (timed : SynExpiryBound p a tr)
    (ordered : EntryTimesOk tr) {dial : Nat} (begun : ∀ e ∈ tr, SynTimerStart e → dial ≤ e.time)
    {i t : Nat} (entry : tr[i]? = some (.timerExpired t)) : dial ≤ t := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    obtain ⟨k, e, less, at_, start, -, -⟩ := timed i t entry
    have after := ordered k i less e (.timerExpired t) at_ entry
    have first : dial ≤ e.time := by
      rcases start with start | ⟨t', rfl⟩
      · exact begun e (List.mem_of_getElem? at_) start
      · exact ih k less at_
    exact first.trans after

/-- Even expiries not followed by a SYN can extend the RTO by at most the elapsed time. -/
theorem syn_rto_elapsed {p : RtoProfile} {cap : Rat} (capped : p.cap = some cap)
    (initial : p.initial ≤ cap) (nonneg : 0 ≤ cap)
    (samples : RttSamplesOk a tr) (young : (sndState a (proj tr)).synAcked = false)
    (timed : SynExpiryBound p a tr) (ordered : EntryTimesOk tr) {dial : Nat}
    (begun : ∀ e ∈ tr, SynTimerStart e → dial ≤ e.time) {i : Nat} {e : Entry Message}
    (entry : tr[i]? = some e) :
    wholeRto p a (tr.take (i + 1)) ≤ p.initial + max 0 ((e.time : Rat) - dial) := by
  have noSample : ∀ e ∈ tr, e.isRtt = false := fun _ => no_rtt_before_syn_ack samples young
  have rto (j : Nat) := syn_rto_eq capped initial nonneg
    (fun e inside => noSample e (List.mem_of_mem_take inside)) (sndState_syn_unacked_take a tr young j)
  rw [(rto _).1]
  induction i using Nat.strong_induction_on generalizing e with
  | h i ih =>
    rw [syn_rto_take_step capped samples young entry]
    split
    · rename_i backs
      obtain ⟨t, rfl⟩ : ∃ t, e = .timerExpired t := by
        cases e <;> simp_all [synBackoff]
      obtain ⟨k, starter, less, at_, start, between, due⟩ := timed i t entry
      have same := syn_rto_between capped samples young less
        (List.getElem?_eq_some_iff.mp entry).1.le between
      have first : dial ≤ starter.time := by
        rcases start with start | ⟨t', rfl⟩
        · exact begun starter (List.mem_of_getElem? at_) start
        · exact expiry_after_dial timed ordered begun at_
      have cast : (dial : Rat) ≤ starter.time := by exact_mod_cast first
      have elapsed := ih k less at_
      rw [max_eq_right (sub_nonneg.mpr cast)] at elapsed
      change min cap (2 * (rtoAfter p a (tr.take i)).rto) ≤ p.initial + max 0 ((t : Rat) - dial)
      exact (min_le_right _ _).trans (by linarith only [same, due, elapsed, le_max_right 0 ((t : Rat) - dial)])
    · cases i with
      | zero =>
        change p.initial ≤ p.initial + max 0 ((e.time : Rat) - dial)
        exact le_add_of_nonneg_right (le_max_left ..)
      | succ j =>
        have below := (List.getElem?_eq_some_iff.mp entry).1
        have jlt : j < tr.length := by omega
        have member : tr[j]? = some tr[j] := List.getElem?_eq_getElem jlt
        have bound := ordered j (j + 1) (by omega) _ _ member entry
        have cast : (tr[j].time : Rat) ≤ e.time := by exact_mod_cast bound
        have later : max 0 ((tr[j].time : Rat) - dial) ≤ max 0 ((e.time : Rat) - dial) :=
          max_le_max le_rfl (sub_le_sub_right cast (dial : Rat))
        exact (ih j (by omega) member).trans (by linarith only [later])

/-- Once a SYN is recorded, a suffix without an expiry leaves its RTO as it was. -/
theorem syn_rto_quiet {p : RtoProfile} {cap : Rat} (capped : p.cap = some cap)
    (initial : p.initial ≤ cap) (nonneg : 0 ≤ cap) {after : List (Entry Message)}
    (samples : ∀ e ∈ tr ++ after, e.isRtt = false)
    (young : (sndState a (proj (tr ++ after))).synAcked = false)
    (quiet : ∀ t, .timerExpired t ∉ after) :
    wholeRto p a (tr ++ after) = wholeRto p a tr := by
  have kept : (rtoAfter p a (tr ++ after)).rto = (rtoAfter p a tr).rto := by
    induction after using List.reverseRecOn with
    | nil => rw [List.append_nil]
    | append_singleton before e ih =>
      rw [← List.append_assoc] at samples young ⊢
      have prev := sndState_syn_unacked_take a _ young (tr ++ before).length
      rw [List.take_append_of_le_length (le_refl _), List.take_length] at prev
      have no : synBackoff a (tr ++ before) e = false := by
        cases e with
        | timerExpired t => exact (quiet t (List.mem_append_right _ List.mem_cons_self)).elim
        | _ => rfl
      rw [(syn_rto_step capped (samples e (List.mem_append_right _ List.mem_cons_self)) young).2, no]
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        ih (fun v inside => samples v (List.mem_append_left _ inside)) prev
          (fun t inside => quiet t (List.mem_append_left _ inside))
  have prev := sndState_syn_unacked_take a _ young tr.length
  rw [List.take_append_of_le_length (le_refl _), List.take_length] at prev
  rw [(syn_rto_eq capped initial nonneg samples young).1, kept,
    (syn_rto_eq capped initial nonneg (fun e inside => samples e (List.mem_append_left _ inside)) prev).1]

/-- With only the usual backoffs, the number of SYNs bounds the wait. -/
theorem syn_retry_count_bound {x : Tx} {now : Nat}
    (samples : ∀ e ∈ tr, e.isRtt = false) (young : (sndState a (proj tr)).synAcked = false)
    (early : (now : Rat) < x.t + wholeRto tcpEndpointConfig.rto a tr)
    (counted : (rtoAfter tcpEndpointConfig.rto a tr).backoffs ≤ (ourSyns (proj tr)).length - 1) :
    (now : Rat) < x.t + 1000 * 2 ^ ((ourSyns (proj tr)).length - 1) := by
  rw [(syn_rto_eq (p := tcpEndpointConfig.rto) (cap := 60000) rfl (by decide) (by decide) samples young).2] at early
  change (now : Rat) < x.t + min 60000 (1000 * 2 ^ (rtoAfter tcpEndpointConfig.rto a tr).backoffs) at early
  have power : (2 : Rat) ^ (rtoAfter tcpEndpointConfig.rto a tr).backoffs ≤
      2 ^ ((ourSyns (proj tr)).length - 1) := pow_le_pow_right₀ (by norm_num) counted
  exact early.trans_le (add_le_add_right
    ((min_le_right (60000 : Rat) _).trans (mul_le_mul_of_nonneg_left power (by norm_num))) _)

/-- Any extra backoffs of a silent connection fit within the elapsed time plus its initial timeout. -/
theorem syn_retry_elapsed_bound {before after : List (Entry Message)} {x : Tx} {more : SendMore}
    {now dial : Nat} (samples : RttSamplesOk a tr)
    (young : (sndState a (proj tr)).synAcked = false) (ordered : EntryTimesOk tr)
    (split : tr = before ++ .sent x more :: after) (quiet : ∀ t, .timerExpired t ∉ after)
    (early : (now : Rat) < x.t + wholeRto tcpEndpointConfig.rto a tr)
    (begun : ∀ e ∈ tr, SynTimerStart e → dial ≤ e.time) (syn : x.seg.isSyn = true)
    (timed : SynExpiryBound tcpEndpointConfig.rto a tr) :
    (now : Rat) < x.t + (x.t + 1000 - dial) := by
  have entry : tr[before.length]? = some (.sent x more) := by rw [split]; simp
  have elapsed := syn_rto_elapsed (p := tcpEndpointConfig.rto) (cap := 60000) rfl (by decide) (by decide)
    samples young timed ordered begun entry
  have kept : wholeRto tcpEndpointConfig.rto a tr =
      wholeRto tcpEndpointConfig.rto a (tr.take (before.length + 1)) := by
    have front : tr.take (before.length + 1) = before ++ [.sent x more] := by
      rw [List.take_add_one, entry, split, List.take_append_of_le_length (le_refl _), List.take_length]
      rfl
    rw [front]
    have whole : tr = (before ++ [.sent x more]) ++ after := by rw [split]; simp
    have noSample : ∀ e ∈ tr, e.isRtt = false := fun _ => no_rtt_before_syn_ack samples young
    rw [whole] at noSample young ⊢
    exact syn_rto_quiet rfl (by decide) (by decide) noSample young quiet
  rw [kept] at early
  have starts : dial ≤ x.t := begun _ (List.mem_of_getElem? entry) syn
  have cast : (dial : Rat) ≤ x.t := by exact_mod_cast starts
  change wholeRto tcpEndpointConfig.rto a (tr.take (before.length + 1)) ≤
    1000 + max 0 ((x.t : Rat) - dial) at elapsed
  rw [max_eq_right (sub_nonneg.mpr cast)] at elapsed
  linarith only [early, elapsed]

end TcpLayerLate
