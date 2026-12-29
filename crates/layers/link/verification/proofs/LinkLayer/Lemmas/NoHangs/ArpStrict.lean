import LinkLayer.Effect.FailDueArp
import LinkLayer.Lemmas.NoHangs.RankArp
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Effect.Constants

/-! # A due ARP deadline put right lowers `nhRank`

A header read that finds no request to send and leaves nothing owed up
leaves every wanted row's next request after the clock, so the next
request's time is past the clock (to `u64::MAX - 1`) at any clock
(`pureExactArpDue_floor`, the form of
`lt_pureExactArpDue_of_request_header_none` with no bound on the clock).
The read sets the ARP deadline to that time or `u64::MAX - 1`, which puts
the ARP flag down (`request_header_none_arpFlag`). So when the deadline was
by a time `now` before `u64::MAX / 2` and the clock is at `now` or later,
the flag was up and the read lowers the rank (`request_header_none_strict`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerProgress LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

theorem foldl_arp_due_ge' (l : List Neighbour) (k : Nat)
    (hk_max : k ≤ U64.max)
    (hall : ∀ n ∈ l, LinkEffect.isPending n.kept → n.want = .Yes →
      k ≤ activeAt (arpRetryAt n)) :
    k ≤ l.foldl (fun acc n =>
      match n.kept, n.want with
      | .Wanted, .Yes | .Unresolved, .Yes => min acc (activeAt (arpRetryAt n))
      | _, _ => acc) U64.max := by
  have hgen : ∀ (xs : List Neighbour) (acc : Nat), k ≤ acc →
      (∀ n ∈ xs, LinkEffect.isPending n.kept → n.want = .Yes →
        k ≤ activeAt (arpRetryAt n)) →
      k ≤ xs.foldl (fun acc n =>
        match n.kept, n.want with
        | .Wanted, .Yes | .Unresolved, .Yes => min acc (activeAt (arpRetryAt n))
        | _, _ => acc) acc := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxall
      simp only [List.foldl_cons]
      have hrest : ∀ n ∈ xs, LinkEffect.isPending n.kept → n.want = .Yes →
          k ≤ activeAt (arpRetryAt n) :=
        fun n hn => hxall n (List.mem_cons_of_mem _ hn)
      cases hk : x.kept <;> cases hw : x.want
      case Wanted.Yes | Unresolved.Yes =>
        have hx := hxall x (List.mem_cons_self ..) (by rw [hk]; rfl) hw
        exact ih _ (Nat.le_min.mpr ⟨hacc, hx⟩) hrest
      all_goals exact ih _ hacc hrest
  exact hgen l U64.max hk_max hall

/-- **A header read that answers nothing and leaves nothing owed up finds
the next request after the clock** (to `u64::MAX - 1`), at any clock. -/
theorem pureExactArpDue_floor {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {s' : lm.State}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header lm.mem s = ok (none, s'))
    (hge : s.arp_due.val ≤ s.now.val)
    (empty : s'.owed_up_len.val = 0) :
    min (s.now.val + 1) (U64.max - 1) ≤ pureExactArpDue s := by
  have hmax_nat := u64_max_nat
  have noFailure := (request_header_none_exact inv hreq).noFailure hge empty
  have scan := fail_due_arp_stalled s s.now (Or.inr noFailure)
  have hnot_lt : ¬ (s.now < s.arp_due) := fun h => by
    have : s.now.val < s.arp_due.val := h
    omega
  cases (LinkEffect.request_header_effect lm.mem s none s').mp hreq with
  | early before => exact absurd before hnot_lt
  | @scanned s1 s2 o due fail scanRun =>
  rw [scan] at fail
  have sameScan := Result.ok_injective fail
  subst s1
  cases scanRun with
  | @idle index count next place wantedRun len missing nextArp free =>
  obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
  have hidx := wanted_post.run
  have hidx8 := wanted_post.none_ready
  have h8 : idx = s.neighbours.to_slice.len := by
    have e1 := Result.ok_injective (hidx.symm.trans wantedRun)
    have e2 := Result.ok_injective ((neighbours_len_eq s).symm.trans len)
    rw [e1, missing, ← e2]
  have h8v : idx.val = s.neighbours.val.length := by rw [h8, nb_slice_len]
  by_cases noAddress : s.addresses_len.val = 0
  · simp only [pureExactArpDue, noAddress, ↓reduceIte]
    omega
  · simp only [pureExactArpDue, noAddress, ↓reduceIte]
    apply foldl_arp_due_ge' s.neighbours.val (min (s.now.val + 1) (U64.max - 1)) (by omega)
    intro n hn unresolved wanted
    have spacing : min (s.now.val + 1) (U64.max - 1) ≤ arpRetryAt n := by
      have count : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
      by_cases spent : n.sent = ARP_ATTEMPTS
      · by_contra ready
        rw [arpRetryAt, ite_eq_left (by rw [spent, count])] at ready
        have over : n.failed.until ≤ s.now := by
          rw [UScalar.le_equiv]
          omega
        have failure : spaced n.asked s.now = ok true := by
          rw [spaced_spec]
          cases asked : n.asked with
          | Never => rfl
          | At t =>
            rw [asked] at ready
            simp only [whenReady] at ready
            have elapsed : t.val + 1000 ≤ s.now.val := by omega
            simp [elapsed]
        exact noFailure n hn ⟨unresolved, spent, failure, over⟩
      · have sentDiff : n.sent.val ≠ 3 := fun same =>
          spent (UScalar.eq_of_val_eq (same.trans count.symm))
        obtain ⟨attempts, -⟩ := inv.nb_arp_attempts n hn unresolved
        rw [arpRetryAt_of_unspent sentDiff]
        rcases hidx8 h8v with no | noReady
        · exact (noAddress no).elim
        · obtain ⟨t, ht, spacedFuture⟩ := noReady n hn unresolved wanted (by omega)
          rw [ht]
          simp only [whenReady]
          omega
    unfold activeAt
    omega

/-- **A header read past the ARP deadline that answers nothing puts the ARP
flag down.** -/
theorem request_header_none_arpFlag {s s' : lm.State}
    (hge : s.arp_due.val ≤ s.now.val)
    (run : Link.request_header lm.mem s = ok (none, s')) : arpFlag s' = 0 := by
  cases (LinkEffect.request_header_effect lm.mem s none s').mp run with
  | early before =>
    have : s.now.val < s.arp_due.val := before
    omega
  | @scanned s1 _ _ _ fail scan =>
    cases scan with
    | @idle index count next place wanted len missing nextArp free =>
      apply arpFlag_zero
      change min (pureExactArpDue s1) (U64.max - 1) ≤ (LinkEffect.idleDue next s.now place count).val
      rw [← next_arp_val nextArp]
      exact idleDue_ge

/-- **A header read that puts right an ARP deadline due by `now` lowers the
rank**, when the clock is at `now` or later and nothing is left owed up. -/
theorem request_header_none_strict {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q)
    (hreq : Link.request_header lm.mem s = ok (none, s'))
    (hge : s.arp_due.val ≤ now.val) (hnow : now.val ≤ s.now.val)
    (half : now.val < U64.max / 2) (empty : s'.owed_up_len.val = 0) :
    nhRank s' < nhRank s := by
  have hmax := u64_max_nat
  have hge' : s.arp_due.val ≤ s.now.val := by omega
  have floor := pureExactArpDue_floor inv hreq hge' empty
  have flag : arpFlag s = 1 := by
    unfold arpFlag
    split <;> omega
  have zero := request_header_none_arpFlag hge' hreq
  have quiet := (request_header_none_exact inv hreq).quiet empty
  have core : coreWakeRank s' = coreWakeRank s :=
    coreWakeRank_congr (by rw [quiet]) (by rw [quiet]) (by rw [quiet]) (by rw [quiet])
  have unres : arpAsksLeft s' = arpAsksLeft s := arpAsksLeft_congr (by rw [quiet])
  have due : dueFlag s' = dueFlag s := dueFlag_congr (by rw [quiet]) (by rw [quiet])
  rw [nhRank_eq, nhRank_eq, core, unres, due, zero, flag]
  omega

end LinkNoHangs
