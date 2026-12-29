import LinkLayer.Effect.FailDueArp
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Effect.Constants

/-! # The ARP timer a header read sets is not before the clock

A header read that finds no request to send and leaves nothing owed up
sets `arp_due` to the next request's time (`next_arp`), every one of which
is after the clock, or to `u64::MAX - 1` at the clock's end: at any clock
the timer is at least `min now (u64::MAX - 1)`
(`floor_le_arp_due_of_request_header_none`). The strict form under
`u64::MAX / 2` is `lt_pureExactArpDue_of_request_header_none`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **A header read that answers nothing and leaves nothing owed up sets the
ARP timer at the clock or later** (to `u64::MAX - 1`). -/
theorem floor_le_arp_due_of_request_header_none {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {s' : lm.State}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header lm.mem s = ok (none, s'))
    (hge : s.arp_due.val ≤ s.now.val)
    (empty : s'.owed_up_len.val = 0) :
    min s.now.val (U64.max - 1) ≤ s'.arp_due.val := by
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
  | @idle index count next place found len missing nextArp free =>
  obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
  have hidx := wanted_post.run
  have hidx8 := wanted_post.none_ready
  have h8 : idx = s.neighbours.to_slice.len := by
    have e1 := Result.ok_injective (hidx.symm.trans found)
    have e2 := Result.ok_injective ((neighbours_len_eq s).symm.trans len)
    rw [e1, missing, ← e2]
  have h8v : idx.val = s.neighbours.val.length := by rw [h8, nb_slice_len]
  obtain ⟨res, hres, hres0, hrespos⟩ := next_arp_spec s
  rw [hres] at nextArp
  have sameNext := Result.ok_injective nextArp
  subst next
  show min s.now.val (U64.max - 1) ≤ (LinkEffect.idleDue res s.now place count).val
  unfold LinkEffect.idleDue
  split
  · rw [LinkEffect.beforeNever_val]
    omega
  · by_cases noAddress : s.addresses_len.val = 0
    · rw [hres0 noAddress]
      omega
    · rcases (hrespos (by omega)).reached with hmax | ⟨n, hn, unresolved, wanted, heq⟩
      · rw [hmax]
        omega
      · rw [heq]
        have spacing : min s.now.val (U64.max - 1) ≤ arpRetryAt n := by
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

#print axioms floor_le_arp_due_of_request_header_none

end LinkNoHangs
