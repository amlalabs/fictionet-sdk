import LinkLayer.Lemmas.Receive.Read.NdpFeed
import LinkLayer.Effect.Constants

/-! # ARP failure cooldown update step -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerReceive

variable {lm : _root_.Link.Calls.LinkMemory}

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

/-- What `ndp_feed_loop_drive` gives about `s1`, `input1`, `did1`. -/
private theorem arpFailure_elapsed {row : Neighbour} {now when : U64}
    (due : ArpFailureDue row now) (last : row.asked = .At when) : when.val + 1000 ≤ now.val := by
  have spacedAt := due.2.2.1
  rw [last] at spacedAt
  rw [LinkLayerArp.spaced_spec] at spacedAt
  simpa using Result.ok_injective spacedAt

private theorem arpFailure_unicast {a : U32}
    (ordinary : a ≠ core.num.U32.MAX ∧ a.val / 2 ^ 28 ≠ 14) :
    bytes4 a ≠ [255, 255, 255, 255] ∧ _root_.Link.byteAt (bytes4 a) 0 / 16 ≠ 14 := by
  refine ⟨?_, ?_⟩
  · intro bytes
    apply ordinary.1
    apply bytes4_inj
    rw [bytes]
    decide
  · rw [bytes4, byteAt_map]
    change (Wire.byte (a.val / 256 ^ 3)).val / 16 ≠ 14
    have bound : a.val < 2 ^ 32 := by
      have h := a.hBounds
      simpa [UScalarTy.numBits] using h
    rw [Wire.byte_val, Nat.mod_eq_of_lt (by omega)]
    have high : a.val / 256 ^ 3 / 16 = a.val / 2 ^ 28 := by omega
    rw [high]
    exact ordinary.2

/-- One real failure scan update appends the IPv4 notice, cools exactly the
selected slot, and advances the RFC failure record for the same next hop. -/
theorem arpFailureUpdate_step {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {now : U64} {index : Nat} {before after : lm.State} {row : Neighbour}
    (inv : StateInv c before q) (run : ArpFailureUpdate now index before after row)
    (clock : before.now = now) (wanted : row.want = .Yes)
    (history : ArpFailureAttemptHistory q row)
    (table : ¬ ∃ ea ∈ q.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧ ea.1.spa = bytes4 row.address) :
    let target := bytes4 row.address
    let cooldown := min (2 ^ 64 - 1) (q.arp.clock + c.unreachableMs)
    let q' : _root_.Link.Calls.State := { q with
      failed4 := (target, cooldown) :: q.failed4.filter (fun entry => entry.1 != target)
      nd := { q.nd with owedUp := q.nd.owedUp ++ [.unreachable target true] } }
    _root_.Link.Calls.Step c q (.arpResolutionFailed target) q' ∧
      StateInv c after q' ∧
      (∃ cooled, after.neighbours.val[index]? = some cooled ∧ cooled.failed.address = row.address ∧
        cooled.kept = .Empty ∧ cooled.want = .No ∧ cooled.failed.until.val = cooldown) ∧
      (∀ j, j ≠ index → after.neighbours.val[j]? = before.neighbours.val[j]?) := by
  intro target cooldown q'
  let cooled : Neighbour := LinkEffect.failedRow row (core.num.U64.saturating_add now before.unreachable_ms)
  have inside := (List.getElem?_eq_some_iff.mp run.entry).1
  have sameSize : after.neighbours.val.length = before.neighbours.val.length := by
    rw [run.neighbours, List.length_set]
  have slot : after.neighbours.val[index]? = some cooled := by
    rw [run.neighbours, List.getElem?_set_self inside]
  have other j (different : j ≠ index) : after.neighbours.val[j]? = before.neighbours.val[j]? := by
    rw [run.neighbours, List.getElem?_set_ne (Ne.symm different)]
  have keptAt (j : Nat) (n : Neighbour) (read : after.neighbours.val[j]? = some n) (kept : n.kept ≠ .Empty) :
      before.neighbours.val[j]? = some n := by
    by_cases same : j = index
    · subst j
      rw [slot] at read
      have eq := Option.some.inj read
      subst n
      exact (kept rfl).elim
    · exact (other j same).symm.trans read
  have oldMember (n : Neighbour) (member : n ∈ after.neighbours.val) (live : n.kept ≠ .Empty) :
      n ∈ before.neighbours.val := by
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
    exact List.mem_of_getElem? (keptAt j n ((List.getElem?_eq_some_iff).2 ⟨hj, found⟩) live)
  have newMember (n : Neighbour) (member : n ∈ before.neighbours.val) (different : n ≠ row) :
      n ∈ after.neighbours.val := by
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
    have read : before.neighbours.val[j]? = some n := List.getElem?_eq_some_iff.mpr ⟨hj, found⟩
    have neIndex : j ≠ index := by
      intro same
      subst j
      exact different (Option.some.inj (read.symm.trans run.entry))
    exact List.mem_of_getElem? ((other j neIndex).trans read)
  have clockEq : q.arp.clock = now.val := inv.clock_eq.trans (congrArg UScalar.val clock)
  have queued : q'.nd.owedUp =
      (ringElems after.owed_up.val after.owed_up_start.val after.owed_up_len.val after.owed_up.val.length).map readOwedUp := by
    dsimp only [q']
    rw [run.queue, List.map_append, ← inv.owed_up_eq]
    rfl
  have length : q.nd.owedUp.length = before.owed_up_len.val := by
    rw [inv.owed_up_eq]
    simp [ringElems]
  obtain ⟨last, asked, latest, count, previous⟩ := history
  have elapsed := arpFailure_elapsed run.due asked
  have attempts : q.ArpRetriesExhausted target := by
    refine ⟨?_, last.val, latest, ?_⟩
    · have three : row.sent.val = 3 := by rw [run.due.2.1, LinkEffect.arp_attempts_eq]; rfl
      rw [three] at count
      exact count
    · rwa [clockEq]
  have later : last.val < cooldown := by
    have := now.hBounds
    simp only [cooldown, clockEq]
    scalar_tac
  have noCooldown : ¬ q.ArpCoolingDown target := by
    rintro ⟨expiry, found, live⟩
    have prior := previous expiry found
    omega
  obtain ⟨notBroadcast, notMulticast⟩ := arpFailure_unicast
    (inv.nb_want_unicast row (List.mem_of_getElem? run.entry) run.due.1 wanted)
  have event : _root_.Link.Calls.Step c q (.arpResolutionFailed target) q' := by
    refine LinkStep.arpResolutionFailed_iff.mpr { ethernet := inv.bareIp_false, ipv4_hop := bytes4_length _, not_broadcast := notBroadcast, not_multicast := notMulticast, not_cooling := noCooldown, exhausted := attempts, unresolved := table, room := ?_, next := rfl }
    rw [inv.notice_places.most, length]
    simp [Nat.not_le_of_lt run.room]
  have bound : after.owed_up_len.val ≤ after.owed_up.val.length := by rw [run.length, run.places]; have := run.room; omega
  have start : after.owed_up_start = before.owed_up_start := by
    conv_lhs => rw [run.fields]
  have cooldownValue : cooled.failed.until.val = cooldown := by
    change (core.num.U64.saturating_add now before.unreachable_ms).val = cooldown
    simp only [Library.u64_saturating_add_val, u64_max_nat, cooldown, clockEq, inv.unreachable_eq]
  have retained {hop : _root_.Link.Bytes} (different : hop ≠ target) : ofHop q'.failed4 hop = ofHop q.failed4 hop := by
    change ofHop ((target, cooldown) :: q.failed4.filter _) hop = _
    rw [ofHop, List.filter_cons_of_neg (by simpa using different.symm)]
    exact ofHop_filter _ fun e _ named => bne_iff_ne.mpr fun same => different (named.symm.trans same)
  have others (n : Neighbour) (member : n ∈ after.neighbours.val) (kept : n.kept ≠ .Empty) :
      n ∈ before.neighbours.val ∧ bytes4 n.address ≠ target := by
    obtain ⟨index', within, found⟩ := List.getElem_of_mem member
    have read : after.neighbours.val[index']? = some n := List.getElem?_eq_some_iff.mpr ⟨within, found⟩
    have otherIndex : index' ≠ index := by
      intro same
      subst index'
      rw [slot] at read
      have identical := Option.some.inj read
      rw [← identical] at kept
      exact kept rfl
    have distinct := inv.nb_nodup index' index (by rwa [sameSize] at within) inside otherIndex n row
      (keptAt index' n read kept) run.entry kept (LinkEffect.isPending_ne_empty run.due.1)
    exact ⟨oldMember n member kept, fun h => distinct (bytes4_inj h)⟩
  have preserved : StateInv c after q' := by
    rw [run.fields]
    refine LinkStateFrame.inv_frame inv [.neighbours, .owedUp, .owedUpLen] [.failed4, .ndOwedUp]
      (by frame_same) (by frame_same) ?_
    state_frame_rest
    case noticePlaces =>
      exact inv.notice_places.same
        (tablePlaces_eq.mpr ⟨sameSize, by conv_lhs => rw [run.fields], run.places⟩)
    case owedUpStartLt =>
      change before.owed_up_start.val < after.owed_up.val.length
      rw [run.places]
      exact inv.owed_up_start_lt
    case nbUnfailed =>
      intro n member kept expiry found
      obtain ⟨prior, different⟩ := others n member kept
      rcases List.mem_cons.mp found with head | tail
      · exact absurd (congrArg Prod.fst head) different
      · exact inv.nb_unfailed n prior kept expiry (List.mem_of_mem_filter tail)
    case nbTold =>
      intro n member unresolved silent owed
      obtain ⟨prior, different⟩ := others n member (LinkEffect.isPending_ne_empty unresolved)
      rcases List.mem_append.mp owed with old | new
      · exact inv.nb_told n prior unresolved silent old
      · exact different (_root_.Link.Calls.Up.unreachable.inj (List.mem_singleton.mp new)).1
    case nbArpUnresolvedWanted =>
      exact fun row member unresolved =>
        inv.nb_arp_unresolved_wanted row (oldMember row member (LinkEffect.isPending_ne_empty unresolved)) unresolved
    case nbArpCounted =>
      refine inv.nb_arp_counted.kept fun address => ?_
      by_cases same : address = row.address
      · -- the failure on record is later than each request for the address
        refine .inl (List.filter_eq_nil_iff.mpr fun x member counted => ?_)
        obtain ⟨named, since⟩ := of_decide_eq_true counted
        have late : cooldown ≤ x.2 := by
          rw [same, List.find?_cons_of_pos (by exact beq_self_eq_true target)] at since
          exact since
        have attempted : x ∈ arpAttempts q.arp.unanswered q.failed4 (bytes4 row.address) := by
          have started := lastFailure_le previous
          exact List.mem_filter.mpr ⟨member, decide_eq_true ⟨same ▸ named, by omega⟩⟩
        rcases inv.row_counts (List.mem_of_getElem? run.entry) (LinkEffect.isPending_ne_empty run.due.1) with none_ | counts
        · rw [none_] at attempted
          cases attempted
        · obtain ⟨time, askedAt, past⟩ := counts.latest x attempted
          obtain rfl := When.At.inj (asked.symm.trans askedAt)
          omega
      · refine .inr ⟨arpAttempts_congr rfl (retained fun is => same (bytes4_inj is)), fun n member _ named =>
          ⟨n, newMember n member fun is => same (is ▸ named.symm), rfl, rfl, rfl, rfl⟩⟩
    case nbHoldEnds =>
      intro n member
      rcases List.mem_or_eq_of_mem_set (by rwa [run.neighbours] at member) with old | rfl
      · exact inv.nb_hold_ends n old
      · refine ⟨?_, nofun⟩
        change (core.num.U64.saturating_add now before.unreachable_ms).val ≤ before.now.val + before.unreachable_ms.val
        rw [Library.u64_saturating_add_val, clock]
        exact Nat.min_le_right _ _
    case nbArpWaiting =>
      exact fun n member unresolved =>
        inv.nb_arp_waiting n (oldMember n member (LinkEffect.isPending_ne_empty unresolved)) unresolved
    case nbEmptyCleared =>
      intro n member empty
      rcases List.mem_or_eq_of_mem_set (by rwa [run.neighbours] at member) with old | rfl
      · exact inv.nb_empty_cleared n old empty
      · exact ⟨rfl, rfl⟩
    case nbUsedBound =>
      change _ ≤ after.neighbours.val.length ∧ ∀ j, _ → j < after.neighbours.val.length → _
      rw [sameSize]
      refine ⟨inv.nb_used_bound.1, fun j hge hlt8 n hn => ?_⟩
      have hne_idx : index ≠ j := by
        intro eq
        subst eq
        have hempty := (inv.nb_used_bound.2 index hge hlt8 row run.entry).1
        exact LinkEffect.isPending_ne_empty run.due.1 hempty
      rw [run.neighbours, List.getElem?_set_ne hne_idx] at hn
      exact inv.nb_used_bound.2 j hge hlt8 n hn
    case nbHintValid =>
      intro hnz
      obtain ⟨hat_lt, n, hget, hres, hna, hnl, hnu⟩ := inv.nb_hint_valid hnz
      have hne_idx : index ≠ before.neighbour_hint.at.val := by
        intro eq
        rw [← eq, run.entry, Option.some.injEq] at hget
        subst hget
        exact LinkEffect.isPending_ne_resolved run.due.1 hres
      refine ⟨hat_lt, n, ?_, hres, hna, hnl, hnu⟩
      rw [run.neighbours, List.getElem?_set_ne hne_idx]
      exact hget
    case owedUpLenLe => exact bound
    case owedUpEq => rw [← start]; exact queued
    · intro i j hi hj different n m nRead mRead nKept mKept
      exact inv.nb_nodup i j (by rw [← sameSize]; exact hi) (by rw [← sameSize]; exact hj) different n m
        (keptAt i n nRead nKept) (keptAt j m mRead mKept) nKept mKept
    · intro n mem resolved live
      have keeps : n.kept ≠ .Empty := by rw [resolved]; intro same; cases same
      exact inv.nb_resolved_in_table n (oldMember n mem keeps) resolved live
    · intro old mem
      rcases inv.asked_bound old mem with ⟨n, hn, kept, addr, a, hasked, htime⟩ | expired
      · by_cases same : n = row
        · subst n
          right
          rw [asked] at hasked
          have eq : last = a := When.At.inj hasked
          subst a
          change old.2 + 1000 ≤ before.now.val
          rw [clock]
          omega
        · exact Or.inl ⟨n, newMember n hn same, kept, addr, a, hasked, htime⟩
      · exact Or.inr expired
    · intro n mem askedAt readTime
      rcases List.mem_or_eq_of_mem_set (by rwa [run.neighbours] at mem) with old | rfl
      · exact inv.nb_asked_le n old askedAt readTime
      · cases readTime
    · intro nonempty n mem unresolved want
      have keeps : n.kept ≠ .Empty := LinkEffect.isPending_ne_empty unresolved
      exact inv.arp_due_bound nonempty n (oldMember n mem keeps) unresolved want
    · intro n mem unresolved want
      have keeps : n.kept ≠ .Empty := LinkEffect.isPending_ne_empty unresolved
      exact inv.nb_want_unicast n (oldMember n mem keeps) unresolved want
    · intro n member unresolved
      obtain ⟨prior, different⟩ := others n member (LinkEffect.isPending_ne_empty unresolved)
      obtain ⟨bound, history⟩ := inv.nb_arp_attempts n prior unresolved
      exact ⟨bound, fun positive => (history positive).imp_right fun traces => traces.congr rfl (retained different)⟩
    · intro address expiry active
      have cooledMember : cooled ∈ after.neighbours.val := List.mem_of_getElem? slot
      constructor
      · intro member
        change (bytes4 address, expiry) ∈ (target, cooldown) :: q.failed4.filter _ at member
        rcases List.mem_cons.mp member with head | tail
        · obtain ⟨addressEq, expiryEq⟩ := Prod.mk.inj head
          exact ⟨cooled, cooledMember, (bytes4_inj addressEq).symm, cooldownValue.trans expiryEq.symm⟩
        · obtain ⟨old, oldMember, same, date⟩ :=
            (inv.nb_arp_cooldown address expiry active).mp (List.mem_of_mem_filter tail)
          have distinct : old ≠ row := by
            rintro rfl
            have over : old.failed.until.val ≤ now.val := run.due.2.2.2
            rw [date, ← clock] at over
            exact absurd active (Nat.not_lt.mpr over)
          exact ⟨old, newMember old oldMember distinct, same, date⟩
      · rintro ⟨new, member, same, date⟩
        change (bytes4 address, expiry) ∈ (target, cooldown) :: q.failed4.filter _
        rcases List.mem_or_eq_of_mem_set (by rwa [run.neighbours] at member) with old | rfl
        · have formal := (inv.nb_arp_cooldown address expiry active).mpr ⟨new, old, same, date⟩
          have different : bytes4 address ≠ target := by
            intro eq
            apply noCooldown
            have live : q.arp.clock < expiry := by simpa only [inv.clock_eq] using active
            exact ⟨expiry, by simpa only [eq] using formal, live⟩
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨formal, by simpa using different⟩)
        · exact List.mem_cons.mpr (Or.inl (Prod.ext (congrArg bytes4 same.symm) (date.symm.trans cooldownValue)))
  exact ⟨event, preserved, ⟨cooled, slot, rfl, rfl, rfl, cooldownValue⟩, other⟩

end LinkLayerReceive
