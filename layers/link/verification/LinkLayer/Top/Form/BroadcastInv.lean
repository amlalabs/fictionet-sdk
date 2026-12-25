import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.BroadcastNative
import LinkLayer.Step.Arp.Free
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Top.Broadcasts
import LinkLayer.Top.EmptySpaced

/-! # `StateInv` after `Link.set_ipv4_broadcasts`

The setter keeps `StateInv` and `ResolutionCapacity` for any ARP table, with the new list in the
station (`withBroadcasts`) and the lookups of the new broadcasts dropped (`filterBroadcastArp`).
What it does to a row is `LinkLayerTop.set_ipv4_broadcasts_row`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkDriven LinkEffect LinkRecord PartFrame

set_option autoImplicit false

namespace LinkLayerForm

private theorem filter_filter_of_pred_true {α : Type} {p : _root_.Link.Bytes → Bool}
    (xs : List (_root_.Link.Bytes × α)) (k : _root_.Link.Bytes) (P : _root_.Link.Bytes × α → Prop)
    [DecidablePred P] (hp : p k = true) :
    (xs.filter (fun x => p x.1)).filter (fun e => decide (e.1 = k ∧ P e)) =
      xs.filter (fun e => decide (e.1 = k ∧ P e)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hpx : p x.1 = true
    · simp only [List.filter_cons, hpx, ↓reduceIte]
      by_cases hdec : x.1 = k ∧ P x
      · simp only [hdec, ih]
      · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    · have hpf : p x.1 = false := Bool.eq_false_iff.mpr hpx
      have hne : x.1 ≠ k := fun heq => by rw [heq, hp] at hpf; cases hpf
      have hnot : ¬ (x.1 = k ∧ P x) := fun h => hne h.1
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, hnot, decide_false]
      exact ih

private theorem pendingArpCount_le_of_pointwise {a b : List Neighbour}
    (hlen : a.length = b.length)
    (hpt : ∀ j (hj : j < a.length),
      b[j]'(hlen ▸ hj) = a[j]'hj ∨ isPendingArp (b[j]'(hlen ▸ hj)) = false) :
    b.countP isPendingArp ≤ a.countP isPendingArp := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Nat.le_refl _
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have htail : ys.countP isPendingArp ≤ xs.countP isPendingArp :=
        ih hlen' fun j hj => hpt (j + 1) (Nat.succ_lt_succ hj)
      have hhead : y = x ∨ isPendingArp y = false := hpt 0 (Nat.zero_lt_succ _)
      simp only [List.countP_cons]
      rcases hhead with rfl | hf
      · omega
      · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega

/-- What may have become of the row `old`, `n` now: it is no broadcast and is as it was; it is one that was
not asked for within the last second and is free, naming no request it did not name; or it is one that was,
and is out of date from now on. -/
private def Became (station : _root_.Link.Station.Config) (clock : U64) (old n : Neighbour) : Prop :=
  (isIpv4BroadcastBool station (bytes4 old.address) = false ∧ n = old) ∨
  (isIpv4BroadcastBool station (bytes4 old.address) = true ∧
    (∀ t : U64, old.asked = .At t → t.val + 1000 ≤ clock.val) ∧
    n.kept = .Empty ∧ n.«until» = 0#u64 ∧ ∀ t : U64, n.asked = .At t → n = old) ∨
  (old.kept ≠ .Empty ∧ n = { old with kept := .Resolved, «until» := clock, want := .No })

private theorem row_became {c : _root_.Link.Calls.Config} {s s0 : ArrayLink} {q : _root_.Link.Calls.State}
    {bs : Slice U32} {clock : U64} {station : _root_.Link.Station.Config} (inv : StateInv c s q)
    (spaced : EmptySpaced { s with now := clock })
    (run : Link.set_ipv4_broadcasts Mem { s with now := clock } bs = ok s0) (agree : ArpBroadcastsAgree s0 station)
    (place : Nat) (old n : Neighbour) (here : s.neighbours.val[place]? = some old)
    (there : s0.neighbours.val[place]? = some n) : Became station clock old n := by
  obtain ⟨struck, others⟩ := LinkLayerTop.set_ipv4_broadcasts_row run place old n here there
  rw [broadcast_hop4_iff_station_isIpv4Broadcast agree, ok.injEq] at struck others
  have member := List.mem_of_getElem? here
  cases b : isIpv4BroadcastBool station (bytes4 old.address) with
  | false => exact Or.inl ⟨b, others fun h => by rw [b] at h; cases h.2⟩
  | true =>
    by_cases used : place < s.neighbours_used.val
    · rcases struck used b with ⟨rfl, late⟩ | ⟨stays, asked, at_, young⟩
      · exact Or.inr (Or.inl ⟨b, late, by simp [LinkEffect.no_neighbour_eq], by simp [LinkEffect.no_neighbour_eq],
          fun _ never => by simp [LinkEffect.no_neighbour_eq] at never⟩)
      · refine Or.inr (Or.inr ⟨fun empty => ?_, stays⟩)
        exact absurd (spaced old member empty asked at_) (Nat.not_le.mpr young)
    · obtain rfl := others fun h => used h.1
      have low : place < 8 := (List.getElem?_eq_some_iff.mp here).1.trans_eq s.neighbours.property
      obtain ⟨empty, zero⟩ := inv.nb_used_bound.2 place (Nat.le_of_not_lt used) low n here
      exact Or.inr (Or.inl ⟨b, spaced n member empty, empty, zero, fun _ _ => rfl⟩)

/-- `StateInv` has `EmptySpaced` at its own clock. At an earlier one a premise gives it. -/
theorem emptySpaced_at_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    {clock : U64} (inv : StateInv c s q) (early : clock.val ≤ s.now.val)
    (spaced : clock.val < s.now.val → EmptySpaced { s with now := clock }) : EmptySpaced { s with now := clock } := by
  rcases Nat.lt_or_eq_of_le early with behind | same
  · exact spaced behind
  · obtain rfl : clock = s.now := UScalar.eq_of_val_eq same
    exact inv.nb_empty_spaced

/-- `Link.set_ipv4_broadcasts` keeps `StateInv` and `ResolutionCapacity` for any ARP
table, with the new list in the station (`withBroadcasts`) and the lookups of the new
broadcasts dropped (`filterBroadcastArp`). The call may be made while the Link's own
clock is still at an earlier `clock`: `StateInv` does not say that the free rows' requests are a second
old there, so `spaced` does; without it the statement is false (`Top/Form/BroadcastUnspaced`). -/
theorem stateInv_set_ipv4_broadcasts_at
    {c : _root_.Link.Calls.Config} {s s0 : ArrayLink}
    {q : _root_.Link.Calls.State} {bs : Slice U32} {clock : U64}
    (inv : StateInv c s q) (early : clock.val ≤ s.now.val)
    (spaced : clock.val < s.now.val → EmptySpaced { s with now := clock })
    (run : Link.set_ipv4_broadcasts Mem { s with now := clock } bs = ok s0) :
    let c' := withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)
    StateInv c' { s0 with now := s.now } (filterBroadcastArp c' q) ∧
      (ResolutionCapacity s → ResolutionCapacity s0) := by
  intro c'
  have keeps : LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue]
      { s with now := clock } s0 := by
    intro p other
    rw [LinkLayerTop.set_ipv4_broadcasts_frame run]
    cases p <;> simp at other ⊢ <;> rfl
  have agree : ArpBroadcastsAgree s0 c'.station :=
    LinkLayerReceive.set_ipv4_broadcasts_agrees { s with now := clock } s0 c.station bs run
  have rows := row_became inv (emptySpaced_at_of_stateInv inv early spaced) run agree
  obtain ⟨usedLe, trimmed, _⟩ := LinkLayerTop.set_ipv4_broadcasts_used run
  -- the old row behind each new one, and the new row in the place of each old one
  have back : ∀ j < 8, ∀ n, s0.neighbours.val[j]? = some n → ∃ old, s.neighbours.val[j]? = some old ∧
      Became c'.station clock old n := by
    intro j hj n read
    have here := List.getElem?_eq_getElem (l := s.neighbours.val) (i := j) (by rw [s.neighbours.property]; exact hj)
    exact ⟨_, here, rows j _ n here read⟩
  have backMem : ∀ n ∈ s0.neighbours.val, ∃ old ∈ s.neighbours.val,
      Became c'.station clock old n := by
    intro n member
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    obtain ⟨old, here, after⟩ := back j (by rwa [s0.neighbours.property] at inside) _ (List.getElem?_eq_getElem inside)
    exact ⟨old, List.mem_of_getElem? here, after⟩
  have forth : ∀ old ∈ s.neighbours.val, ∃ n ∈ s0.neighbours.val,
      Became c'.station clock old n := by
    intro old member
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    have there := List.getElem?_eq_getElem (l := s0.neighbours.val) (i := j)
      (by rw [s0.neighbours.property]; rwa [s.neighbours.property] at inside)
    exact ⟨_, List.mem_of_getElem? there, rows j _ _ (List.getElem?_eq_getElem inside) there⟩
  -- a row still being looked up is untouched, and no broadcast
  have looking : ∀ n ∈ s0.neighbours.val, isPending n.kept →
      n ∈ s.neighbours.val ∧ isIpv4BroadcastBool c'.station (bytes4 n.address) = false := by
    intro n member unresolved
    obtain ⟨old, oldMember, after⟩ := backMem n member
    rcases after with ⟨plain, rfl⟩ | ⟨_, _, empty, _⟩ | ⟨_, rfl⟩
    · exact ⟨oldMember, plain⟩
    · exact (LinkEffect.isPending_ne_empty unresolved empty).elim
    · cases unresolved
  -- the station takes the new list
  have listed : StateInv c'
      { s with ipv4_broadcasts := s0.ipv4_broadcasts, broadcasts_len := s0.broadcasts_len } q :=
    { inv with station_broadcasts := agree }
  have same : ∀ p, p ∉ [Part.neighbours, .neighboursUsed, .neighbourHint, .arpDue] → p.Same
      { s with ipv4_broadcasts := s0.ipv4_broadcasts, broadcasts_len := s0.broadcasts_len }
      { s0 with now := s.now } := by
    intro p kept
    by_cases set : p = .now ∨ p = .ipv4Broadcasts ∨ p = .broadcastsLen
    · rcases set with rfl | rfl | rfl <;> rfl
    · have was := keeps p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at kept ⊢; tauto)
      cases p <;> first | exact was | exact absurd (by decide) set
  refine ⟨?_, ?_⟩
  · refine LinkStateFrame.inv_frame listed [.neighbours, .neighboursUsed, .neighbourHint, .arpDue]
      [.arpUnanswered, .failed4]
      same (by frame_same) ?_
    state_frame_rest
    case nbNodup =>
      intro i j hi hj different n m readN readM keptN keptM
      obtain ⟨old, here, after⟩ := back i hi n readN
      obtain ⟨old', here', after'⟩ := back j hj m readM
      have named : ∀ {n old : Neighbour}, Became c'.station clock old n →
          n.kept ≠ .Empty → old.kept ≠ .Empty ∧ n.address = old.address := by
        intro n old after kept
        rcases after with ⟨_, rfl⟩ | ⟨_, _, empty, _⟩ | ⟨some_, rfl⟩
        · exact ⟨kept, rfl⟩
        · exact absurd empty kept
        · exact ⟨some_, rfl⟩
      obtain ⟨keptOld, eq⟩ := named after keptN
      obtain ⟨keptOld', eq'⟩ := named after' keptM
      rw [eq, eq']
      exact inv.nb_nodup i j hi hj different old old' here here' keptOld keptOld'
    case nbClaimsDistinct =>
      intro i j different n m readN readM claimN claimM
      have hi := (List.getElem?_eq_some_iff.mp readN).1
      have hj := (List.getElem?_eq_some_iff.mp readM).1
      rw [nb_len_8] at hi hj
      obtain ⟨old, here, after⟩ := back i hi n readN
      obtain ⟨old', here', after'⟩ := back j hj m readM
      have named {before after : Neighbour} (changed : Became c'.station clock before after)
          (claimed : ArpPlaceClaimed s.now after) : ArpPlaceClaimed s.now before ∧ after.address = before.address := by
        rcases changed with ⟨_, rfl⟩ | ⟨_, _, empty, zero, _⟩ | ⟨some_, rfl⟩
        · exact ⟨claimed, rfl⟩
        · simp [ArpPlaceClaimed, empty, zero] at claimed
        · exact ⟨.inl some_, rfl⟩
      obtain ⟨oldClaim, eq⟩ := named after claimN
      obtain ⟨oldClaim', eq'⟩ := named after' claimM
      rw [eq, eq']
      exact inv.nb_claims_distinct i j different old old' here here' oldClaim oldClaim'
    case nbResolvedInTable =>
      intro n member resolved live
      obtain ⟨old, oldMember, after⟩ := backMem n member
      rcases after with ⟨_, rfl⟩ | ⟨_, _, empty, _⟩ | ⟨_, rfl⟩
      · have keep : s0.keep_ms = s.keep_ms := keeps .keepMs (by decide)
        change ∃ t, HeldEntry s0.keep_ms q.arp.table n t
        rw [keep]
        exact inv.nb_resolved_in_table n oldMember resolved live
      · rw [resolved] at empty; cases empty
      · exact absurd early (Nat.not_le.mpr live)
    case askedBound =>
      intro request found
      rcases inv.asked_bound request found with ⟨old, oldMember, kept, address, t, asked, le⟩ | past
      · obtain ⟨n, member, after⟩ := forth old oldMember
        rcases after with ⟨_, rfl⟩ | ⟨_, late, _⟩ | ⟨_, rfl⟩
        · exact .inl ⟨_, member, kept, address, t, asked, le⟩
        · exact .inr (Nat.le_trans (Nat.add_le_add_right le 1000) (Nat.le_trans (late t asked) early))
        · exact .inl ⟨_, member, fun empty => (by cases empty), address, t, asked, le⟩
      · exact .inr past
    case nbAskedLe =>
      intro n member t asked
      obtain ⟨old, oldMember, after⟩ := backMem n member
      rcases after with ⟨_, rfl⟩ | ⟨_, _, _, _, named⟩ | ⟨_, rfl⟩
      · exact inv.nb_asked_le n oldMember t asked
      · exact inv.nb_asked_le n (named t asked ▸ oldMember) t asked
      · exact inv.nb_asked_le old oldMember t asked
    case nbEmptySpaced =>
      intro n member empty t asked
      obtain ⟨old, oldMember, after⟩ := backMem n member
      rcases after with ⟨_, rfl⟩ | ⟨_, _, _, _, named⟩ | ⟨_, rfl⟩
      · exact inv.nb_empty_spaced n oldMember empty t asked
      · exact inv.nb_empty_spaced n (named t asked ▸ oldMember) empty t asked
      · cases empty
    case arpDueBound =>
      obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run Mem _ bs s0 run
      obtain ⟨due, answer, _, addressed⟩ := next_arp_spec w.afterTrim
      have dueEq : w.arpDue = due := Library.ok_inj (hw.nextArpCall.symm.trans answer)
      intro some_ n member unresolved want
      have some' : w.afterTrim.addresses_len.val > 0 := by
        change s0.addresses_len.val > 0 at some_
        rwa [hw.outEq] at some_
      have member' : n ∈ w.afterTrim.neighbours.val := by
        change n ∈ s0.neighbours.val at member
        rwa [hw.outEq] at member
      have bound := (addressed some').1 n member' unresolved want
      change s0.arp_due.val ≤ _
      rw [hw.outEq, dueEq]
      exact bound
    case nbWantUnicast =>
      exact fun n member unresolved want => inv.nb_want_unicast n (looking n member unresolved).1 unresolved want
    case nbArpUnresolvedWanted =>
      exact fun n member unresolved => inv.nb_arp_unresolved_wanted n (looking n member unresolved).1 unresolved
    case nbArpAttempts =>
      intro row member unresolved
      obtain ⟨old, plain⟩ := looking row member unresolved
      obtain ⟨few, history⟩ := inv.nb_arp_attempts row old unresolved
      refine ⟨few, fun positive => ?_⟩
      obtain ⟨want, last, body⟩ := history positive
      have kept : (!isIpv4BroadcastBool c'.station (bytes4 row.address)) = true := by simp [plain]
      have since := filter_find?_of_pred_true (p := fun x => !isIpv4BroadcastBool c'.station x)
        q.failed4 (bytes4 row.address) kept
      have attempts := filter_filter_of_pred_true (p := fun x => !isIpv4BroadcastBool c'.station x)
        q.arp.unanswered (bytes4 row.address)
        (fun e => ((q.failed4.find? fun x => x.1 == bytes4 row.address).map Prod.snd).getD 0 ≤ e.2) kept
      have same :
          ((filterBroadcastArp c' q).arp.unanswered.filter fun entry =>
            decide (entry.1 = bytes4 row.address ∧
              (((filterBroadcastArp c' q).failed4.find? fun e => e.1 == bytes4 row.address).map Prod.snd).getD 0 ≤
                entry.2)) =
          (q.arp.unanswered.filter fun entry =>
            decide (entry.1 = bytes4 row.address ∧
              ((q.failed4.find? fun e => e.1 == bytes4 row.address).map Prod.snd).getD 0 ≤ entry.2)) := by
        dsimp only [filterBroadcastArp]
        simp only [since]
        exact attempts
      exact ⟨want, last, {
        asked := body.asked
        last_attempt := by rw [same]; exact body.last_attempt
        sent_le := by rw [same]; exact body.sent_le
        expiry_le := fun expiry found => body.expiry_le expiry (List.mem_filter.mp found).1 }⟩
    case nbArpWaiting =>
      intro row member unresolved
      obtain ⟨past, table⟩ := inv.nb_arp_waiting row (looking row member unresolved).1 unresolved
      have keep : s0.keep_ms = s.keep_ms := keeps .keepMs (by decide)
      refine ⟨fun expiry found => past expiry (List.mem_filter.mp found).1, ?_⟩
      change 0 < row.sent.val → ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address →
        entry.2 + s0.keep_ms.val ≤ s.now.val
      rw [keep]
      exact table
    case nbArpCooldown =>
      intro address expiry live
      have formal := inv.nb_arp_cooldown address expiry live
      change (bytes4 address, expiry) ∈ q.failed4.filter _ ↔ _
      rw [List.mem_filter, formal]
      constructor
      · rintro ⟨⟨old, oldMember, empty, rfl, date⟩, plain⟩
        change (!isIpv4BroadcastBool c'.station (bytes4 old.address)) = true at plain
        obtain ⟨n, member, after⟩ := forth old oldMember
        rcases after with ⟨_, rfl⟩ | ⟨bad, _⟩ | ⟨some_, _⟩
        · exact ⟨_, member, empty, rfl, date⟩
        · rw [bad] at plain; cases plain
        · exact absurd empty some_
      · rintro ⟨n, member, empty, rfl, date⟩
        obtain ⟨old, oldMember, after⟩ := backMem n member
        rcases after with ⟨plain, rfl⟩ | ⟨_, _, _, zero, _⟩ | ⟨_, rfl⟩
        · refine ⟨⟨n, oldMember, empty, rfl, date⟩, ?_⟩
          change (!isIpv4BroadcastBool c'.station (bytes4 n.address)) = true
          rw [plain]
          rfl
        · have : n.«until».val = 0 := by rw [zero]; rfl
          change s.now.val < expiry at live
          omega
        · cases empty
    case nbUsedBound =>
      refine ⟨Nat.le_trans usedLe inv.nb_used_bound.1, fun j ge hj n read => ?_⟩
      by_cases ltOld : j < s.neighbours_used.val
      · exact trimmed j n ge ltOld read
      · obtain ⟨old, here, after⟩ := back j hj n read
        have empty := inv.nb_used_bound.2 j (Nat.le_of_not_lt ltOld) hj old here
        rcases after with ⟨_, rfl⟩ | ⟨_, _, gone, zero, _⟩ | ⟨some_, _⟩
        · exact empty
        · exact ⟨gone, zero⟩
        · exact absurd empty.1 some_
    case nbHintValid =>
      intro live
      obtain ⟨sameHint, sameRow⟩ := LinkLayerTop.set_ipv4_broadcasts_hint run live
      change s0.neighbour_hint = s.neighbour_hint at sameHint
      change s0.neighbours.val[s.neighbour_hint.at.val]? = s.neighbours.val[s.neighbour_hint.at.val]? at sameRow
      change s0.neighbour_hint.«until» ≠ 0#u64 at live
      rw [sameHint] at live
      obtain ⟨inside, n, read, resolved, names⟩ := inv.nb_hint_valid live
      rw [← sameRow] at read
      change s0.neighbour_hint.at.val < s0.neighbours_used.val ∧
        ∃ n, s0.neighbours.val[s0.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
          n.address = s0.neighbour_hint.address ∧ n.link = s0.neighbour_hint.link ∧
          n.«until» = s0.neighbour_hint.«until»
      rw [sameHint]
      refine ⟨Nat.lt_of_not_le fun past => ?_, n, read, resolved, names⟩
      have empty := (trimmed _ n past inside read).1
      rw [resolved] at empty
      cases empty
  · intro room
    unfold ResolutionCapacity pendingNdCount at room ⊢
    have len : s0.owed_up_len = s.owed_up_len := keeps .owedUpLen (by decide)
    have cache : s0.nd.cache = s.nd.cache := keeps .ndCache (by decide)
    rw [len, cache]
    have fewer : pendingArpCount s0 ≤ pendingArpCount s := by
      unfold pendingArpCount
      refine pendingArpCount_le_of_pointwise (by rw [s.neighbours.property, s0.neighbours.property]) fun j hj => ?_
      rcases (rows j _ _ (List.getElem?_eq_getElem hj)
        (List.getElem?_eq_getElem (by rw [s0.neighbours.property]; rwa [s.neighbours.property] at hj))) with
        ⟨_, same⟩ | ⟨_, _, empty, _⟩ | ⟨_, stays⟩
      · exact .inl same
      · right; unfold isPendingArp; rw [empty]; rfl
      · right; rw [stays]; rfl
    omega

/-- At the reached clock, a broadcast update keeps exactly the live pairs whose addresses are not broadcasts. -/
theorem arpEntryHasRow_set_ipv4_broadcasts {c : _root_.Link.Calls.Config} {s s0 : ArrayLink}
    {q : _root_.Link.Calls.State} {bs : Slice U32} {clock : U64}
    (inv : StateInv c s q) (early : clock.val ≤ s.now.val)
    (spaced : clock.val < s.now.val → EmptySpaced { s with now := clock })
    (run : Link.set_ipv4_broadcasts Mem { s with now := clock } bs = ok s0)
    (entry : _root_.Link.Arp.Entry × Nat) :
    let station := (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)).station
    ArpEntryHasRow { s0 with now := s.now } entry ↔
      ArpEntryHasRow s entry ∧ isIpv4BroadcastBool station entry.1.spa = false := by
  intro station
  have agree : ArpBroadcastsAgree s0 station :=
    LinkLayerReceive.set_ipv4_broadcasts_agrees { s with now := clock } s0 c.station bs run
  have rows := row_became inv (emptySpaced_at_of_stateInv inv early spaced) run agree
  constructor
  · rintro ⟨new, member, resolved, live, address⟩
    obtain ⟨slot, inside, rfl⟩ := List.getElem_of_mem member
    have prior : slot < s.neighbours.val.length := by
      rw [s.neighbours.property]
      rwa [s0.neighbours.property] at inside
    have oldRead := List.getElem?_eq_getElem prior
    have newRead := List.getElem?_eq_getElem inside
    rcases rows slot _ _ oldRead newRead with ⟨plain, same⟩ | ⟨_, _, empty, _⟩ | ⟨_, after⟩
    · rw [same] at resolved live address
      exact ⟨⟨_, List.getElem_mem prior, resolved, live, address⟩, address ▸ plain⟩
    · rw [resolved] at empty
      cases empty
    · rw [after] at live
      exact (Nat.not_lt_of_ge early live).elim
  · rintro ⟨⟨old, member, resolved, live, address⟩, plain⟩
    obtain ⟨slot, inside, rfl⟩ := List.getElem_of_mem member
    have later : slot < s0.neighbours.val.length := by
      rw [s0.neighbours.property]
      rwa [s.neighbours.property] at inside
    have oldRead := List.getElem?_eq_getElem inside
    have newRead := List.getElem?_eq_getElem later
    have kept := (LinkLayerTop.set_ipv4_broadcasts_row run slot _ _ oldRead newRead).2
    have unchanged := kept (fun changed => by
      rw [broadcast_hop4_iff_station_isIpv4Broadcast agree, ok.injEq, address, plain] at changed
      cases changed.2)
    exact ⟨_, List.getElem_mem later, unchanged.symm ▸ resolved, unchanged.symm ▸ live,
      unchanged.symm ▸ address⟩

#print axioms arpEntryHasRow_set_ipv4_broadcasts
#print axioms stateInv_set_ipv4_broadcasts_at

end LinkLayerForm
