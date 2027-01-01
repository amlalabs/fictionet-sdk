import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.BroadcastNative
import LinkLayer.Step.Arp.Free
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Top.Broadcasts

/-! # `StateInv` after `Link.set_ipv4_broadcasts`

The setter keeps `StateInv` and `ResolutionCapacity` for any ARP table, with the new list in the
station (`withBroadcasts`) and the lookups of the new broadcasts dropped (`filterBroadcastArp`).
What it does to a row is `LinkLayerTop.set_ipv4_broadcasts_row`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkDriven LinkEffect LinkRecord PartFrame

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem pendingArpCount_le_of_pointwise {a b : List Neighbour}
    (hlen : a.length = b.length)
    (hpt : ∀ j (hj : j < a.length),
      isPendingArp (b[j]'(hlen ▸ hj)) = isPendingArp (a[j]'hj) ∨ isPendingArp (b[j]'(hlen ▸ hj)) = false) :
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
      have hhead : isPendingArp y = isPendingArp x ∨ isPendingArp y = false := hpt 0 (Nat.zero_lt_succ _)
      simp only [List.countP_cons]
      rcases hhead with same | hf
      · rw [same]; omega
      · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega

/-- What may have become of the row `old`, `n` now. The failure it remembers is gone when its address is a
broadcast, and stays else. The rest of it is as it was; or it is a broadcast that was not asked for within the
last second, and is free; or it is one that was, and is out of date from now on. -/
private def Became (station : _root_.Link.Station.Config) (clock : U64) (old n : Neighbour) : Prop :=
  (isIpv4BroadcastBool station (bytes4 old.failed.address) = true ∧ n.failed.«until» = 0#u64 ∨
    isIpv4BroadcastBool station (bytes4 old.failed.address) = false ∧ n.failed = old.failed) ∧
  ((isIpv4BroadcastBool station (bytes4 old.address) = false ∧ ∃ failed, n = { old with failed := failed }) ∨
    (isIpv4BroadcastBool station (bytes4 old.address) = true ∧
      (∀ t : U64, old.asked = .At t → t.val + 1000 ≤ clock.val) ∧
      n.kept = .Empty ∧ n.asked = .Never ∧ n.«until» = 0#u64) ∨
    (isIpv4BroadcastBool station (bytes4 old.address) = true ∧ old.kept ≠ .Empty ∧
      ∃ failed, n = { old with kept := .Resolved, «until» := clock, want := .No, failed := failed }))

/-- A row still in use was in use, for the same address. -/
private theorem Became.named {station : _root_.Link.Station.Config} {clock : U64} {old n : Neighbour}
    (after : Became station clock old n) (kept : n.kept ≠ .Empty) : old.kept ≠ .Empty ∧ n.address = old.address := by
  rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, _, empty, _⟩ | ⟨_, some_, _, rfl⟩
  · exact ⟨kept, rfl⟩
  · exact absurd empty kept
  · exact ⟨some_, rfl⟩

private theorem row_became {c : _root_.Link.Calls.Config} {s s0 : lm.State} {q : _root_.Link.Calls.State}
    {bs : Slice U32} {clock : U64} {station : _root_.Link.Station.Config} (inv : StateInv c s q)
    (run : Link.set_ipv4_broadcasts lm.mem { s with now := clock } bs = ok s0) (agree : ArpBroadcastsAgree s0 station)
    (place : Nat) (old n : Neighbour) (here : s.neighbours.val[place]? = some old)
    (there : s0.neighbours.val[place]? = some n) : Became station clock old n := by
  have test (address : U32) : Link.broadcast_hop4 lm.mem s0 address = ok (isIpv4BroadcastBool station (bytes4 address)) := by
    rw [broadcast_hop4_iff_station_isIpv4Broadcast agree]
  obtain ⟨visited, others⟩ := LinkLayerTop.set_ipv4_broadcasts_row run place old n here there
  simp only [test, ok.injEq] at visited
  have cleared := inv.nb_empty_cleared old (List.mem_of_getElem? here)
  by_cases used : place < s.neighbours_used.val
  · obtain ⟨failed, row⟩ := visited used
    refine ⟨?_, ?_⟩
    · rcases failed with ⟨struck, gone⟩ | ⟨plain, same⟩
      · exact .inl ⟨struck, by rw [gone]; simp [LinkEffect.no_neighbour_eq]⟩
      · exact .inr ⟨Bool.eq_false_iff.mpr fun is => plain (congrArg ok is), same⟩
    · rcases row with ⟨plain, same⟩ | ⟨struck, late, gone⟩ | ⟨struck, ⟨t, asked, _⟩, stays⟩
      · exact .inl ⟨Bool.eq_false_iff.mpr fun is => plain (congrArg ok is), _, same⟩
      · exact .inr (.inl ⟨struck, late, by rw [gone]; rfl, by rw [gone]; rfl, by rw [gone]; rfl⟩)
      · refine .inr (.inr ⟨struck, fun empty => ?_, _, stays⟩)
        rw [(cleared empty).1] at asked
        cases asked
  · obtain rfl := others used
    have low : place < s.neighbours.val.length := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨empty, zero⟩ := inv.nb_used_bound.2 place (Nat.le_of_not_lt used) low n here
    refine ⟨?_, ?_⟩
    · cases struck : isIpv4BroadcastBool station (bytes4 n.failed.address) with
      | true => exact .inl ⟨rfl, zero⟩
      | false => exact .inr ⟨rfl, rfl⟩
    · cases struck : isIpv4BroadcastBool station (bytes4 n.address) with
      | true =>
        obtain ⟨never, none_⟩ := cleared empty
        exact .inr (.inl ⟨rfl, fun t asked => (by rw [never] at asked; cases asked), empty, never, none_⟩)
      | false => exact .inl ⟨rfl, n.failed, rfl⟩

/-- `Link.set_ipv4_broadcasts` keeps `StateInv` and `ResolutionCapacity` for any ARP
table, with the new list in the station (`withBroadcasts`) and the lookups of the new
broadcasts dropped (`filterBroadcastArp`). The call may be made while the Link's own
clock is still at an earlier `clock`. -/
theorem stateInv_set_ipv4_broadcasts_at
    {c : _root_.Link.Calls.Config} {s s0 : lm.State}
    {q : _root_.Link.Calls.State} {bs : Slice U32} {clock : U64}
    (inv : StateInv c s q) (early : clock.val ≤ s.now.val)
    (run : Link.set_ipv4_broadcasts lm.mem { s with now := clock } bs = ok s0) :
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
  have rows := row_became inv run agree
  obtain ⟨usedLe, trimmed, _⟩ := LinkLayerTop.set_ipv4_broadcasts_used run
  -- the old row behind each new one, and the new row in the place of each old one
  have places := LinkLayerTop.set_ipv4_broadcasts_places run
  have back : ∀ j < s0.neighbours.val.length, ∀ n, s0.neighbours.val[j]? = some n → ∃ old, s.neighbours.val[j]? = some old ∧
      Became c'.station clock old n := by
    intro j hj n read
    have here := List.getElem?_eq_getElem (l := s.neighbours.val) (i := j) (hj.trans_eq places)
    exact ⟨_, here, rows j _ n here read⟩
  have backMem : ∀ n ∈ s0.neighbours.val, ∃ old ∈ s.neighbours.val,
      Became c'.station clock old n := by
    intro n member
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    obtain ⟨old, here, after⟩ := back j inside _ (List.getElem?_eq_getElem inside)
    exact ⟨old, List.mem_of_getElem? here, after⟩
  have forth : ∀ old ∈ s.neighbours.val, ∃ n ∈ s0.neighbours.val,
      Became c'.station clock old n := by
    intro old member
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    have there := List.getElem?_eq_getElem (l := s0.neighbours.val) (i := j)
      (inside.trans_eq places.symm)
    exact ⟨_, List.mem_of_getElem? there, rows j _ _ (List.getElem?_eq_getElem inside) there⟩
  -- a row still being looked up is untouched, and no broadcast
  have looking : ∀ n ∈ s0.neighbours.val, isPending n.kept →
      ∃ old ∈ s.neighbours.val, isIpv4BroadcastBool c'.station (bytes4 old.address) = false ∧
        ∃ failed, n = { old with failed := failed } := by
    intro n member unresolved
    obtain ⟨old, oldMember, _, after⟩ := backMem n member
    rcases after with ⟨plain, same⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, rfl⟩
    · exact ⟨old, oldMember, plain, same⟩
    · exact absurd empty (LinkEffect.isPending_ne_empty unresolved)
    · cases unresolved
  -- what is dropped says nothing of an address that is no broadcast
  have plainOnly {entries : List (_root_.Link.Bytes × Nat)} {hop : _root_.Link.Bytes}
      (plain : isIpv4BroadcastBool c'.station hop = false) :
      ofHop (entries.filter fun e => !isIpv4BroadcastBool c'.station e.1) hop = ofHop entries hop :=
    ofHop_filter _ fun e _ named => by simp [named, plain]
  -- the station takes the new list
  have listed : StateInv c'
      { s with ipv4_broadcasts := s0.ipv4_broadcasts, broadcasts_len := s0.broadcasts_len } q :=
    { inv with station_broadcasts := agree, notice_places := ⟨inv.notice_places.most, inv.notice_places.room.same rfl⟩ }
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
      obtain ⟨keptOld, eq⟩ := after.named keptN
      obtain ⟨keptOld', eq'⟩ := after'.named keptM
      rw [eq, eq']
      exact inv.nb_nodup i j (places ▸ hi) (places ▸ hj) different old old' here here' keptOld keptOld'
    case nbResolvedInTable =>
      intro n member resolved live
      obtain ⟨old, oldMember, after⟩ := backMem n member
      rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, rfl⟩
      · have keep : s0.keep_ms = s.keep_ms := keeps .keepMs (by decide)
        obtain ⟨t, held⟩ := inv.nb_resolved_in_table old oldMember resolved live
        rw [← keep] at held
        exact ⟨t, { mem := held.mem, until_eq := held.until_eq, times_eq := held.times_eq }⟩
      · rw [resolved] at empty; cases empty
      · exact absurd early (Nat.not_le.mpr live)
    case askedBound =>
      intro request found
      rcases inv.asked_bound request found with ⟨old, oldMember, kept, address, t, asked, le⟩ | past
      · obtain ⟨n, member, after⟩ := forth old oldMember
        rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, late, _⟩ | ⟨_, _, _, rfl⟩
        · exact .inl ⟨_, member, kept, address, t, asked, le⟩
        · exact .inr (Nat.le_trans (Nat.add_le_add_right le 1000) (Nat.le_trans (late t asked) early))
        · exact .inl ⟨_, member, fun empty => (by cases empty), address, t, asked, le⟩
      · exact .inr past
    case nbAskedLe =>
      intro n member t asked
      obtain ⟨old, oldMember, after⟩ := backMem n member
      rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, _, _, never, _⟩ | ⟨_, _, _, rfl⟩
      · exact inv.nb_asked_le old oldMember t asked
      · rw [never] at asked; cases asked
      · exact inv.nb_asked_le old oldMember t asked
    case nbEmptyCleared =>
      intro n member empty
      obtain ⟨old, oldMember, after⟩ := backMem n member
      rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, _, _, never, none_⟩ | ⟨_, _, _, rfl⟩
      · exact inv.nb_empty_cleared old oldMember empty
      · exact ⟨never, none_⟩
      · cases empty
    case arpDueBound =>
      obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run lm.mem _ bs s0 run
      have same : s0.neighbours = w.afterTrim.neighbours := congrArg (·.neighbours) hw.outEq
      exact (ArpRearmed.of_run (by rw [← same, places]; exact inv.notice_places.room.neighbour) (hw.rearmCall.trans (congrArg ok hw.outEq.symm))).retry
    case nbWantUnicast =>
      intro n member unresolved want
      obtain ⟨old, oldMember, _, _, rfl⟩ := looking n member unresolved
      exact inv.nb_want_unicast old oldMember unresolved want
    case nbArpUnresolvedWanted =>
      intro n member unresolved
      obtain ⟨old, oldMember, _, _, rfl⟩ := looking n member unresolved
      exact inv.nb_arp_unresolved_wanted old oldMember unresolved
    case nbTold =>
      intro n member unresolved
      obtain ⟨old, oldMember, _, _, rfl⟩ := looking n member unresolved
      exact inv.nb_told old oldMember unresolved
    case nbArpAttempts =>
      intro found member unresolved
      obtain ⟨row, old, plain, _, rfl⟩ := looking found member unresolved
      obtain ⟨few, history⟩ := inv.nb_arp_attempts row old unresolved
      exact ⟨few, fun positive => (history positive).imp_right fun history =>
        history.congr (plainOnly plain) (plainOnly plain)⟩
    case nbArpCounted =>
      refine inv.nb_arp_counted.kept fun address => ?_
      cases named : isIpv4BroadcastBool c'.station (bytes4 address) with
      | true =>
        refine .inl (arpAttempts_nil fun e member same => ?_)
        have plain := (List.mem_filter.mp member).2
        rw [same, named] at plain
        cases plain
      | false =>
        refine .inr ⟨arpAttempts_congr (plainOnly named) (plainOnly named), fun old member unresolved is => ?_⟩
        subst is
        obtain ⟨n, there, after⟩ := forth old member
        rcases after.2 with ⟨_, _, rfl⟩ | ⟨broadcast, _⟩ | ⟨broadcast, _⟩
        · exact ⟨_, there, rfl, rfl, rfl, rfl⟩
        all_goals rw [named] at broadcast; cases broadcast
    case nbHoldEnds =>
      intro n member
      obtain ⟨old, oldMember, after⟩ := backMem n member
      obtain ⟨soon, spaced⟩ := inv.nb_hold_ends old oldMember
      have less : n.failed.until.val ≤ old.failed.until.val := by
        rcases after.1 with ⟨_, zero⟩ | ⟨_, same⟩
        · rw [zero]; exact Nat.zero_le _
        · rw [same]
      rw [show s0.unreachable_ms = s.unreachable_ms from keeps .unreachableMs (by decide)]
      refine ⟨less.trans soon, fun pending counted last asked => (Nat.add_le_add_right less _).trans ?_⟩
      rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, rfl⟩
      · exact spaced pending counted last asked
      · exact absurd empty (LinkEffect.isPending_ne_empty pending)
      · cases pending
    case nbArpWaiting =>
      intro found member unresolved
      obtain ⟨row, old, _, _, rfl⟩ := looking found member unresolved
      have table := inv.nb_arp_waiting row old unresolved
      have keep : s0.keep_ms = s.keep_ms := keeps .keepMs (by decide)
      change 0 < row.sent.val → ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address →
        entry.2.merged + s0.keep_ms.val ≤ s.now.val
      rw [keep]
      exact table
    case nbUnfailed =>
      intro n member kept expiry found
      obtain ⟨old, oldMember, after⟩ := backMem n member
      obtain ⟨keptOld, eq⟩ := after.named kept
      rw [eq] at found
      exact inv.nb_unfailed old oldMember keptOld expiry (List.mem_filter.mp found).1
    case nbArpCooldown =>
      intro address expiry live
      have formal := inv.nb_arp_cooldown address expiry live
      change (bytes4 address, expiry) ∈ q.failed4.filter _ ↔ _
      rw [List.mem_filter, formal]
      constructor
      · rintro ⟨⟨old, oldMember, rfl, date⟩, plain⟩
        change (!isIpv4BroadcastBool c'.station (bytes4 old.failed.address)) = true at plain
        obtain ⟨n, member, ⟨bad, _⟩ | ⟨_, same⟩, _⟩ := forth old oldMember
        · rw [bad] at plain; cases plain
        · exact ⟨n, member, by rw [same], by rw [same]; exact date⟩
      · rintro ⟨n, member, rfl, date⟩
        obtain ⟨old, oldMember, ⟨_, zero⟩ | ⟨plain, same⟩, _⟩ := backMem n member
        · have : n.failed.«until».val = 0 := by rw [zero]; rfl
          change s.now.val < expiry at live
          omega
        · rw [same] at date ⊢
          refine ⟨⟨old, oldMember, rfl, date⟩, ?_⟩
          change (!isIpv4BroadcastBool c'.station (bytes4 old.failed.address)) = true
          rw [plain]
          rfl
    case noticePlaces =>
      have cache : s0.nd.cache = s.nd.cache := keeps .ndCache (by decide)
      have ups : s0.owed_up = s.owed_up := keeps .owedUp (by decide)
      have held : NoticePlaces c s0 := inv.notice_places.same (tablePlaces_eq.mpr ⟨places, congrArg (·.val.length) cache,
        congrArg (·.val.length) ups⟩) (keeps .upwardNotices (by decide))
      exact ⟨held.most, held.room.same rfl⟩
    case nbUsedBound =>
      refine ⟨(usedLe.trans inv.nb_used_bound.1).trans_eq places.symm, fun j ge hj n read => ?_⟩
      by_cases ltOld : j < s.neighbours_used.val
      · exact trimmed j n ge ltOld read
      · obtain ⟨old, here, after⟩ := back j hj n read
        have empty := inv.nb_used_bound.2 j (Nat.le_of_not_lt ltOld) (hj.trans_eq places) old here
        refine ⟨?_, ?_⟩
        · rcases after.2 with ⟨_, _, rfl⟩ | ⟨_, _, gone, _⟩ | ⟨_, some_, _⟩
          · exact empty.1
          · exact gone
          · exact absurd empty.1 some_
        · rcases after.1 with ⟨_, zero⟩ | ⟨_, same⟩
          · exact zero
          · rw [same]; exact empty.2
    case nbHintValid =>
      intro live
      obtain ⟨sameHint, sameRow⟩ := LinkLayerTop.set_ipv4_broadcasts_hint run live
      change s0.neighbour_hint = s.neighbour_hint at sameHint
      change s0.neighbour_hint.«until» ≠ 0#u64 at live
      rw [sameHint] at live
      obtain ⟨inside, old, held, resolved, names⟩ := inv.nb_hint_valid live
      obtain ⟨n, read, same⟩ := sameRow old held
      have named : n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
          n.link = s.neighbour_hint.link ∧ n.«until» = s.neighbour_hint.«until» := by
        rw [same]; exact ⟨resolved, names⟩
      change s0.neighbour_hint.at.val < s0.neighbours_used.val ∧
        ∃ n, s0.neighbours.val[s0.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
          n.address = s0.neighbour_hint.address ∧ n.link = s0.neighbour_hint.link ∧
          n.«until» = s0.neighbour_hint.«until»
      rw [sameHint]
      refine ⟨Nat.lt_of_not_le fun past => ?_, n, read, named⟩
      have empty := (trimmed _ n past inside read).1
      rw [named.1] at empty
      cases empty
  · intro room
    unfold ResolutionCapacity pendingNdCount at room ⊢
    have len : s0.owed_up_len = s.owed_up_len := keeps .owedUpLen (by decide)
    have cache : s0.nd.cache = s.nd.cache := keeps .ndCache (by decide)
    have ups : s0.owed_up = s.owed_up := keeps .owedUp (by decide)
    rw [len, cache, ups]
    have fewer : pendingArpCount s0 ≤ pendingArpCount s := by
      unfold pendingArpCount
      refine pendingArpCount_le_of_pointwise places.symm fun j hj => ?_
      rcases (rows j _ _ (List.getElem?_eq_getElem hj)
        (List.getElem?_eq_getElem (hj.trans_eq places.symm))).2 with
        ⟨_, _, same⟩ | ⟨_, _, empty, _⟩ | ⟨_, _, _, stays⟩
      · exact .inl (by rw [same]; rfl)
      · right; unfold isPendingArp; rw [empty]; rfl
      · right; rw [stays]; rfl
    omega

#print axioms stateInv_set_ipv4_broadcasts_at

end LinkLayerForm
