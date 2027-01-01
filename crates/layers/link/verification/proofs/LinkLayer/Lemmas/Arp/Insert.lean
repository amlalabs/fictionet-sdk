import LinkLayer.Effect.Arp
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.ForgetFailure
import LinkLayer.Lemmas.Arp.Held
import Library

/-! # A new ARP row keeps the Link invariant

For the pair of an ARP packet and for one the program teaches, at any link address. With or without a place for it,
the pair ends the hold after a failed lookup of its address. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- The failures of `address` end where none is in force and no request for it is on record. -/
theorem _root_.LinkLayerState.StateInv.hold_ended {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U32)
    (over : ∀ row ∈ s.neighbours.val, row.failed.address = address → row.failed.until.val ≤ s.now.val)
    (unasked : ∀ e ∈ q.arp.unanswered, e.1 ≠ bytes4 address) :
    StateInv c s { q with failed4 := q.failed4.filter (fun row => row.1 != bytes4 address) } := by
  have kept {host : U32} (other : host ≠ address) :
      ofHop (q.failed4.filter fun row => row.1 != bytes4 address) (bytes4 host) = ofHop q.failed4 (bytes4 host) :=
    ofHop_filter _ fun e _ named => bne_iff_ne.mpr fun same => other (bytes4_inj (named.symm.trans same))
  exact LinkStateFrame.inv_frame inv [] [.failed4] (by frame_same) (by frame_same) (by
    state_frame_rest
    case nbUnfailed =>
      exact fun row member used expiry found => inv.nb_unfailed row member used expiry (List.mem_filter.mp found).1
    case nbArpAttempts =>
      intro row member pending
      obtain ⟨few, history⟩ := inv.nb_arp_attempts row member pending
      refine ⟨few, fun counted => (history counted).imp_right fun history => history.congr rfl (kept fun same => ?_)⟩
      obtain ⟨last, attempt⟩ := history
      exact unasked _ attempt.on_record (congrArg bytes4 same)
    case nbArpCounted =>
      refine inv.nb_arp_counted.kept fun host => ?_
      by_cases same : host = address
      · exact .inl (arpAttempts_nil (same ▸ unasked))
      · exact .inr ⟨arpAttempts_congr rfl (kept same), fun row member _ _ => ⟨row, member, rfl, rfl, rfl, rfl⟩⟩
    case nbArpCooldown => exact inv.arp_cooldown_filter address over)

/-- `merge` at an address no live row has, while the rule's table has no pair for it either. The
table takes the new pair whether or not the cache had a place, and the requests for its address and the hold on it end. -/
theorem insert_keeps_stateInv {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (sender : U32) (sender_link : Std.Array U8 6#usize) {insert : Insert}
    (adds : insert ≠ .No) (heard : Heard) (ordinary : Link.arp_group4 lm.mem s sender = ok false)
    (notHeld : ∀ n ∈ s.neighbours.val, n.address = sender → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    (unpaired : ∀ ea ∈ q.arp.table, ea.1.spa ≠ bytes4 sender) :
    ∃ out, Link.merge lm.mem s sender sender_link s.now insert heard = ok (false, out) ∧
      out = { s with
        neighbours := out.neighbours
        neighbours_used := out.neighbours_used
        neighbour_hint := out.neighbour_hint
        arp_due := out.arp_due } ∧
      StateInv c out { q with
        arp := { q.arp with
          table := q.arp.table ++ [(⟨0x0800, bytes4 sender, sender_link.val.map _root_.Link.ofWire⟩, ⟨s.now.val, s.now.val, LinkEffect.confirms heard⟩)]
          unanswered := q.arp.unanswered.filter (fun row => row.1 != bytes4 sender) }
        failed4 := q.failed4.filter (fun row => row.1 != bytes4 sender) } ∧
      (ArpRequestsRecorded s q → ArpRequestsRecorded out q) := by
  obtain ⟨s₁, forgotten, s3, learned, frame, used3, hint3, cases3⟩ :=
    merge_insert_spec s sender sender_link insert heard adds ordinary inv.addrs4_len notHeld inv.nb_nodup inv.nb_used_bound
      inv.nb_hint_valid
  have rest := forgotten.rest
  have now₁ : s₁.now = s.now := by rw [rest]
  have over := forgotten.none_in_force
  have inv₁ : StateInv c s₁ (withoutHold q sender s₁.now) := by rw [now₁]; exact forgotten.inv inv
  refine ⟨s3, learned, by rw [frame, rest], ?_⟩
  rw [← withoutHold_filter q sender s.now, ← withoutHold_asks q sender s.now, ← now₁]
  let asks := (withoutHold q sender s₁.now).arp.unanswered.filter fun row => row.1 != bytes4 sender
  have unasked : ∀ e ∈ asks, e.1 ≠ bytes4 sender := fun e member => bne_iff_ne.mp (List.mem_filter.mp member).2
  have others {host : U32} (other : host ≠ sender) :
      ofHop asks (bytes4 host) = ofHop (withoutHold q sender s₁.now).arp.unanswered (bytes4 host) :=
    ofHop_filter _ fun e _ named => bne_iff_ne.mpr fun same => other (bytes4_inj (named.symm.trans same))
  let pair : _root_.Link.Arp.Entry × _root_.Link.Arp.Times := (⟨0x0800, bytes4 sender, sender_link.val.map _root_.Link.ofWire⟩, ⟨s₁.now.val, s₁.now.val, LinkEffect.confirms heard⟩)
  have paired_nodup : ((q.arp.table ++ [pair]).map (fun ea => ea.1.spa)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨inv.table_nodup, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hx
    cases List.mem_singleton.mp hy
    exact unpaired ea hea heq
  have paired_pro : ∀ ea ∈ q.arp.table ++ [pair],
      ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧ ea.2.merged ≤ s₁.now.val := by
    intro ea member
    rcases List.mem_append.mp member with prior | new
    · exact inv₁.table_pro ea prior
    · cases List.mem_singleton.mp new
      exact ⟨rfl, bytes4_length sender, (List.length_map _).trans sender_link.property, le_refl _⟩
  have paired_waiting : ∀ row ∈ s₁.neighbours.val, isPending row.kept → row.address ≠ sender → 0 < row.sent.val →
      ∀ entry ∈ q.arp.table ++ [pair], entry.1.spa = bytes4 row.address → entry.2.merged + s₁.keep_ms.val ≤ s₁.now.val := by
    intro row member pending different counted entry found same
    rcases List.mem_append.mp found with prior | new
    · exact inv₁.nb_arp_waiting row member pending counted entry prior same
    · cases List.mem_singleton.mp new
      exact absurd (bytes4_inj same).symm different
  rcases cases3 with ⟨rfl, noSender⟩ | ⟨idx, hidx8, old, asked, origin, hold_get, hold_ok, hask_same, hask_new, hs3_nb_val⟩
  · -- No place for the sender: the cache keeps no pair, and the hold is over.
    have different : ∀ row ∈ s3.neighbours.val, isPending row.kept → row.address ≠ sender :=
      fun row member pending => noSender row member (isPending_ne_empty pending)
    have paired : StateInv c s3 { withoutHold q sender s3.now with
        arp := { q.arp with table := q.arp.table ++ [pair], unanswered := asks } } :=
      LinkStateFrame.inv_frame inv₁ [] [.arpTable, .arpUnanswered] (by frame_same) (by frame_same) (by
        state_frame_rest
        case nbResolvedInTable =>
          intro m member resolved live
          obtain ⟨t, held⟩ := inv₁.nb_resolved_in_table m member resolved live
          exact ⟨t, { held with mem := List.mem_append_left _ held.mem }⟩
        case tablePro => exact paired_pro
        case tableNodup => exact paired_nodup
        case nbArpAttempts =>
          exact fun row member pending => (inv₁.nb_arp_attempts row member pending).imp_right fun history counted =>
            (history counted).imp_right fun history => history.congr (others (different row member pending)) rfl
        case nbArpCounted =>
          refine inv₁.nb_arp_counted.kept fun host => ?_
          by_cases same : host = sender
          · exact .inl (arpAttempts_nil (same ▸ unasked))
          · exact .inr ⟨arpAttempts_congr (others same) rfl, fun row member _ _ => ⟨row, member, rfl, rfl, rfl, rfl⟩⟩
        case nbArpWaiting =>
          exact fun row member pending => paired_waiting row member pending (different row member pending))
    exact ⟨paired.hold_ended sender over unasked, forgotten.requests_recorded⟩
  · -- Inserted at slot `idx` in `s3.neighbours`
    replace hidx8 : idx < s₁.neighbours.val.length := by rw [forgotten.size]; exact hidx8
    let n_ins : Neighbour :=
      LinkEffect.mergedRow old sender sender_link (LinkEffect.mergeUntil s₁.now s₁.keep_ms) s₁.now heard asked origin
    have hs3_now : s3.now = s₁.now := by rw [frame]
    have hs3_keep : s3.keep_ms = s₁.keep_ms := by rw [frame]
    have hask_le : ∀ a : U64, asked = .At a → a.val ≤ s₁.now.val := by
      intro a ha
      by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
      · obtain ⟨askedOld, -⟩ := hask_same hsame
        rw [askedOld] at ha
        exact inv₁.nb_asked_le old (List.mem_of_getElem? hold_get) a ha
      · obtain ⟨askedNever, -⟩ := hask_new hsame
        rw [askedNever] at ha; cases ha
    -- a row still being looked up was there before, for another address
    have waiting : ∀ row ∈ s3.neighbours.val, isPending row.kept → row ∈ s₁.neighbours.val ∧ row.address ≠ sender := by
      intro row member unresolved
      rw [hs3_nb_val] at member
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
      by_cases sameIndex : j = idx
      · subst j
        rw [List.getElem_set_self] at unresolved
        cases unresolved
      · rw [List.getElem_set_ne (Ne.symm sameIndex)] at unresolved ⊢
        have oldInside : j < s₁.neighbours.val.length := by rwa [List.length_set] at inside
        have there := List.getElem_mem oldInside
        have notEmpty := LinkEffect.isPending_ne_empty unresolved
        refine ⟨there, ?_⟩
        by_cases same : old.kept ≠ .Empty ∧ old.address = sender
        · exact fun named => inv₁.nb_nodup j idx oldInside hidx8 sameIndex _ old
            (List.getElem?_eq_getElem oldInside) hold_get notEmpty same.1 (named.trans same.2.symm)
        · exact (hask_new same).2.2 _ there notEmpty
    have written : StateInv c s3 { withoutHold q sender s₁.now with
        arp := { q.arp with table := q.arp.table ++ [pair], unanswered := asks } } :=
      LinkStateFrame.inv_frame inv₁ [.neighbours, .neighboursUsed, .neighbourHint] [.arpTable, .arpUnanswered]
        (by frame_same [frame, hs3_now, hs3_nb_val, hs3_keep])
        (by frame_same)
        (by
          state_frame_rest
          case noticePlaces =>
            exact inv₁.notice_places.same (tablePlaces_eq.mpr ⟨by rw [hs3_nb_val, List.length_set], by rw [frame], by rw [frame]⟩) (by rw [frame])
          case nbNodup =>
            exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                rw [hs3_nb_val, List.length_set] at hi hj
                rw [hs3_nb_val] at hm1 hm2
                by_cases hi_eq : i = idx
                · subst hi_eq
                  rw [List.getElem?_set_self hidx8] at hm1; cases hm1
                  rw [List.getElem?_set_ne (Ne.symm (Ne.symm hij))] at hm2
                  by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
                  · rw [← hsame.2]
                    exact inv₁.nb_nodup i j hi hj hij old m2 hold_get hm2 hsame.1 hne2
                  · obtain ⟨-, -, othersDiffer⟩ := hask_new hsame
                    exact (othersDiffer m2 (List.mem_of_getElem? hm2) hne2).symm
                · by_cases hj_eq : j = idx
                  · subst hj_eq
                    rw [List.getElem?_set_self hidx8] at hm2; cases hm2
                    rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                    by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
                    · rw [← hsame.2]
                      exact inv₁.nb_nodup i j hi hj hij m1 old hm1 hold_get hne1 hsame.1
                    · obtain ⟨-, -, othersDiffer⟩ := hask_new hsame
                      exact othersDiffer m1 (List.mem_of_getElem? hm1) hne1
                  · rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                    rw [List.getElem?_set_ne (Ne.symm hj_eq)] at hm2
                    exact inv₁.nb_nodup i j hi hj hij m1 m2 hm1 hm2 hne1 hne2
          case nbResolvedInTable =>
            exact fun m hm hmr hmu => by
                rw [hs3_now] at hmu; rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmr hmu ⊢
                  refine ⟨_, { mem := List.mem_append_right _ (List.mem_singleton_self _), until_eq := ?_, times_eq := rfl }⟩
                  simp only [LinkEffect.mergedRow, LinkEffect.mergeUntil]
                  rw [Library.u64_saturating_add_val, hs3_keep]
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                  have hj0 : j < s₁.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                  obtain ⟨t0, t0_held⟩ := inv₁.nb_resolved_in_table _ (List.getElem_mem hj0) hmr hmu
                  refine ⟨t0, { t0_held with mem := List.mem_append_left _ t0_held.mem, until_eq := by rw [hs3_keep]; exact t0_held.until_eq }⟩
          case tablePro => rw [hs3_now]; exact paired_pro
          case tableNodup => exact paired_nodup
          case nbUnfailed =>
            intro m member used expiry found
            rw [hs3_nb_val] at member
            rw [hs3_now]
            rcases List.mem_or_eq_of_mem_set member with prior | rfl
            · exact inv₁.nb_unfailed m prior used expiry found
            · exact Nat.not_lt.mp fun live => of_decide_eq_true (List.mem_filter.mp found).2 ⟨rfl, live⟩
          case askedBound =>
            exact fun p hp => by
                rw [hs3_now]
                rcases inv₁.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = idx
                  · subst hji
                    have hmj : s₁.neighbours.val[j] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                    rw [hmj] at hmk hma hmask
                    rcases hold_ok with hke | haddr | ⟨-, hsp⟩
                    · exact absurd hke hmk
                    · left
                      obtain ⟨hask_eq, -⟩ := hask_same ⟨hmk, haddr⟩
                      refine ⟨n_ins, ?_, by simp [n_ins, LinkEffect.mergedRow], by dsimp [n_ins, LinkEffect.mergedRow]; rw [← haddr]; exact hma, a, by dsimp [n_ins, LinkEffect.mergedRow]; rw [hask_eq]; exact hmask, hpa⟩
                      rw [hs3_nb_val]
                      have hmem' : (s₁.neighbours.val.set j n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                      rwa [List.getElem_set_self] at hmem'
                    · right
                      rw [hmask] at hsp; omega
                  · left
                    refine ⟨s₁.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                    rw [hs3_nb_val]
                    have hmem' : (s₁.neighbours.val.set idx n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr h1000
          case nbAskedLe =>
            exact fun m hm a hma => by
                rw [hs3_now]; rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hma; exact hask_le a hma
                · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                  exact inv₁.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
          case nbEmptyCleared =>
            exact fun m hm he => by
                rw [hs3_nb_val] at hm
                rcases List.mem_or_eq_of_mem_set hm with prior | rfl
                · exact inv₁.nb_empty_cleared m prior he
                · cases he
          case arpDueBound =>
            exact fun hp m hm hmk hmw => by
                rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  have hj0 : j < s₁.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                  have hb := inv₁.arp_due_bound (by rw [frame] at hp; exact hp) _ (List.getElem_mem hj0) hmk hmw
                  have hdue_eq : s3.arp_due = s₁.arp_due := by rw [frame]
                  rw [hdue_eq]; exact hb
          case nbWantUnicast =>
            exact fun m hm hmk hmw => by
                rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  exact inv₁.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
          case nbArpUnresolvedWanted =>
            exact fun row member unresolved => inv₁.nb_arp_unresolved_wanted row (waiting row member unresolved).1 unresolved
          case nbTold =>
            exact fun row member unresolved => inv₁.nb_told row (waiting row member unresolved).1 unresolved
          case nbArpAttempts =>
            intro row member unresolved
            obtain ⟨there, different⟩ := waiting row member unresolved
            exact (inv₁.nb_arp_attempts row there unresolved).imp_right fun history counted =>
              (history counted).imp_right fun history => history.congr (others different) rfl
          case nbArpCounted =>
            refine inv₁.nb_arp_counted.kept fun host => ?_
            by_cases same : host = sender
            · exact .inl (arpAttempts_nil (same ▸ unasked))
            refine .inr ⟨arpAttempts_congr (others same) rfl, fun row member unresolved named => ⟨row, ?_, rfl, rfl, rfl, rfl⟩⟩
            obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
            have apart : idx ≠ j := by
              rintro rfl
              obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hold_get)
              rcases hold_ok with empty | own | ⟨open_, _⟩
              · rw [unresolved] at empty; cases empty
              · exact same (named.symm.trans own)
              · have wanted := (open_ (by rw [unresolved]; rfl)).2
                rw [unresolved] at wanted; cases wanted
            rw [hs3_nb_val]
            exact List.mem_of_getElem? ((List.getElem?_set_ne apart).trans (List.getElem?_eq_getElem inside))
          case nbHoldEnds =>
            rw [hs3_now, show s3.unreachable_ms = s₁.unreachable_ms by rw [frame], hs3_nb_val]
            exact HoldEnds.set inv₁.nb_hold_ends hold_get rfl nofun
          case nbArpWaiting =>
            intro row member unresolved
            obtain ⟨there, different⟩ := waiting row member unresolved
            rw [hs3_now, hs3_keep]
            exact paired_waiting row there unresolved different
          case nbArpCooldown =>
            intro address expiry live
            rw [hs3_now] at live
            rw [hs3_nb_val]
            exact inv₁.arp_cooldown_set (replacement := mergedRow old sender sender_link
              (mergeUntil s₁.now s₁.keep_ms) s₁.now heard asked origin) hold_get rfl address expiry live
          case nbUsedBound =>
            exact ⟨used3.1, fun j low high => used3.2 j low (by rwa [hs3_nb_val, List.length_set, forgotten.size] at high)⟩
          case nbHintValid => exact hint3)
    refine ⟨written.hold_ended sender ?_ unasked, fun before => ?_⟩
    · intro row member named
      rw [hs3_nb_val] at member
      rw [hs3_now]
      rcases List.mem_or_eq_of_mem_set member with prior | rfl
      · exact over row prior named
      · exact over old (List.mem_of_getElem? hold_get) named
    · refine (forgotten.requests_recorded before).write hs3_nb_val fun at_ asks => ?_
      by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
      · change (bytes4 sender, _) ∈ _
        rw [← hsame.2]
        exact forgotten.requests_recorded before old (List.mem_of_getElem? hold_get) at_ ((hask_same hsame).1.symm.trans asks)
      · cases (hask_new hsame).1.symm.trans asks

#print axioms insert_keeps_stateInv

end LinkLayerArp
