import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Lemmas.Arp.Lock
import LinkLayer.Lemmas.Arp.Request
import Library

/-! # The ARP merge of `Link::arp` keeps the state invariant

`merge_keeps_inv`: after `merge(..., Insert.No)` of a pair of `sender`, the
cache and the timed table whose entry of `sender` got the same change still
satisfy `StateInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- A table without an entry of `spa` has none to change. -/
theorem map_unpaired {spa : _root_.Link.Bytes} {table : _root_.Link.Arp.TimedTable}
    {after : _root_.Link.Arp.Entry × _root_.Link.Arp.Times → _root_.Link.Arp.Entry × _root_.Link.Arp.Times}
    (kept : ∀ ea ∈ table, ea.1.spa = spa → after ea = ea) :
    (table.map fun ea => if ea.1.pro == 0x0800 && ea.1.spa == spa then after ea else ea) = table := by
  conv_rhs => rw [← List.map_id table]
  refine List.map_congr_left fun ea member => ?_
  split
  · rename_i named
    exact kept ea member (beq_iff_eq.mp (Bool.and_eq_true_iff.mp named).2)
  · rfl

/-- `after` is what the merge of `link` does to the entry of the held row of `sender`. -/
theorem merge_keeps_inv {c : _root_.Link.Calls.Config} {s s1 : lm.State} {q : _root_.Link.Calls.State} {sender : U32}
    {link : Std.Array U8 6#usize} {heard : Heard} {merged : Bool}
    {after : _root_.Link.Arp.Entry × _root_.Link.Arp.Times → _root_.Link.Arp.Entry × _root_.Link.Arp.Times}
    (inv : StateInv c s q) (fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout)
    (unheld : (∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ sender) →
      ∀ ea ∈ q.arp.table, ea.1.spa ≠ bytes4 sender)
    (agrees : ∀ n ∈ s.neighbours.val, n.address = sender → n.kept = .Resolved → s.now.val < n.until.val →
      after (rowEntry n) = rowEntry (mergedInto n link (mergeUntil s.now s.keep_ms) s.now heard))
    (post : MergeNoSpecPost s sender link heard merged s1) :
    StateInv c s1 { q with arp := { q.arp with
      table := q.arp.table.map fun ea => if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then after ea else ea
      clock := s.now.val } } := by
  have frame := post.frame
  have unchanged (stays : s1 = s) (kept : ∀ ea ∈ q.arp.table, ea.1.spa = bytes4 sender → after ea = ea) :
      StateInv c s1 { q with arp := { q.arp with
        table := q.arp.table.map fun ea => if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then after ea else ea
        clock := s.now.val } } := by
    rw [map_unpaired kept, ← inv.clock_eq, stays]
    exact inv
  cases hm : merged with
  | false =>
    obtain ⟨stays, unmerged⟩ := post.merge_false hm
    exact unchanged stays fun ea member named =>
      absurd named (unheld (fun n there resolved live named => unmerged n there named ⟨resolved, live⟩) ea member)
  | true =>
    obtain ⟨idx, n, row⟩ := post.merge_true hm
    obtain ⟨_, paired⟩ := inv.nb_resolved_in_table n (List.mem_of_getElem? row.read) row.resolved row.live
    have pair := paired.mem
    rw [← paired.times_eq] at pair
    have became := agrees n (List.mem_of_getElem? row.read) row.address row.resolved row.live
    -- The sender's one entry is `n`'s
    have sole : ∀ ea ∈ q.arp.table, ea.1.spa = bytes4 sender → ea = rowEntry n := fun ea member same =>
      List.inj_on_of_nodup_map inv.table_nodup member pair (by rw [same, rowEntry, row.address])
    cases lock : mergeLocks heard n link s.now with
    | true =>
      rw [mergedInto, ite_eq_left lock] at became
      exact unchanged (row.locked lock) fun ea member named => by rw [sole ea member named, became]
    | false =>
    rw [mergedInto, ite_eq_right (by simp [lock])] at became
    let new : Neighbour := heldRow n link (mergeUntil s.now s.keep_ms) s.now heard
    let table := q.arp.table.map fun ea => if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then after ea else ea
    have resolved : new.kept = .Resolved := row.resolved
    have rows : s1.neighbours.val = s.neighbours.val.set idx new := row.updated lock
    have now : s1.now = s.now := by rw [frame]
    have keep : s1.keep_ms = s.keep_ms := by rw [frame]
    have addresses : s1.addresses = s.addresses ∧ s1.addresses_len = s.addresses_len := ⟨by rw [frame], by rw [frame]⟩
    have taken : rowEntry new ∈ table := List.mem_map.mpr ⟨rowEntry n, pair, by rw [became]; simp [rowEntry, row.address, new]⟩
    have others : ∀ ea ∈ q.arp.table, ea.1.spa ≠ bytes4 sender → ea ∈ table := fun ea member other =>
      List.mem_map.mpr ⟨ea, member, by simp [other]⟩
    have change : ∀ ea ∈ q.arp.table, (if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then after ea else ea) = ea ∨
        ea = rowEntry n ∧
          (if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then after ea else ea) = rowEntry new := by
      intro ea member
      split
      · rename_i named
        have itself := sole ea member (beq_iff_eq.mp (Bool.and_eq_true_iff.mp named).2)
        exact .inr ⟨itself, by rw [itself, became]⟩
      · exact .inl rfl
    have old_or_new : ∀ entry ∈ table, entry ∈ q.arp.table ∨ entry = rowEntry new := by
      intro entry found
      obtain ⟨ea, member, rfl⟩ := List.mem_map.mp found
      rcases change ea member with same | ⟨_, same⟩
      · exact .inl (same.symm ▸ member)
      · exact .inr same
    exact
      (LinkStateFrame.inv_frame inv [.neighbours, .neighbourHint] [.arpTable]
        (by frame_same [frame, now, addresses.2, addresses.1, rows, keep])
        (by frame_same [inv.clock_eq])
        (by
          state_frame_rest
          case noticePlaces =>
            exact inv.notice_places.same (tablePlaces_eq.mpr ⟨by rw [rows, List.length_set], by rw [frame], by rw [frame]⟩) (by rw [frame])
          case nbNodup =>
            exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                rw [rows, List.length_set] at hi hj
                rw [rows] at hm1 hm2
                have hg : ∀ k (hk : k < s.neighbours.val.length) m, (s.neighbours.val.set idx new)[k]? = some m →
                    ∃ m0, s.neighbours.val[k]? = some m0 ∧ m.kept = m0.kept ∧ m.address = m0.address := by
                  intro k hk m hm
                  by_cases hki : k = idx
                  · subst hki; rw [List.getElem?_set_self hk] at hm; cases hm; exact ⟨n, row.read, rfl, rfl⟩
                  · rw [List.getElem?_set_ne (Ne.symm hki)] at hm; exact ⟨m, hm, rfl, rfl⟩
                obtain ⟨m1', hm1', hk1, ha1⟩ := hg i hi m1 hm1
                obtain ⟨m2', hm2', hk2, ha2⟩ := hg j hj m2 hm2
                rw [ha1, ha2]
                exact inv.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 ▸ hne1) (hk2 ▸ hne2)
          case nbUnfailed =>
            intro m member used
            rw [rows] at member
            rw [now]
            rcases List.mem_or_eq_of_mem_set member with old | rfl
            · exact inv.nb_unfailed m old used
            · exact inv.nb_unfailed n (List.mem_of_getElem? row.read) used
          case nbResolvedInTable =>
            rw [now, keep]
            intro m member resolved live
            rw [rows] at member
            obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
            by_cases here : j = idx
            · subst here
              rw [List.getElem_set_self]
              exact ⟨_, { mem := taken, until_eq := Library.u64_saturating_add_val _ _, times_eq := rfl }⟩
            · rw [List.getElem_set_ne (Ne.symm here)] at resolved live ⊢
              have inside : j < s.neighbours.val.length := List.length_set ▸ inside
              obtain ⟨t, held⟩ := inv.nb_resolved_in_table _ (List.getElem_mem inside) resolved live
              refine ⟨t, { held with mem := others _ held.mem fun same => ?_ }⟩
              exact inv.nb_nodup j idx inside row.inside here _ _ (List.getElem?_eq_getElem inside) row.read
                (by rw [resolved]; nofun) (by rw [row.resolved]; nofun) ((bytes4_inj same).trans row.address.symm)
          case tablePro =>
            intro entry found
            rw [now]
            rcases old_or_new entry found with old | rfl
            · exact inv.table_pro entry old
            · exact ⟨rfl, bytes4_length _, (List.length_map _).trans link.property, le_refl _⟩
          case tableNodup =>
            have same : table.map (fun ea => ea.1.spa) = q.arp.table.map (fun ea => ea.1.spa) := by
              rw [List.map_map]
              refine List.map_congr_left fun ea member => ?_
              rcases change ea member with same | ⟨rfl, same⟩ <;> exact congrArg (·.1.spa) same
            exact same ▸ inv.table_nodup
          case askedBound =>
            exact fun p hp => by
                rw [now]
                rcases inv.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = idx
                  · subst hji
                    have hmj : s.neighbours.val[j] = n := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans row.read)
                    refine ⟨new, ?_, by dsimp [new]; rw [← hmj]; exact hmk, by dsimp [new]; rw [← hmj]; exact hma, a, by dsimp [new]; rw [← hmj]; exact hmask, hpa⟩
                    rw [rows]
                    have hmem' : (s.neighbours.val.set j new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_self] at hmem'
                  · refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                    rw [rows]
                    have hmem' : (s.neighbours.val.set idx new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr h1000
          case nbAskedLe =>
            exact fun m hm a hma => by
                rw [now]; rw [rows] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hma
                  exact inv.nb_asked_le n (List.mem_of_getElem? row.read) a hma
                · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                  exact inv.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
          case nbEmptyCleared =>
            exact fun m hm he => by
                rw [rows] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self, resolved] at he; cases he
                · rw [List.getElem_set_ne (Ne.symm hji)] at he ⊢
                  exact inv.nb_empty_cleared _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he
          case arpDueBound =>
            exact fun hp m hm hmk hmw => by
                rw [rows] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self, resolved] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                  have hb := inv.arp_due_bound (by rw [← addresses.2]; exact hp) _ (List.getElem_mem hj0) hmk hmw
                  have hdue_eq : s1.arp_due = s.arp_due := by rw [frame]
                  rw [hdue_eq]; exact hb
          case nbWantUnicast =>
            exact fun m hm hmk hmw => by
                rw [rows] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self, resolved] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  exact inv.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
          case nbArpUnresolvedWanted =>
            exact fun row member unresolved => by
                rw [rows] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_unresolved_wanted row old unresolved
                · change isPending n.kept at unresolved
                  rw [row.resolved] at unresolved
                  cases unresolved
          case nbTold =>
            rw [rows]
            exact inv.nb_told.set fun pending => by
              change isPending n.kept at pending
              rw [row.resolved] at pending
              cases pending
          case nbArpAttempts =>
            exact fun row member unresolved => by
                rw [rows] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_attempts row old unresolved
                · change isPending n.kept at unresolved
                  rw [row.resolved] at unresolved
                  cases unresolved
          case nbArpCounted =>
            rw [rows]
            exact inv.nb_arp_counted.set row.read fun is => by rw [row.resolved] at is; cases is
          case nbHoldEnds =>
            rw [now, show s1.unreachable_ms = s.unreachable_ms by rw [frame], rows]
            exact HoldEnds.set inv.nb_hold_ends row.read rfl fun pending => by
              change isPending n.kept at pending
              rw [row.resolved] at pending
              cases pending
          case nbArpWaiting =>
            intro m member pending counted entry found same
            rw [rows] at member
            rcases List.mem_or_eq_of_mem_set member with old | rfl
            · obtain ⟨previous, there, spa⟩ : ∃ previous ∈ q.arp.table, previous.1.spa = entry.1.spa := by
                rcases old_or_new entry found with old | rfl
                · exact ⟨entry, old, rfl⟩
                · exact ⟨_, pair, rfl⟩
              have early := fresh previous there
              have late := inv.nb_arp_waiting m old pending counted previous there (spa.trans same)
              rw [inv.clock_eq, inv.station_timeout] at early
              omega
            · change isPending n.kept at pending
              rw [row.resolved] at pending
              cases pending
          case nbArpCooldown =>
            intro address expiry live
            rw [now] at live
            rw [rows]
            exact inv.arp_cooldown_set (replacement := new) row.read rfl address expiry live
          case nbUsedBound =>
            have hused_eq : s1.neighbours_used = s.neighbours_used := by rw [frame]
            rw [hused_eq, rows, List.length_set]
            refine ⟨inv.nb_used_bound.1, fun j hj_ge hj8 m hm => ?_⟩
            by_cases hji : j = idx
            · subst hji
              have h0 := inv.nb_used_bound.2 j hj_ge row.inside n row.read
              rw [row.resolved] at h0
              cases h0.1
            · rw [List.getElem?_set_ne (Ne.symm hji)] at hm
              exact inv.nb_used_bound.2 j hj_ge hj8 m hm
          case nbHintValid =>
            intro _
            have hused_eq : s1.neighbours_used = s.neighbours_used := by rw [frame]
            obtain ⟨hat_eq, haddr_eq, hlink_eq, hunt_eq⟩ := row.hint_updated lock
            have hidx_lt_u : idx < s.neighbours_used.val := by
              by_contra hge
              have h0 := inv.nb_used_bound.2 idx (by omega) row.inside n row.read
              rw [row.resolved] at h0
              cases h0.1
            exact ⟨by rw [hused_eq, hat_eq]; exact hidx_lt_u, new, by rw [rows, hat_eq, List.getElem?_set_self row.inside],
              resolved, row.address.trans haddr_eq.symm, hlink_eq.symm, hunt_eq.symm⟩))

/-- A pair entered now ends the count of the requests for its address: no row is an open lookup of an address that has a pair
in date. -/
theorem record_arp_learning {c : _root_.Link.Calls.Config}
    {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (previous : _root_.Link.Station.State)
    (sender : _root_.Link.Bytes) (t : Nat) (atNow : t = s.now.val)
    (same : previous.unanswered = q.arp.unanswered) :
    StateInv c s { q with arp := { q.arp with
      unanswered := previous.unansweredAfter sender t q.arp.table } } := by
  -- a row that is an open lookup, for another address, keeps its requests
  have kept (hop : _root_.Link.Bytes) (learns : hop = sender → previous.learns sender t q.arp.table = false) :
      ofHop (previous.unansweredAfter sender t q.arp.table) hop = ofHop q.arp.unanswered hop := by
    unfold _root_.Link.Station.State.unansweredAfter
    split
    · rename_i learned
      rw [same]
      exact ofHop_filter _ fun e _ named => bne_iff_ne.mpr fun is => by
        rw [learns (named.symm.trans is)] at learned
        cases learned
    · rw [same]
  refine LinkStateFrame.inv_frame inv [] [.arpUnanswered]
    (by frame_same) (by frame_same) ?_
  state_frame_rest
  case nbArpAttempts =>
    intro row member unresolved
    refine (inv.nb_arp_attempts row member unresolved).imp_right fun history counted => ?_
    refine (history counted).imp_right fun history => history.congr (kept _ fun named => ?_) rfl
    refine List.any_eq_false.mpr fun entry found read => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at read
    have expired := inv.nb_arp_waiting row member unresolved counted entry found (read.2.1.trans named.symm)
    have keep : 0 < s.keep_ms.val := by rw [inv.keep_ms_eq, LinkEffect.keep_ms_eq]; decide
    omega
  case nbArpCounted =>
    refine inv.nb_arp_counted.kept fun address => ?_
    by_cases learned : bytes4 address = sender ∧ previous.learns sender t q.arp.table = true
    · refine .inl (arpAttempts_nil fun e member named => ?_)
      rw [_root_.Link.Station.State.unansweredAfter, ite_eq_left learned.2] at member
      exact bne_iff_ne.mp (List.mem_filter.mp member).2 (named.trans learned.1)
    · refine .inr ⟨arpAttempts_congr (kept _ fun named => ?_) rfl, fun row member _ _ => ⟨row, member, rfl, rfl, rfl, rfl⟩⟩
      exact Bool.eq_false_iff.mpr fun learns => learned ⟨named, learns⟩

end LinkLayerArp
