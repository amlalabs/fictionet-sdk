import LinkLayer.Top.Form.Station
import LinkLayer.Lemmas.Arp.Insert
import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Step.Arp.Learned

/-! # The rule's ARP table after the public neighbour call -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- The invariant reads of the table only which pairs it has. -/
private theorem retable {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (table : List (_root_.Link.Arp.Entry × Nat))
    (nodup : (table.map fun entry => entry.1.spa).Nodup) (known : ∀ entry ∈ table, entry ∈ q.arp.table)
    (live : ∀ row ∈ s.neighbours.val, row.kept = .Resolved → s.now.val < row.until.val →
      ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address → entry ∈ table) :
    StateInv c s { q with arp := { q.arp with table } } := by
  refine LinkStateFrame.inv_frame inv [] [.arpTable] (by frame_same) (by frame_same) ?_
  state_frame_rest
  case nbResolvedInTable =>
    intro row member resolved lives
    obtain ⟨t, held⟩ := inv.nb_resolved_in_table row member resolved lives
    exact ⟨t, { held with mem := live row member resolved lives _ held.mem rfl }⟩
  case tablePro => exact fun entry member => inv.table_pro entry (known entry member)
  case tableNodup => exact nodup
  case nbArpWaiting =>
    intro row member unresolved
    have old := inv.nb_arp_waiting row member unresolved
    exact ⟨old.1, fun counted entry found => old.2 counted entry (known entry found)⟩

private theorem spa_sublist {table : List (_root_.Link.Arp.Entry × Nat)} (p : _root_.Link.Arp.Entry × Nat → Bool)
    (nodup : (table.map fun entry => entry.1.spa).Nodup) :
    ((table.filter p).map fun entry => entry.1.spa).Nodup :=
  nodup.sublist (List.filter_sublist.map _)

/-- `learn` in the form of the public call at the Link's own clock does what `Learned` says. It changes nothing, or
the rule's table has the pair taught and the invariant holds. -/
theorem stateInv_learn_neighbour4 {c : _root_.Link.Calls.Config} {s out : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (fresh : ∀ entry ∈ q.arp.table, q.arp.clock < entry.2 + c.station.timeout)
    {address : U32} {mac : Std.Array U8 6#usize} {merged : Bool}
    (ran : Link.learn Mem s address mac s.now .Yes .No = ok (merged, out)) :
    LinkLearn.Learned s s.now address mac out ∧ (out = s ∨ StateInv c out (taughtState q address mac s.now)) := by
  obtain ⟨_, _, returned, learned⟩ :=
    LinkLearn.learned_of_table ⟨LinkCoherent.of_stateInv inv, inv.nb_nodup⟩ s.now address mac
  cases Library.ok_inj (returned.symm.trans ran)
  refine ⟨learned, ?_⟩
  suffices taught : out = s ∨
      StateInv c out { q with
        arp := { q.arp with table := taughtTable q.arp.table address mac s.now }
        failed4 := q.failed4.filter fun row => decide (row.1 ≠ bytes4 address) } from
    taught.imp_right fun taught => by
      simpa [_root_.Link.Station.State.unansweredAfter, _root_.Link.Station.State.learns,
        _root_.Link.Eth.etherTypeIPv4, taughtTable, taughtState, bne,
        beq_eq_decide] using
        record_arp_learning taught { q.arp with table := [] } (bytes4 address) s.now.val
          (inv.clock_eq.symm.trans taught.clock_eq) rfl
  obtain ⟨isGroup, read, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec Mem s s.ipv4_broadcasts.to_slice rfl address)
  cases isGroup with
  | true =>
    have group := (learn_effect Mem s address mac s.now .Yes .No false s).mpr (.group read)
    exact .inl (Library.ok_pair_inj (ran.symm.trans group)).2
  | false =>
  by_cases held : ∀ n ∈ s.neighbours.val, n.address = address → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)
  · have dropped : StateInv c s { q with arp := { q.arp with
        table := q.arp.table.filter fun entry => decide (entry.1.spa ≠ bytes4 address) } } := by
      refine retable inv _ (spa_sublist _ inv.table_nodup) (fun entry member => (List.mem_filter.mp member).1) ?_
      intro row member resolved lives entry found same
      refine List.mem_filter.mpr ⟨found, decide_eq_true fun named => ?_⟩
      exact held row member (bytes4_inj (same.symm.trans named)) ⟨resolved, lives⟩
    obtain ⟨next, learned, _, kept⟩ := insert_keeps_stateInv dropped address mac read held
      fun entry member => of_decide_eq_true (List.mem_filter.mp member).2
    cases (Library.ok_pair_inj (learned.symm.trans ran)).2
    exact .inr (by simpa [taughtTable, bne, beq_eq_decide] using kept)
  · obtain ⟨row, member, named, resolved, lives⟩ : ∃ n ∈ s.neighbours.val, n.address = address ∧
        n.kept = .Resolved ∧ s.now.val < n.until.val := by
      by_contra none_
      exact held fun n member named both => none_ ⟨n, member, named, both⟩
    -- another address, so that the packet below is not an announcement
    obtain ⟨target, other⟩ : ∃ target : U32, address ≠ target := by
      by_cases zero : address = 0#u32
      · exact ⟨1#u32, by rw [zero]; decide⟩
      · exact ⟨0#u32, zero⟩
    have quiet : arpAnnounced address target = .No := by unfold arpAnnounced; rw [ite_eq_right other]
    obtain ⟨found, next, post⟩ := learn_no_spec s address mac .No read inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
    have yes : Link.learn Mem s address mac s.now .Yes .No = ok (found, next) ∧ found = true := by
      cases found with
      | false => exact absurd ⟨resolved, lives⟩ ((post.merge_false rfl).2 row member named)
      | true =>
        refine ⟨(learn_effect Mem s address mac s.now .Yes .No true next).mpr ?_, rfl⟩
        cases (learn_effect Mem s address mac s.now .No .No true next).mp post.run with
        | merged a b c d e f g h => exact .merged a b c d e f g h
        | locked a b c d e f g => exact .locked a b c d e f g
    obtain ⟨yes, rfl⟩ := yes
    cases (Library.ok_pair_inj (yes.symm.trans ran)).2
    obtain ⟨idx, n, held⟩ := post.merge_true rfl
    cases lock : learnLocks .No n mac s.now with
    | true => exact .inl (held.locked lock)
    | false =>
    right
    let packet : _root_.Link.Arp.Packet := ⟨1, 0x0800, 2, mac.val.map _root_.Link.ofWire, bytes4 address, [], bytes4 target⟩
    have merged := merge_keeps_inv (pkt := packet) inv fresh
      (fun none_ => absurd named (none_ row member resolved lives)) inv.clock_eq rfl rfl rfl (by rw [quiet]; exact post)
    obtain ⟨t, paired⟩ := inv.nb_resolved_in_table n (List.mem_of_getElem? held.read) held.resolved held.live
    have pair := paired.mem
    rw [held.address] at pair
    have overrides : _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val t
        (n.link.val.map _root_.Link.ofWire) packet = true := by
      refine mergeOverrides_of_unlocked (announced := .No) lock paired.updated_eq held.live ?_ rfl
      have announced := arpAnnounced_iff (p := packet) (sender := address) (target := target) rfl rfl
      rw [quiet] at announced
      exact announced.mp
    have sole : ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 address →
        entry = (⟨0x0800, bytes4 address, n.link.val.map _root_.Link.ofWire⟩, t) := fun entry found same =>
      List.inj_on_of_nodup_map inv.table_nodup found pair same
    have moved : ∀ entry ∈ q.arp.table, entry.1.spa ≠ bytes4 address →
        (entry.1.pro == 0x0800 && entry.1.spa == bytes4 address) = false := fun entry _ other => by
      simp [other]
    have taught := retable merged (taughtTable q.arp.table address mac s.now) ?_ ?_ ?_
    · have clock : s.now.val = q.arp.clock := inv.clock_eq.symm
      dsimp only at taught
      rw [clock] at taught
      have nativeClock : out.now = s.now := by rw [post.frame]
      have noFailed : ∀ row ∈ out.neighbours.val, row.kept = .Empty → row.address = address →
          row.until.val ≤ out.now.val := by
        intro current currentMem empty named
        by_contra! active
        have saved := (taught.nb_arp_cooldown address current.until.val active).mpr
          ⟨current, currentMem, empty, named, rfl⟩
        have activeBefore : s.now.val < current.until.val := by rwa [nativeClock] at active
        obtain ⟨prior, priorMem, priorEmpty, priorNamed, priorDate⟩ :=
          (inv.nb_arp_cooldown address current.until.val activeBefore).mp saved
        have expired := inv.no_failed_of_used held.read (by simp [held.resolved])
          prior priorMem priorEmpty (priorNamed.trans held.address.symm)
        omega
      refine LinkStateFrame.inv_frame taught [] [.failed4]
        (by frame_same) (by frame_same) ?_
      state_frame_rest
      case nbArpAttempts =>
        intro row member pending
        obtain ⟨bound, history⟩ := taught.nb_arp_attempts row member pending
        refine ⟨bound, fun positive => ?_⟩
        obtain ⟨wanted, attempt⟩ := history positive
        have different : row.address ≠ address := by
          intro named
          have newEntry : (⟨0x0800, bytes4 address, mac.val.map _root_.Link.ofWire⟩, s.now.val) ∈
              taughtTable q.arp.table address mac s.now :=
            List.mem_append_right _ (List.mem_singleton_self _)
          have past := (taught.nb_arp_waiting row member pending).2 positive _ newEntry (by rw [named])
          have keep : 0 < out.keep_ms.val := by rw [taught.keep_ms_eq, LinkEffect.keep_ms_eq]; decide
          rw [nativeClock] at past
          omega
        exact ⟨wanted, by simpa [bne, beq_eq_decide] using attempt.filter_failed4 address different⟩
      case nbArpWaiting =>
        intro row member pending
        have prior := taught.nb_arp_waiting row member pending
        exact ⟨fun expiry recorded => prior.1 expiry (List.mem_filter.mp recorded).1, prior.2⟩
      case nbArpCooldown =>
        intro host expiry active
        simpa [bne, beq_eq_decide] using taught.arp_cooldown_filter address noFailed host expiry active
    · unfold taughtTable
      rw [List.map_append, List.nodup_append]
      refine ⟨spa_sublist _ inv.table_nodup, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
      obtain ⟨entry, found, rfl⟩ := List.mem_map.mp hx
      cases List.mem_singleton.mp hy
      exact of_decide_eq_true (List.mem_filter.mp found).2 heq
    · intro entry found
      refine List.mem_map.mpr ?_
      rcases List.mem_append.mp found with old | new
      · obtain ⟨there, other⟩ := List.mem_filter.mp old
        exact ⟨entry, there, by rw [moved entry there (of_decide_eq_true other)]; rfl⟩
      · cases List.mem_singleton.mp new
        exact ⟨_, pair, by simp [overrides, packet]⟩
    · intro m _ _ _ entry found _
      obtain ⟨old, there, rfl⟩ := List.mem_map.mp found
      by_cases same : old.1.spa = bytes4 address
      · rw [sole old there same]
        exact List.mem_append_right _ (by simp [overrides, packet])
      · rw [moved old there same]
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨there, decide_eq_true same⟩)

#print axioms stateInv_learn_neighbour4

end LinkLayerForm
