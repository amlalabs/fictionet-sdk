import LinkLayer.Top.Form.Station
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Arp.Insert
import LinkLayer.Lemmas.Arp.MergeInv
import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Step.Arp.Learned

/-! # The rule's ARP table after the public neighbour call -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- What `learn` needs of the native rows, which hold no clock. -/
theorem _root_.LinkLayerState.StateInv.arp_ready {c : _root_.Link.Calls.Config} {s x : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c x q) (rows : x.neighbours = s.neighbours) (used : x.neighbours_used = s.neighbours_used)
    (hint : x.neighbour_hint = s.neighbour_hint) : LinkCoherent s ∧ Distinct s := by
  have ready := LinkCoherent.of_stateInv inv
  cases s; cases x; cases rows; cases used; cases hint
  exact ⟨⟨ready.used_le, ready.tail_empty, ready.hint_valid⟩, inv.nb_nodup⟩

/-- `learn` in the form of the public call at the Link's own clock does what `Learned` says. It changes nothing, or
the rule's table has the pair taught and the invariant holds. The rule must have given up the pair of `address` if the
link has: it would go on with that pair's times. -/
theorem stateInv_learn_neighbour4 {c : _root_.Link.Calls.Config} {s out : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (fresh : ∀ entry ∈ q.arp.table, q.arp.clock < entry.2.merged + c.station.timeout)
    {address : U32} {mac : Std.Array U8 6#usize} {merged : Bool}
    (paired : ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 address → ArpEntryHasRow s entry)
    (ran : Link.merge lm.mem s address mac s.now .Yes .Told = ok (merged, out)) :
    LinkLearn.Learned s s.now address mac out ∧ (out = s ∨ StateInv c out (taughtState q address mac s.now)) := by
  obtain ⟨_, _, returned, learned⟩ := LinkLearn.learned_of_table (inv.arp_ready rfl rfl rfl) s.now address mac
  cases Library.ok_inj (returned.symm.trans ran)
  refine ⟨learned, ?_⟩
  obtain ⟨isGroup, read, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec lm.mem s s.ipv4_broadcasts.to_slice rfl address)
  cases isGroup with
  | true =>
    have group := (merge_effect lm.mem s address mac s.now .Yes .Told false s).mpr (.group read)
    exact .inl (Library.ok_pair_inj (ran.symm.trans group)).2
  | false =>
  right
  let pair := _root_.Link.Calls.entryOf address mac
  have unpaired (none_ : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ address) :
      ∀ entry ∈ q.arp.table, entry.1.spa ≠ bytes4 address := by
    intro entry member named
    obtain ⟨row, inside, resolved, live, same⟩ := paired entry member named
    exact none_ row inside resolved live (bytes4_inj (same.trans named))
  by_cases held : ∀ n ∈ s.neighbours.val, n.address = address → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)
  · have none_ := unpaired fun n member resolved live named => held n member named ⟨resolved, live⟩
    obtain ⟨next, learned, _, kept, _⟩ :=
      insert_keeps_stateInv inv address mac (insert := .Yes) nofun .Told read held none_
    cases (Library.ok_pair_inj (learned.symm.trans ran)).2
    have added : _root_.Link.Arp.learned s.now.val q.arp.table pair =
        q.arp.table ++ [(pair, ⟨s.now.val, s.now.val, true⟩)] :=
      ite_eq_right fun ⟨entry, member, same⟩ => none_ entry member same.2
    rw [taughtState, added]
    simp only [bne, beq_eq_decide, ne_eq, decide_not] at kept ⊢
    exact kept
  · obtain ⟨row, member, named, resolved, lives⟩ : ∃ n ∈ s.neighbours.val, n.address = address ∧
        n.kept = .Resolved ∧ s.now.val < n.until.val := by
      by_contra none_
      exact held fun n member named both => none_ ⟨n, member, named, both⟩
    obtain ⟨found, next, post⟩ := merge_no_spec s address mac .Told read inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
    have yes : Link.merge lm.mem s address mac s.now .Yes .Told = ok (found, next) ∧ found = true := by
      cases found with
      | false => exact absurd ⟨resolved, lives⟩ ((post.merge_false rfl).2 row member named)
      | true =>
        refine ⟨(merge_effect lm.mem s address mac s.now .Yes .Told true next).mpr ?_, rfl⟩
        cases (merge_effect lm.mem s address mac s.now .No .Told true next).mp post.run with
        | merged a b c d e f g h i j => exact .merged a b c d e f g h i j
        | locked a b c d e f g => exact .locked a b c d e f g
    obtain ⟨yes, rfl⟩ := yes
    cases (Library.ok_pair_inj (yes.symm.trans ran)).2
    let after (entry : _root_.Link.Arp.Entry × _root_.Link.Arp.Times) :=
      (pair, entry.2.merge s.now.val (entry.1.sha != pair.sha) true)
    have merged := merge_keeps_inv inv fresh unpaired (after := after)
      (fun m _ same _ _ => by
        subst same
        rw [mergedInto, told_unlocked]
        exact (heldRow_entry m mac _ s.now .Told).symm) post
    obtain ⟨_, old⟩ := inv.nb_resolved_in_table row member resolved lives
    have replaced : _root_.Link.Arp.learned s.now.val q.arp.table pair = q.arp.table.map fun entry =>
        if entry.1.pro == 0x0800 && entry.1.spa == bytes4 address then after entry else entry := by
      rw [_root_.Link.Arp.learned, ite_eq_left ⟨_, old.mem, rfl, congrArg bytes4 named⟩]
      refine List.map_congr_left fun entry _ => ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      rfl
    rw [← replaced] at merged
    have now : out.now = s.now := by rw [post.frame]
    have counted := record_arp_learning merged { q.arp with table := [] } (bytes4 address) s.now.val
      (congrArg UScalar.val now.symm) rfl
    have learns : _root_.Link.Station.State.learns { q.arp with table := [] } (bytes4 address) s.now.val
        (_root_.Link.Arp.learned s.now.val q.arp.table pair) = true := by
      rw [replaced]
      refine List.any_eq_true.mpr ⟨_, List.mem_map_of_mem old.mem, ?_⟩
      simp [named, after, pair, merge_merged, _root_.Link.Calls.entryOf]
      rfl
    rw [_root_.Link.Station.State.unansweredAfter, ite_eq_left learns] at counted
    have ended := counted.hold_ended address
      (fun other found same => by
        obtain ⟨before, there, kept⟩ := post.failures_kept other found
        rw [now, ← kept]
        exact inv.no_failed_of_used member (by rw [resolved]; nofun) there
          ((congrArg (·.address) kept).trans (same.trans named.symm)))
      fun e member => bne_iff_ne.mp (List.mem_filter.mp member).2
    rw [← inv.clock_eq] at ended
    simpa [taughtState, bne, beq_eq_decide, inv.clock_eq] using ended

#print axioms stateInv_learn_neighbour4

end LinkLayerForm
