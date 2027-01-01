import LinkLayer.Lemmas.Arp.Group
import LinkLayer.Lemmas.Arp.Learned
import LinkLayer.Lemmas.Arp.Words

/-! # A link with a coherent ARP table takes a taught pair as `LinkLearn.Learned` says -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLearn

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s out : lm.State} {t : U64} {address : U32} {mac : Std.Array U8 6#usize}

/-- A row that gives way to a peer's pair, and is not free, is live. -/
private theorem givesWay_peer {n : Neighbour} (gives : givesWay n .Peer t = true) : GivesWay n t := by
  obtain ⟨resolved, made, spaced⟩ := givesWay_true gives
  by_cases live : t.val < n.until.val
  · exact .inr ⟨⟨resolved, live⟩, spaced_iff.mp spaced, made⟩
  · exact .inl (.inr ⟨spaced_iff.mp spaced, Nat.not_lt.mp live, resolved⟩)

private theorem peer_givesWay {n : Neighbour} (gives : GivesWay n t) :
    Free n t ∨ givesWay n .Peer t = true := by
  rcases gives with free | ⟨live, spaced, made⟩
  · exact .inl free
  · exact .inr (by simp [givesWay, live.1, made, sameOrigin, spaced_iff.mpr spaced])

private theorem unasked_iff {n : Neighbour} : MayForget n t ↔ Unasked n t := and_congr_right fun _ => spaced_iff

/-- The lock of `Link::merge`: another address, and less than a second since the last change. -/
private theorem locks_iff {n : Neighbour} : mergeLocks .Told n mac t = true ↔
    n.link ≠ mac ∧ t.val < min (n.changed.val + 1000) U64.max := by
  have second : LOCK_MS.val = 1000 := by simp [LOCK_MS]
  have until_ : (core.num.U64.saturating_add n.changed LOCK_MS).val =
      min (n.changed.val + 1000) U64.max := by
    rw [core.num.U64.saturating_add_val_eq, second, Nat.min_comm]
    simp [U64.max, U64.numBits, UScalarTy.numBits]
  have same : n.link.val = mac.val ↔ n.link = mac :=
    ⟨fun eq => Std.Array.ext _ _ eq, fun eq => by rw [eq]⟩
  unfold mergeLocks
  simp only [claimsAddress, Bool.not_false, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    UScalar.lt_equiv, until_, same]

/-- Every outcome of `Link::merge` is one `Table` names. -/
private theorem table_of_learned (learned : NeighbourLearned s t address mac out) :
    Table s t address mac (rows out) := by
  cases learned with
  | group group => exact .group (group_iff.mp group)
  | locked ordinary at_ resolved named live locks =>
    obtain ⟨other, recent⟩ := locks_iff.mp locks
    exact .locked (not_group ordinary) at_ named ⟨resolved, live⟩ other recent
  | merged ordinary at_ resolved named live unlocked written =>
    change Table _ _ _ _ out.neighbours.val
    rw [written.rows]
    refine .merged (not_group ordinary) at_ named ⟨resolved, live⟩ ?_
    by_contra both
    obtain ⟨other, recent⟩ := not_or.mp both
    rw [locks_iff.mpr ⟨other, Nat.not_le.mp recent⟩] at unlocked
    cases unlocked
  | renewed ordinary forgotten at_ kept named stale written =>
    rw [forgotten.read] at at_
    obtain ⟨n, there, rfl⟩ := Option.map_eq_some_iff.mp at_
    change Table _ _ _ _ out.neighbours.val
    rw [written.rows, forgotten.rows]
    exact .renewed (not_group ordinary) there named kept stale
  | full ordinary unknown forgotten noPlace =>
    obtain ⟨given, place⟩ := place_to_teach_spec out t
    obtain rfl : given = s.neighbours.to_slice.len := Result.ok_injective (place.run.symm.trans noPlace)
    change Table _ _ _ _ out.neighbours.val
    rw [forgotten.rows]
    refine .full (not_group ordinary) unknown fun n held => ?_
    obtain ⟨notUnused, notWaiting, notPeer⟩ := place.none ((nb_slice_len _).trans forgotten.size.symm) (unfailed address n)
      (by rw [forgotten.rows]; exact List.mem_map_of_mem held)
    refine ⟨fun gives => ?_, fun waits => notWaiting (unasked_iff.mpr waits)⟩
    rcases peer_givesWay gives with free | peer
    · exact notUnused (free_iff.mpr free)
    · exact Bool.false_ne_true (notPeer.symm.trans peer)
  | @added i row l₁ _ ordinary unknown forgotten there chosen written =>
    obtain ⟨given, place⟩ := place_to_teach_spec l₁ t
    obtain rfl : given = i := Result.ok_injective (place.run.symm.trans chosen)
    obtain ⟨_, at_, goes⟩ := place.found (by simpa [written.rows] using written.place)
    obtain rfl := Option.some.inj (there.symm.trans at_)
    rw [forgotten.read] at at_
    obtain ⟨n, was, rfl⟩ := Option.map_eq_some_iff.mp at_
    change Table _ _ _ _ out.neighbours.val
    rw [written.rows, forgotten.rows]
    have inside {m : Neighbour} (held : m ∈ rows s) : unfailed address m ∈ l₁.neighbours.val := by
      rw [forgotten.rows]
      exact List.mem_map_of_mem held
    refine .added (not_group ordinary) unknown was (goes.imp free_iff.mp fun ⟨noneFree, others⟩ => ?_)
    have noneFree : ∀ m ∈ rows s, ¬ Free m t := fun m held free => noneFree _ (inside held) (free_iff.mpr free)
    refine ⟨noneFree, others.imp unasked_iff.mp fun ⟨gives, least⟩ => ⟨givesWay_peer gives, fun m held => ?_⟩⟩
    refine ⟨fun waits => (least _ (inside held)).1 (unasked_iff.mpr waits), fun mGives => ?_⟩
    rcases peer_givesWay mGives with free | peer
    · exact absurd free (noneFree m held)
    · exact (least _ (inside held)).2 peer

/-- Where the used prefix and the hint agree with the rows and no address has two rows, `Link::merge` returns and does
what `Learned` says, at every clock. -/
theorem learned_of_table (table : LinkCoherent s ∧ Distinct s) (t : U64) (address : U32)
    (mac : Std.Array U8 6#usize) :
    ∃ merged s', Link.merge lm.mem s address mac t .Yes .Told = ok (merged, s') ∧ Learned s t address mac s' := by
  obtain ⟨merged, s', ran⟩ := neighbour_learn_returns table t address mac
  have learned := neighbourLearned_of_run table ran
  exact ⟨merged, s', ran, table_of_learned learned,
    fun other => lookup_table (merge_table table ran) other t, learned.frame, learned.sooner⟩

end LinkLearn
