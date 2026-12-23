import LinkLayer.Lemmas.Arp.Learned
import LinkLayer.Lemmas.Arp.Lookup
import LinkLayer.Top.Learned

/-! # A link with a coherent ARP table takes a taught pair as `LinkLearn.Learned` says -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLearn

variable {s out : ArrayLink} {t : U64} {address : U32} {mac : Std.Array U8 6#usize}

private theorem group_iff : Link.arp_group4 Mem s address = ok true ↔ Group s address := by
  rw [neighbour_group_iff]
  have limited : address = core.num.U32.MAX ↔ address.val = 2 ^ 32 - 1 := by
    constructor
    · rintro rfl; rfl
    · exact fun eq => UScalar.eq_of_val_eq eq
  have directed : (address &&& 3#u32) = 3#u32 ↔ address.val % 4 = 3 := by
    have low : (address &&& 3#u32).val = address.val % 4 := by
      rw [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod address.val 2
    rw [← low]
    exact ⟨fun eq => by rw [eq]; rfl, fun eq => UScalar.eq_of_val_eq (by rw [eq]; rfl)⟩
  rw [limited, directed, Group]

private theorem not_group (ordinary : Link.arp_group4 Mem s address = ok false) : ¬ Group s address := by
  intro group
  rw [group_iff.mpr group] at ordinary
  exact absurd (Result.ok_injective ordinary) (by decide)

private theorem spaced_iff {n : Neighbour} : spacedNow n.asked t = true ↔ Spaced n t := by
  unfold spacedNow Spaced
  cases n.asked <;> simp

/-- The rows `place_for` calls unused or free are the ones `Free` names. -/
private theorem free_iff {n : Neighbour} :
    (n.kept = .Empty ∧ n.until = 0#u64 ∨ ArpSlotReusable n t) ↔ Free n t := by
  have zero : n.until = 0#u64 ↔ n.until.val = 0 :=
    ⟨fun eq => by rw [eq]; rfl, fun eq => UScalar.eq_of_val_eq (by rw [eq]; rfl)⟩
  have second : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  unfold ArpSlotReusable Free Spaced
  rw [zero, second]
  cases n.kept <;> cases n.asked <;> simp <;> omega

/-- A row that gives way to a peer's pair, and is not free, is live. -/
private theorem givesWay_peer {n : Neighbour} (gives : givesWay n .Peer t = true) : GivesWay n t := by
  obtain ⟨resolved, made, spaced⟩ := givesWay_true gives
  by_cases live : t.val < n.until.val
  · exact .inr ⟨⟨resolved, live⟩, spaced_iff.mp spaced, made⟩
  · exact .inl (.inr ⟨spaced_iff.mp spaced, Nat.not_lt.mp live, .inr resolved⟩)

private theorem peer_givesWay {n : Neighbour} (gives : GivesWay n t) :
    Free n t ∨ givesWay n .Peer t = true := by
  rcases gives with free | ⟨live, spaced, made⟩
  · exact .inl free
  · exact .inr (by simp [givesWay, live.1, made, sameOrigin, spaced_iff.mpr spaced])

/-- The lock of `Link::learn`: another address, and less than a second since the last update. -/
private theorem locks_iff {n : Neighbour} : learnLocks .No n mac t = true ↔
    n.link ≠ mac ∧ t.val < min (n.updated.val + 1000) U64.max := by
  have second : LOCK_MS.val = 1000 := by simp [LOCK_MS]
  have until_ : (core.num.U64.saturating_add n.updated LOCK_MS).val =
      min (n.updated.val + 1000) U64.max := by
    rw [core.num.U64.saturating_add_val_eq, second, Nat.min_comm]
    simp [U64.max, U64.numBits, UScalarTy.numBits]
  have same : n.link.val = mac.val ↔ n.link = mac :=
    ⟨fun eq => Std.Array.ext _ _ eq, fun eq => by rw [eq]⟩
  unfold learnLocks
  simp only [Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, UScalar.lt_equiv, until_,
    same]

/-- Every outcome of `Link::learn` is one `Table` names. -/
private theorem table_of_learned (learned : NeighbourLearned s t address mac out) :
    Table s t address mac (rows out) := by
  cases learned with
  | group group => exact .group (group_iff.mp group)
  | locked ordinary at_ resolved named live locks =>
    obtain ⟨other, recent⟩ := locks_iff.mp locks
    exact .locked (not_group ordinary) at_ named ⟨resolved, live⟩ other recent
  | merged ordinary at_ resolved named live unlocked written =>
    rw [rows, written.rows]
    refine .merged (not_group ordinary) at_ named ⟨resolved, live⟩ ?_
    by_contra both
    obtain ⟨other, recent⟩ := not_or.mp both
    rw [locks_iff.mpr ⟨other, Nat.not_le.mp recent⟩] at unlocked
    cases unlocked
  | renewed ordinary at_ kept named stale written =>
    rw [rows, written.rows]
    exact .renewed (not_group ordinary) at_ named kept stale
  | full ordinary unknown noPlace =>
    obtain ⟨given, place⟩ := place_for_spec s t .Peer
    obtain rfl : given = 8#usize := Result.ok_injective (place.run.symm.trans noPlace)
    refine .full (not_group ordinary) unknown fun n held gives => ?_
    obtain ⟨notFresh, notReusable, notPeer, -⟩ := place.none rfl n held
    rcases peer_givesWay gives with free | peer
    · rcases free_iff.mpr free with fresh | reusable
      · exact notFresh fresh
      · exact notReusable reusable
    · rw [notPeer] at peer
      cases peer
  | @added i _ ordinary unknown chosen written =>
    obtain ⟨given, place⟩ := place_for_spec s t .Peer
    obtain rfl : given = i := Result.ok_injective (place.run.symm.trans chosen)
    rw [rows, written.rows]
    obtain ⟨n, at_, -⟩ := place.found written.place
    refine .added (not_group ordinary) unknown at_ ?_ ?_
    · rcases place.first rfl written.place n at_ with free | ⟨gives, -⟩
      · exact .inl (free_iff.mp free)
      · exact givesWay_peer gives
    · rcases place.first rfl written.place n at_ with free | ⟨-, others⟩
      · exact .inl (free_iff.mp free)
      · have noneFree : ∀ m ∈ rows s, ¬ Free m t := fun m held free => by
          obtain ⟨notFresh, notReusable, -⟩ := others m held
          rcases free_iff.mpr free with fresh | reusable
          · exact notFresh fresh
          · exact notReusable reusable
        refine .inr ⟨noneFree, fun m held gives => ?_⟩
        rcases peer_givesWay gives with free | peer
        · exact absurd free (noneFree m held)
        · exact (others m held).2.2 peer

/-- Where the used prefix and the hint agree with the rows and no address has two rows, `Link::learn` returns and does
what `Learned` says, at every clock. -/
theorem learned_of_table (table : LinkCoherent s ∧ Distinct s) (t : U64) (address : U32)
    (mac : Std.Array U8 6#usize) :
    ∃ merged s', Link.learn Mem s address mac t .Yes .No = ok (merged, s') ∧ Learned s t address mac s' := by
  obtain ⟨merged, s', ran⟩ := neighbour_learn_returns table t address mac
  have learned := neighbourLearned_of_run table ran
  exact ⟨merged, s', ran, table_of_learned learned,
    fun other => lookup_table (learn_table table ran) other t, learned.frame⟩

end LinkLearn
