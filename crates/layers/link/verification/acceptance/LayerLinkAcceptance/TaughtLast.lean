import LayerLinkAcceptance.TaughtFull

/-! # A link that `TaughtRule` refuses at the last number of the clock

`unread` is the link that ships, but it merges a pair at the number it is given. At the last one no pair is in date, so
there it replaces a pair updated a millisecond ago. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open Link.Calls LinkLayerState

set_option autoImplicit false

namespace LinkTaught

/-- The last time of the clock. -/
def lastTime : U64 := 18446744073709551614#u64

/-- The number after it, which stands for no time. -/
def noTime : U64 := 18446744073709551615#u64

/-- The link that ships, but for the time its call runs at. -/
def unread : Learn := Link.merge LinkMemory.owned.mem

/-- A new link that was taught one pair, at the last time of the clock. -/
theorem taught_last : ∃ s, Filled s [held neighbour lastTime .Peer] 7 := by
  obtain ⟨s, made, start⟩ := LinkLayerAcceptance.started
  have new : Filled s [] 8 :=
    ⟨.new made, by rw [start.now]; rfl, start.keep_ms, by rw [start.neighbours]; exact .refl _, nofun⟩
  exact new.teach neighbour lastTime (by simp [lastTime, U64.max_eq]) (one _ (by decide)) nofun

private theorem kept_past (t : U64) : (core.num.U64.saturating_add t KEEP_MS).val = min (t.val + 60000) U64.max := by
  rw [Library.u64_saturating_add_val, LinkEffect.keep_ms_eq]
  exact Nat.min_comm _ _

private theorem none_live (n : Neighbour) : ¬ LinkLearn.Live n noTime := fun live =>
  absurd live.2 (by have := n.until.hBounds; simp only [noTime]; scalar_tac)

/-- Taught another hardware address at the last number, `unread` holds it. -/
private theorem unread_replaces {s s' : LinkMemory.owned.State} (filled : Filled s [held neighbour lastTime .Peer] 7)
    {merged : Bool} (ran : unread s neighbour otherMac noTime .Yes .Told = ok (merged, s')) :
    (entryOf neighbour otherMac, ⟨noTime.val, noTime.val, true⟩) ∈ tableAt s' lastTime.val := by
  obtain ⟨_, _, again, learned⟩ :=
    LinkLearn.learned_of_table filled.reached.called.choose_spec.ready.2.1 noTime neighbour otherMac
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (again.symm.trans ran)
  have mine : held neighbour lastTime .Peer ∈ LinkLearn.rows s := filled.rows.mem_iff.mpr (by simp)
  have table := learned.table
  generalize rows : LinkLearn.rows _ = after at table
  cases table with
  | group group => exact absurd group (one s (by decide))
  | locked _ _ _ live | merged _ _ _ live => exact absurd live (none_live _)
  | full _ new _ | added _ new _ _ => exact absurd rfl (new _ mine nofun)
  | renewed _ at_ =>
    refine List.mem_filterMap.mpr ⟨_, (congrArg (_ ∈ ·) rows).mpr
      (List.mem_set (by simpa using (List.getElem?_eq_some_iff.mp at_).1) _), ?_⟩
    simp [pairAt, timesOf, LinkLearn.taught, filled.keep_ms, kept_past, lastTime, noTime, U64.max_eq]

theorem unread_refuted : ¬ TaughtRule unread := by
  intro rule
  obtain ⟨s, filled⟩ := taught_last
  obtain ⟨merged, s', ran, taught⟩ := rule s noTime neighbour otherMac filled.reached
    (by rw [filled.now]; exact Nat.zero_le _)
  have last : Machines.callNow noTime = lastTime := by simp [Machines.callNow, noTime, lastTime, U64.max_eq]
  rw [last] at taught
  have mine : held neighbour lastTime .Peer ∈ LinkMemory.rows s := filled.rows.mem_iff.mpr (by simp)
  have before : tableAt s lastTime.val = [pair neighbour lastTime.val] := by
    refine List.perm_singleton.mp ((filled.rows.filterMap _).trans ?_)
    rw [List.singleton_append, List.filterMap_cons, unused_rows]
    simp [pairAt, timesOf, held, pair, kept_past, lastTime, U64.max_eq]
  have after := ((taught.station (one s (by decide))).1 ⟨_, mine, .inl ⟨nofun, rfl⟩⟩ _).mp (unread_replaces filled ran)
  rw [before, show LOCK_MS.val = 1000 by simp [LOCK_MS]] at after
  exact absurd after (by decide)

end LinkTaught

#print axioms LinkTaught.unread_refuted
