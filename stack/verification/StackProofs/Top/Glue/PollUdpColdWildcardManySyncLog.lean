import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeState
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue

/-! # The wildcard events of one `InterfaceOf.sync_sockets_slow`

The events are computed from what the native run did: the report it owed for a
wildcard, the entries it dropped, and its source check of those left. Positions
are indices in the row's native FIFO before the sync and after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- How many of `drops` left row `i`. -/
def coldWildcardGone (drops : List ColdWildcardManyDrop) (i : Usize) : Nat :=
  (coldWildcardDropsAt drops i).length

/-- A wildcard's local refusal that was owed before the sync, with the report
the first drain gave for it. -/
def coldWildcardOwedEvents {UM U P Rows Addr : Type} (u : Udp UM U P Rows Addr)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    List ColdWildcardEvent :=
  match refusal with
  | none => []
  | some (occ, why) => (coldWildcardOwed u refusal).map fun r => .drainUnsentRefusal occ why r.1

/-- One event for each wildcard in `drops`, in native order. Its index before the
sync is the number of entries that left its row earlier. -/
def coldWildcardDropEvents (live : UdpLiveCfg) (earlier : List ColdWildcardManyDrop) :
    List ColdWildcardManyDrop → List ColdWildcardEvent
  | [] => []
  | d :: rest =>
    (d.occ.map fun occ =>
      ColdWildcardEvent.syncDropUnfit occ (coldWildcardGone earlier d.slot) live).toList ++
      coldWildcardDropEvents live (earlier ++ [d]) rest

/-- The source check of a wildcard that was at `t` and is now at index `pos`. -/
def coldWildcardRecheckEvent (live : UdpLiveCfg) (t : ColdWildcardTracked) (pos : Nat) :
    ColdWildcardEvent :=
  if coldWildcardFallbackOk t.occ.family live.s4 live.s6 then
    .syncPromoteHeld t.occ t.pos pos live
  else match t.phase with
    | .unchecked => .syncStayUnchecked t.occ t.pos pos live
    | _ => .syncLoseFallback t.occ t.pos pos live

/-- One event for each wildcard left, in the order of `tracked`. -/
def coldWildcardRecheckEvents (live : UdpLiveCfg) (gone : Usize → Nat)
    (tracked : List ColdWildcardTracked) : List ColdWildcardEvent :=
  tracked.filterMap fun t =>
    if t.pos < gone t.occ.slot then none
    else some (coldWildcardRecheckEvent live t (t.pos - gone t.occ.slot))

/-- The events of one whole sync: the owed refusal, the drops, the check. `live`
is the configuration the sync installs, in every event. -/
def coldWildcardSyncEvents {UM U P Rows Addr : Type} (live : UdpLiveCfg) (u : Udp UM U P Rows Addr)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (drops : List ColdWildcardManyDrop) (tracked : List ColdWildcardTracked) :
    List ColdWildcardEvent :=
  coldWildcardOwedEvents u refusal ++ coldWildcardDropEvents live [] drops ++
    coldWildcardRecheckEvents live (coldWildcardGone drops) tracked

/-- The wildcards queued after the sync: those not dropped, moved down by the
entries gone from their row, with the phase the native check wrote. -/
def coldWildcardSynced (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop)
    (tracked : List ColdWildcardTracked) : List ColdWildcardTracked :=
  (coldWildcardAfterDrops (coldWildcardGone drops) tracked).map (·.rechecked live.s4 live.s6)

theorem coldWildcardGone_append (drops later : List ColdWildcardManyDrop) (i : Usize) :
    coldWildcardGone (drops ++ later) i = coldWildcardGone drops i + coldWildcardGone later i := by
  simp [coldWildcardGone, coldWildcardDropsAt]

/-- A tracked wildcard is the one found at its row and index. -/
theorem coldWildcardOccAt_of_mem {tracked : List ColdWildcardTracked} {t : ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (ht : t ∈ tracked) : coldWildcardOccAt tracked t.occ.slot t.pos = some t.occ := by
  unfold coldWildcardOccAt
  induction tracked with
  | nil => cases ht
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ht with rfl | ht
    · simp
    · have ne : ¬ (a.occ.slot = t.occ.slot ∧ a.pos = t.pos) := fun ⟨slot, pos⟩ =>
        absurd (head t ht slot) (by omega)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih tail ht

/-- The drop at index `k` of its row gives the event with index `k`. -/
theorem mem_coldWildcardDropEvents {live : UdpLiveCfg} {drops : List ColdWildcardManyDrop}
    (earlier : List ColdWildcardManyDrop) {i : Usize} {k : Nat} {d : ColdWildcardManyDrop}
    {occ : ColdWildcardOccurrence} (here : (coldWildcardDropsAt drops i)[k]? = some d)
    (wild : d.occ = some occ) :
    .syncDropUnfit occ (coldWildcardGone earlier i + k) live ∈
      coldWildcardDropEvents live earlier drops := by
  induction drops generalizing earlier k with
  | nil => simp [coldWildcardDropsAt] at here
  | cons e rest ih =>
    rw [coldWildcardDropsAt_cons] at here
    unfold coldWildcardDropEvents
    refine List.mem_append.mpr ?_
    split at here
    · rename_i slot
      cases k with
      | zero =>
        obtain rfl := Option.some.inj here
        exact .inl (by simp [wild, slot])
      | succ k =>
        refine .inr ?_
        have step := ih (earlier ++ [e]) (k := k) (by simpa using here)
        rw [coldWildcardGone_append] at step
        have one : coldWildcardGone [e] i = 1 := by simp [coldWildcardGone, coldWildcardDropsAt, slot]
        rwa [one, Nat.add_assoc, Nat.add_comm 1 k] at step
    · rename_i slot
      refine .inr ?_
      have step := ih (earlier ++ [e]) here
      rw [coldWildcardGone_append] at step
      have none_ : coldWildcardGone [e] i = 0 := by simp [coldWildcardGone, coldWildcardDropsAt, slot]
      rwa [none_, Nat.add_zero] at step

section

variable {UM U P Rows Addr : Type}

/-- A wildcard native code dropped did not fit, and its report says so. -/
theorem ColdWildcardDrops.wildcard_unfit {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {d : ColdWildcardManyDrop} (hd : d ∈ drops) (wild : d.occ ≠ none) :
    fits_family d.entry.remote d.entry.len z4 z6 = ok false ∧
      d.report = .Sent (.Refused .DoesNotFit) := by
  induction gone with
  | nil => cases hd
  | cons first _ ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨_, _, _, _, _, _, _, cause, _⟩ := first.head
      cases cause with
      | unfit _ unfit report => exact ⟨unfit, report⟩
      | unresolved _ ordinary _ => exact (wild ordinary).elim
    · exact ih hd

/-- Every wildcard queued before the sync is accounted for at its own index.
Either its entry was among those dropped from the front of its row, its report
is `DoesNotFit` and the drop event has its index; or it is still queued, moved
down by the drops on its row, and the check event has both indices. Two equal
wildcards on one row are told apart by their indices. -/
theorem coldWildcardSync_accounted {mem : memory.Memory UM U P Rows Addr} {a4 a6 b4 b6 : Usize}
    {rows rows₁ rows₂ : Rows} {tracked tracked₁ tracked₂ : List ColdWildcardTracked}
    {pre post : List ColdWildcardManyDrop} (live : UdpLiveCfg)
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (first : ColdWildcardDrops mem a4 a6 rows tracked pre rows₁ tracked₁)
    (second : ColdWildcardDrops mem b4 b6 rows₁ tracked₁ post rows₂ tracked₂)
    {t : ColdWildcardTracked} (ht : t ∈ tracked) :
    (∃ d, (coldWildcardDropsAt (pre ++ post) t.occ.slot)[t.pos]? = some d ∧ d.occ = some t.occ ∧
      d.report = .Sent (.Refused .DoesNotFit) ∧
      .syncDropUnfit t.occ t.pos live ∈ coldWildcardDropEvents live [] (pre ++ post)) ∨
    (∃ pos, t.pos = pos + coldWildcardGone (pre ++ post) t.occ.slot ∧
      ({ t with pos := pos } : ColdWildcardTracked).rechecked live.s4 live.s6 ∈
        coldWildcardSynced live (pre ++ post) tracked ∧
      coldWildcardRecheckEvent live t pos ∈
        coldWildcardRecheckEvents live (coldWildcardGone (pre ++ post)) tracked) := by
  have count := coldWildcardGone_append pre post t.occ.slot
  have at_ : coldWildcardOccAt tracked t.occ.slot t.pos = some t.occ :=
    coldWildcardOccAt_of_mem ordered ht
  by_cases kept : coldWildcardGone (pre ++ post) t.occ.slot ≤ t.pos
  · refine .inr ⟨t.pos - coldWildcardGone (pre ++ post) t.occ.slot, (Nat.sub_add_cancel kept).symm, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, mem_coldWildcardAfterDrops.mpr (by simpa [Nat.sub_add_cancel kept] using ht), rfl⟩
    · exact List.mem_filterMap.mpr ⟨t, ht, by simp [Nat.not_lt.mpr kept]⟩
  · refine .inl ?_
    have lt : t.pos < (coldWildcardDropsAt (pre ++ post) t.occ.slot).length := Nat.lt_of_not_le kept
    have split : coldWildcardDropsAt (pre ++ post) t.occ.slot =
        coldWildcardDropsAt pre t.occ.slot ++ coldWildcardDropsAt post t.occ.slot := by
      simp [coldWildcardDropsAt]
    have occEq : ((coldWildcardDropsAt (pre ++ post) t.occ.slot)[t.pos]).occ = some t.occ := by
      have occs : (coldWildcardDropsAt (pre ++ post) t.occ.slot).map (·.occ) =
          (List.range (coldWildcardDropsAt (pre ++ post) t.occ.slot).length).map
            (coldWildcardOccAt tracked t.occ.slot) := by
        have later := second.occs t.occ.slot
        rw [first.tracked_eq, funext (coldWildcardOccAt_afterDrops _ _ t.occ.slot)] at later
        rw [split, List.map_append, first.occs, later, List.length_append, List.range_add,
          List.map_append, List.map_map]
        rfl
      have here := congrArg (·[t.pos]?) occs
      simpa [lt, at_] using here
    have mem_ : (coldWildcardDropsAt (pre ++ post) t.occ.slot)[t.pos] ∈ pre ++ post :=
      List.mem_of_mem_filter (List.getElem_mem lt)
    have wild : ((coldWildcardDropsAt (pre ++ post) t.occ.slot)[t.pos]).occ ≠ none := by simp [occEq]
    refine ⟨_, List.getElem?_eq_getElem lt, occEq, ?_, ?_⟩
    · rcases List.mem_append.mp mem_ with h | h
      · exact (first.wildcard_unfit h wild).2
      · exact (second.wildcard_unfit h wild).2
    · simpa [coldWildcardGone, coldWildcardDropsAt] using
        mem_coldWildcardDropEvents (live := live) [] (List.getElem?_eq_getElem lt) occEq

end

#print axioms mem_coldWildcardDropEvents
#print axioms ColdWildcardDrops.wildcard_unfit
#print axioms coldWildcardSync_accounted

end StackGlue.Poll
