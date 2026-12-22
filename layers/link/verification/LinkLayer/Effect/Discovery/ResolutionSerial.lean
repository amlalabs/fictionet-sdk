import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.GiveUpPlace
import FictionetLayerLink.Groups.Link_has_resolution_credit_loop0
import LinkLayer.Lemmas.U64
import LinkLayer.Lemmas.Nd.HostRfc
import FictionetLayerLink.Groups.discovery_Link_resolve6_now

/-! IPv6 resolution tokens increase for the lifetime of the link. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The native counter and the RFC counter advance by the same amount. -/
theorem resolutionAfter_val (serial : U64) (reach : nd.Reach) (moved : Bool) :
    (resolutionAfter serial reach moved).val =
      if moved && (match reach with | .Incomplete => true | _ => false) then
        min (2 ^ 64 - 1) (serial.val + 1)
      else serial.val := by
  have next : (nextResolution serial).val = min (2 ^ 64 - 1) (serial.val + 1) := by
    have value := UScalar.saturating_add_val_eq serial 1#u64
    change (nextResolution serial).val = min (UScalar.max .U64) (serial.val + (1#u64).val) at value
    have limit : UScalar.max .U64 = U64.max := by simp [U64.max]
    rw [limit, LinkLayerState.u64_max_nat, show (1#u64).val = 1 from rfl] at value
    exact value
  cases reach <;> cases moved <;> simp [resolutionAfter, next]

/-- Starting from a positive serial keeps zero reserved for rows
without an active token. -/
theorem resolutionAfter_nonzero (serial : U64) (reach : nd.Reach) (moved : Bool)
    (positive : serial ≠ 0#u64) : resolutionAfter serial reach moved ≠ 0#u64 := by
  cases reach <;> cases moved <;> try exact positive
  intro zero
  have value := congrArg UScalar.val zero
  have step := resolutionAfter_val serial .Incomplete true
  change (resolutionAfter serial .Incomplete true).val = min (2 ^ 64 - 1) (serial.val + 1) at step
  rw [step] at value
  change _ = 0 at value
  omega

/-- A new resolution issues the next unused value and advances the counter.
The caller checks capacity before it starts the episode. -/
theorem resolution_for_issue {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (previous : U64)
    (room : s.resolution_serial.val < U64.max) :
    ∃ next, discovery.Link.resolution_for mem s .Incomplete true previous =
      ok (s.resolution_serial, next) ∧ next.resolution_serial.val = s.resolution_serial.val + 1 := by
  let serial := core.num.U64.saturating_add s.resolution_serial 1#u64
  refine ⟨{ s with resolution_serial := serial }, ?_, ?_⟩
  · simp [discovery.Link.resolution_for, serial, lift, bind_ok]
  · change serial.val = s.resolution_serial.val + 1
    have value := UScalar.saturating_add_val_eq s.resolution_serial 1#u64
    change serial.val = min (UScalar.max .U64) (s.resolution_serial.val + (1#u64).val) at value
    have one : (1#u64).val = 1 := rfl
    have limit : UScalar.max .U64 = U64.max := by simp [U64.max]
    rw [limit, one] at value
    rw [value, Nat.min_eq_right (by omega)]

/-- The resolution allocations of a single Link, oldest first. Calls
that leave the serial unchanged do not add anything to this history. -/
inductive ResolutionHistory : Nat → List Nat → Prop where
  | start : ResolutionHistory 1 []
  | issue {serial issued} (history : ResolutionHistory serial issued)
      (room : serial < U64.max) : ResolutionHistory (serial + 1) (issued ++ [serial])

theorem ResolutionHistory.earlier_lt {serial issued} (history : ResolutionHistory serial issued) :
    ∀ token ∈ issued, token < serial := by
  induction history with
  | start => simp
  | issue _ _ ih =>
    intro token member
    rcases List.mem_append.mp member with member | last
    · exact Nat.lt_succ_of_lt (ih token member)
    · simpa only [List.mem_singleton.mp last] using Nat.lt_succ_self _

/-- An issued token cannot match any episode recorded earlier, even after
the earlier episode has left the cache. -/
theorem ResolutionHistory.never_reused {serial issued} (history : ResolutionHistory serial issued) :
    issued.Pairwise (· < ·) := by
  induction history with
  | start => exact .nil
  | issue prior _ ordered =>
    rw [List.pairwise_append]
    refine ⟨ordered, List.pairwise_singleton _ _, ?_⟩
    intro token previous next last
    rw [List.mem_singleton.mp last]
    exact prior.earlier_lt token previous

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}

private theorem eviction_serial {s beforeWrite : Link M A N O N6 R6 D6 Ow OU}
    {fresh : Bool} {row : nd.Neighbour6} (evicted : Apply6Evict mem s fresh row beforeWrite) :
    beforeWrite.resolution_serial = s.resolution_serial := by
  cases evicted with
  | keep => rfl
  | note _ _ gaveUp noted =>
    unfold discovery.Link.note_ns_evicted at noted
    obtain ⟨_, _, noteState⟩ := Library.bind_ok_inv noted
    rw [← Library.ok_inj noteState]
    cases (give_up_place_effect mem _ _ _ _).mp gaveUp with
    | idle => rfl
    | resolving _ _ _ queued =>
      unfold Link.queue_up at queued
      split at queued
      · obtain ⟨_, _, queued⟩ := Library.bind_ok_inv queued
        obtain ⟨_, _, queued⟩ := Library.bind_ok_inv queued
        obtain ⟨_, _, queued⟩ := Library.bind_ok_inv queued
        obtain ⟨⟨_, _⟩, _, queued⟩ := Library.bind_ok_inv queued
        simp only [uncurry_apply_pair] at queued
        obtain ⟨_, _, queued⟩ := Library.bind_ok_inv queued
        obtain ⟨_, _, queued⟩ := Library.bind_ok_inv queued
        rw [← (Library.ok_pair_inj queued).2]
      · rw [← (Library.ok_pair_inj queued).2]

/-- The exact allocation in an admitted cache placement extends the
allocation history with the token handed to the cache write. -/
theorem Apply6Place.issue_history
    {s s₂ resolved next : Link M A N O N6 R6 D6 Ow OU} {now : U64} {address : U128}
    {entry : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    {fresh same : Bool} {slot : Usize} {cache : Slice nd.Neighbour6} {before : nd.Neighbour6}
    {since deadline token : U64} {sent : U8} {issued : List Nat}
    (place : Apply6Place mem s now address entry actions confirmed fresh slot cache before s₂ same
      since deadline sent token resolved next)
    (incomplete : entry.reach = .Incomplete) (moved : apply6Moved fresh before same = true)
    (history : ResolutionHistory s.resolution_serial.val issued) :
    token = s.resolution_serial ∧ ResolutionHistory resolved.resolution_serial.val (issued ++ [token.val]) := by
  have sameSerial := eviction_serial place.evict
  have available := place.room
  rw [incomplete, moved] at available
  have nonmax : s.resolution_serial ≠ core.num.U64.MAX := by
    intro exhausted
    simp [apply6Exhausted, exhausted] at available
    cases available
  have room : s.resolution_serial.val < U64.max := by
    have bounded : s.resolution_serial.val ≤ U64.max := by scalar_tac
    have different : s.resolution_serial.val ≠ U64.max := by
      intro equal
      exact nonmax (UScalar.eq_of_val_eq (equal.trans LinkLayerState.u64_max_val.symm))
    omega
  have allocation := place.allocation
  rw [incomplete, moved] at allocation
  obtain ⟨expected, run, increment⟩ :=
    resolution_for_issue mem s₂ before.resolution (by simpa only [sameSerial] using room)
  obtain ⟨tokenEq, rfl⟩ := Library.ok_pair_inj (allocation.symm.trans run)
  rw [tokenEq, increment, sameSerial]
  exact ⟨rfl, history.issue room⟩

/-- With no unused token, starting resolution leaves a stale cache row
and all existing episodes intact. -/
theorem resolve6_now_exhausted (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128)
    (exhausted : s.resolution_serial = core.num.U64.MAX) :
    discovery.Link.resolve6_now mem s now address = ok s := by
  obtain ⟨_, read, _⟩ := Library.ok_of_spec (LinkNdHostRfc.is_multicast_spec address)
  simp [discovery.Link.resolve6_now, read, exhausted, Std.bind_ok]

#print axioms resolution_for_issue
#print axioms ResolutionHistory.never_reused
#print axioms Apply6Place.issue_history

end LinkEffect
