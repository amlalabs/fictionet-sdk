import LayerLinkAcceptance.ReachedCalled
import LayerLinkAcceptance.TaughtWrong
import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.OwesFailure
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Step.Called
import LinkLayer.Top.Learn

/-! # A link with a full ARP table, reached by public calls

The host resolves 10.0.0.2 at time 0, and is taught seven other pairs, one a millisecond. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open Link.Calls LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkTaught

/-- The pair of `address` at `neighbourMac`, updated at `t`. -/
def pair (address : U32) (t : Nat) : Link.Arp.Entry × Link.Arp.Times := (entryOf address neighbourMac, ⟨t, t, true⟩)

/-- The row of `address` at `neighbourMac`, updated at `t`. -/
def held (address : U32) (t : U64) (origin : Origin) : Neighbour :=
  { kept := .Resolved, address, link := neighbourMac, «until» := core.num.U64.saturating_add t KEEP_MS, updated := t
    changed := t, confirmed := true, sent := 0#u8, want := .No, asked := .Never, origin, failed := NO_NEIGHBOUR.failed }

/-- The rows of the full table. -/
def fullRows : List Neighbour :=
  [held 0x0a00000c#u32 7#u64 .Peer, held 0x0a00000a#u32 6#u64 .Peer, held 0x0a000009#u32 5#u64 .Peer,
    held 0x0a000008#u32 4#u64 .Peer, held 0x0a000006#u32 3#u64 .Peer, held 0x0a000005#u32 2#u64 .Peer,
    held 0x0a000004#u32 1#u64 .Peer, held neighbour 0#u64 .Ours]

theorem held_until (address : U32) (t : U64) (origin : Origin) (early : t.val ≤ 8) :
    (held address t origin).until.val = t.val + 60000 := by
  show (core.num.U64.saturating_add t KEEP_MS).val = _
  rw [core.num.U64.saturating_add_val_eq, LinkEffect.keep_ms_eq]
  scalar_tac

/-- A link reached with the rows `used`, in some order, and `free` places never used. No place remembers a failure. -/
structure Filled (s : LinkMemory.owned.State) (used : List Neighbour) (free : Nat) : Prop where
  reached : Reached s
  now : s.now.val = 0
  keep_ms : s.keep_ms = KEEP_MS
  rows : (LinkMemory.rows s).Perm (used ++ List.replicate free NO_NEIGHBOUR)
  unfailed : ∀ n ∈ used, n.failed = NO_NEIGHBOUR.failed

private theorem unfailed_same (address : U32) {n : Neighbour} (none_ : n.failed = NO_NEIGHBOUR.failed) :
    LinkEffect.unfailed address n = n := by
  rw [LinkEffect.unfailed, none_, ite_self, ← none_]

/-- Where no place remembers a failure, there is none to forget. -/
private theorem Filled.forgets_none {s : LinkMemory.owned.State} {used : List Neighbour} {free : Nat} (filled : Filled s used free)
    (address : U32) : (LinkLearn.rows s).map (LinkEffect.unfailed address) = LinkLearn.rows s := by
  refine (List.map_congr_left fun n mem => ?_).trans (List.map_id _)
  rcases List.mem_append.mp (filled.rows.mem_iff.mp mem) with old | blank
  · exact unfailed_same address (filled.unfailed n old)
  · exact unfailed_same address (congrArg (·.failed) (List.mem_replicate.mp blank).2)

private theorem set_perm {α : Type} {l rest : List α} {i : Nat} {old new : α} (at_ : l[i]? = some old)
    (perm : l.Perm (old :: rest)) : (l.set i new).Perm (new :: rest) := by
  obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have erased : (l.eraseIdx i).Perm rest :=
    List.Perm.cons_inv ((List.getElem_cons_eraseIdx_perm low).trans perm)
  exact (List.set_perm_cons_eraseIdx low new).trans (erased.cons new)

private theorem unused : NO_NEIGHBOUR.kept = .Empty ∧ NO_NEIGHBOUR.until.val = 0 := by
  simp [LinkEffect.no_neighbour_eq]

/-- A pair for a new address, taught to a link with a place never used and every other in use. -/
theorem Filled.teach {s : LinkMemory.owned.State} {used : List Neighbour} {free : Nat} (filled : Filled s used (free + 1))
    (address : U32) (t : U64) (early : t.val < U64.max) (one : ¬ LinkLearn.Group s address)
    (busy : ∀ n ∈ used, n.kept = .Resolved ∧ t.val < n.until.val ∧ n.address ≠ address) :
    ∃ s', Filled s' (held address t .Peer :: used) free := by
  obtain ⟨merged, s', ran, learned⟩ := filled.reached.called.choose_spec.learned t address neighbourMac
  rw [Machines.callNow_of_lt early] at learned
  have member {n : Neighbour} (mem : n ∈ LinkLearn.rows s) : n ∈ used ∨ n = NO_NEIGHBOUR := by
    rcases List.mem_append.mp (filled.rows.mem_iff.mp mem) with old | blank
    · exact .inl old
    · exact .inr (List.mem_replicate.mp blank).2
  have blank : NO_NEIGHBOUR ∈ LinkLearn.rows s :=
    filled.rows.mem_iff.mpr (List.mem_append_right _ (by simp))
  have new {i : Nat} {n : Neighbour} (at_ : (LinkLearn.rows s)[i]? = some n) (named : n.address = address)
      (used_ : n.kept ≠ .Empty) : False := by
    rcases member (List.mem_of_getElem? at_) with old | rfl
    · exact (busy n old).2.2 named
    · exact used_ unused.1
  have free_ : LinkLearn.Free NO_NEIGHBOUR t := .inl unused.1
  have rows : (LinkLearn.rows s').Perm (held address t .Peer :: used ++ List.replicate free NO_NEIGHBOUR) := by
    have table := learned.table
    generalize LinkLearn.rows s' = after at table ⊢
    cases table with
    | group group => exact absurd group one
    | locked _ at_ named live | merged _ at_ named live => exact (new at_ named (by rw [live.1]; nofun)).elim
    | renewed _ at_ named used_ => exact (new at_ named used_).elim
    | full _ _ none_ => exact absurd (.inl free_) (none_ _ blank).1
    | @added i n _ _ at_ first =>
      have isFree : LinkLearn.Free n t := first.elim id fun no => absurd free_ (no.1 _ blank)
      have : n = NO_NEIGHBOUR := by
        rcases member (List.mem_of_getElem? at_) with old | same
        · obtain ⟨kept, live, _⟩ := busy n old
          rcases isFree with empty | ⟨_, late, _⟩
          · rw [kept] at empty; cases empty
          · omega
        · exact same
      subst this
      have row : LinkLearn.taught s NO_NEIGHBOUR address neighbourMac t .Never .Peer = held address t .Peer := by
        simp [LinkLearn.taught, held, filled.keep_ms, LinkEffect.no_neighbour_eq]
      rw [filled.forgets_none, unfailed_same address rfl, row]
      exact set_perm at_ (filled.rows.trans (by rw [List.replicate_succ]; exact List.perm_middle))
  exact ⟨s', .learn filled.reached ran, by rw [learned.rest]; exact filled.now, by rw [learned.rest]; exact filled.keep_ms, rows,
    List.forall_mem_cons.mpr ⟨rfl, filled.unfailed⟩⟩

/-- 10.0.0.2, being resolved: its request waits to be written. -/
def resolving : Neighbour := { NO_NEIGHBOUR with address := neighbour, kept := .Wanted, want := .Yes, origin := .Ours }

theorem one (s : LinkMemory.owned.State) {address : U32} (unicast : address.val / 2 ^ 28 ≠ 14 ∧ address.val ≠ 2 ^ 32 - 1 ∧
    address.val % 4 ≠ 3) : ¬ LinkLearn.Group s address := by
  rintro (group | limited | ⟨directed, _⟩)
  · exact unicast.1 group
  · exact unicast.2.1 limited
  · exact unicast.2.2 directed

private theorem next_small {p : Usize} (low : p.val < 8) : p.val + (1#usize : Usize).val ≤ Usize.max := by scalar_tac

/-- A new link with an address of its own resolves 10.0.0.2 for a datagram. -/
theorem resolves : ∃ s, Filled s [resolving] 7 := by
  obtain ⟨s0, made, start⟩ := LinkLayerAcceptance.started
  obtain ⟨s1, given⟩ := LinkEffect.install_held s0 0x0a000001#u32 (by rw [start.addresses_len]; decide)
  have frame := LinkEffect.address4_frame LinkMemory.owned.mem given.run
  have reached1 : Reached s1 := .address4 (.new made) given.run
  have addressed : s1.addresses_len ≠ 0#usize := by
    intro none_
    have adds := given.held
    simp [LinkEffect.held4, LinkEffect.heldAfter, none_, start.addresses_len] at adds
  let clock := LinkEffect.advancedNow s1.now 0#u64
  let s : LinkMemory.owned.State := { s1 with now := clock }
  have reached : Reached s := .advance reached1 (LinkEffect.advance_eq LinkMemory.owned.mem s1 0#u64)
  have now : s.now.val = 0 := by
    show (LinkEffect.advancedNow s1.now 0#u64).val = 0
    rw [LinkEffect.advancedNow_val, frame]
    simp [start.now]
  have rows : LinkMemory.rows s = List.replicate 8 NO_NEIGHBOUR := by
    show LinkMemory.rows s1 = _
    rw [frame]; exact start.neighbours
  have blank {n : Neighbour} (mem : n ∈ LinkMemory.rows s) : n = NO_NEIGHBOUR := by
    rw [rows] at mem; exact (List.mem_replicate.mp mem).2
  have ready := reached.called.choose_spec.ready
  -- Each question `resolve4` asks.
  obtain ⟨group, groupRead, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec LinkMemory.owned.mem s s.ipv4_broadcasts.to_slice rfl neighbour)
  have groupRead : Link.arp_group4 LinkMemory.owned.mem s neighbour = ok false := by
    cases group with
    | false => exact groupRead
    | true =>
      rcases (neighbour_group_iff s neighbour).mp groupRead with h | h | ⟨h, _⟩ <;> exact absurd h (by decide)
  obtain ⟨failed, failedRead, assessed⟩ := failed4_read_at s clock neighbour
  have failedRead : Link.failed4 LinkMemory.owned.mem s clock neighbour = ok false := by
    cases failed with
    | false => exact failedRead
    | true =>
      obtain ⟨row, mem, _, late⟩ := assessed.mp rfl
      rw [blank mem] at late
      simp [LinkEffect.no_neighbour_eq] at late
  obtain ⟨idx, place⟩ := neighbour_place ready.2.1 neighbour
  have eight : s.neighbours.val.length = 8 := by
    show (LinkMemory.rows s).length = 8
    rw [rows]; rfl
  obtain rfl : idx = s.neighbours.to_slice.len := UScalar.eq_of_val_eq (by
    rw [nb_slice_len]
    by_contra other
    obtain ⟨n, at_, used_, _⟩ := place.found (lt_of_le_of_ne place.idx_le other)
    exact used_ (by rw [blank (List.mem_of_getElem? at_)]; exact unused.1))
  obtain ⟨p, offer⟩ := place_for_spec s clock .Ours
  have low : p.val < 8 := by
    by_contra no
    have none_ := offer.none (by have := offer.le; omega) NO_NEIGHBOUR (by
      show _ ∈ LinkMemory.rows s
      rw [rows]; simp)
    exact none_.1 (.inl unused.1)
  obtain ⟨before, read, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice p (by rw [nb_slice_length, eight]; exact low))
  have settled : LinkEffect.pendingAt s.neighbours.to_slice.len s.neighbours.to_slice.len before = false := by simp [LinkEffect.pendingAt]
  have owed : s.owed_up_len.val = 0 := by
    show s1.owed_up_len.val = 0
    rw [frame]; simp [start.owed_up_len]
  have told := LinkLayerOwesFailure.owes_failure_quiet owed
    (.V4 (core.num.U32.to_be_bytes neighbour))
  have credit : Link.has_resolution_credit LinkMemory.owned.mem s false = ok true := by
    have arp : pendingArpCount s = 0 := by
      simp [pendingArpCount, rows, isPendingArp, unused.1]
    rw [has_resolution_credit_spec s false (by omega) ready.1.enough_places, arp, owed]
    have nd := pending_nd_count_le s
    have := ready.1.enough_places.lookups
    simp only [ok.injEq, decide_eq_true_eq]
    split_ifs <;> omega
  obtain ⟨used1, more, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := p) (y := 1#usize) (next_small low))
  let hinted := LinkEffect.forgottenHintLink { s with neighbours_used := LinkEffect.grownUsed s.neighbours_used used1 } p
  obtain ⟨⟨n, put⟩, write, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.neighbours.to_slice p (by rw [nb_slice_length, eight]; exact low))
  obtain ⟨_, there, wrote⟩ := nb_index_mut_bounds s.neighbours p n put write
  obtain rfl : n = NO_NEIGHBOUR := blank (List.mem_of_getElem? there)
  let row := LinkEffect.lookupRow s.neighbours.to_slice.len s.neighbours.to_slice.len
    (LinkEffect.pendingAt s.neighbours.to_slice.len s.neighbours.to_slice.len before) neighbour NO_NEIGHBOUR
  have isRow : row = resolving := by
    simp [row, settled, LinkEffect.lookupRow, LinkEffect.roundRow, LinkEffect.startRow, LinkEffect.emptiedRow, resolving,
      LinkEffect.no_neighbour_eq]
  let written : LinkMemory.owned.State := { hinted with neighbours := s.neighbours.back (put row) }
  obtain ⟨due, readyAt, -⟩ := ready_at_spec written p
    (by rw [show written.neighbours.val = _ from wrote row, List.length_set, eight]; exact low)
  obtain ⟨s', ask⟩ := ask_at_spec written due
  have run : Link.resolve4 LinkMemory.owned.mem s clock neighbour = ok s' :=
    (LinkEffect.resolve4_effect LinkMemory.owned.mem s clock neighbour s').mpr
      (.taken groupRead ⟨failedRead, told⟩ addressed (neighbours_len_eq s) place.run
        (.fresh rfl offer.run fun e => by rw [e, nb_slice_len, eight] at low; exact lt_irrefl _ low)
        (.write (mem_nb_ref s.neighbours) read (by rw [settled]; exact .credit credit) more
          (LinkEffect.forget_neighbour_hint_eq LinkMemory.owned.mem _ p) (mem_nb_mut s.neighbours) write readyAt ask.run))
  let hop : Std.Array U8 4#usize := Std.Array.make 4#usize [10#u8, 0#u8, 0#u8, 2#u8]
  have address : core.num.U32.from_be_bytes hop = neighbour := by decide
  have ethernet : s1.medium = .Ethernet := by rw [frame]; exact start.medium
  have ran : LinkMemory.owned.layer.want s1 0#u64 ⟨.V4 hop, 0#u32, 0#u8⟩ = ok s' := by
    rw [want_v4_eq ethernet rfl, address]
    exact run
  refine ⟨s', .want reached1 ran, by rw [ask.frame]; exact now, ?_, ?_, List.forall_mem_singleton.mpr rfl⟩
  · rw [ask.frame]
    show s1.keep_ms = _
    rw [frame]; exact start.keep_ms
  · have after : LinkMemory.rows s' = (LinkMemory.rows s).set p.val resolving := by
      rw [ask.frame, ← isRow]
      exact wrote row
    rw [after]
    exact set_perm (List.getElem?_eq_getElem (by rw [rows]; exact low))
      (by rw [blank (List.getElem_mem (by rw [rows]; exact low)), rows]; exact .refl _)

/-- The answer comes: the user teaches the pair. -/
theorem resolved : ∃ s, Filled s [held neighbour 0#u64 .Ours] 7 := by
  obtain ⟨s, filled⟩ := resolves
  obtain ⟨merged, s', ran, learned⟩ := filled.reached.called.choose_spec.learned 0#u64 neighbour neighbourMac
  rw [Machines.callNow_of_lt (by scalar_tac)] at learned
  have mine : resolving ∈ LinkLearn.rows s := filled.rows.mem_iff.mpr (by simp)
  have member {n : Neighbour} (mem : n ∈ LinkLearn.rows s) : n = resolving ∨ n = NO_NEIGHBOUR := by
    have := filled.rows.mem_iff.mp mem
    simpa using this
  have is {i : Nat} {n : Neighbour} (at_ : (LinkLearn.rows s)[i]? = some n) (used_ : n.kept ≠ .Empty) : n = resolving :=
    (member (List.mem_of_getElem? at_)).resolve_right fun same => used_ (by rw [same]; exact unused.1)
  have rows : (LinkLearn.rows s').Perm (held neighbour 0#u64 .Ours :: List.replicate 7 NO_NEIGHBOUR) := by
    have table := learned.table
    generalize LinkLearn.rows s' = after at table ⊢
    cases table with
    | group group => exact absurd group (one s (by decide))
    | locked _ at_ _ live | merged _ at_ _ live =>
      have := is at_ (by rw [live.1]; nofun)
      rw [this] at live
      cases live.1
    | full _ new _ | added _ new _ _ => exact absurd rfl (new _ mine nofun)
    | renewed _ at_ _ used_ _ =>
      obtain rfl := is at_ used_
      have row : LinkLearn.taught s resolving neighbour neighbourMac 0#u64 resolving.asked resolving.origin =
          held neighbour 0#u64 .Ours := by
        simp [LinkLearn.taught, held, filled.keep_ms, resolving, LinkEffect.no_neighbour_eq]
      rw [filled.forgets_none, unfailed_same neighbour (n := resolving) rfl, row]
      exact set_perm at_ filled.rows
  exact ⟨s', .learn filled.reached ran, by rw [learned.rest]; exact filled.now, by rw [learned.rest]; exact filled.keep_ms, rows,
    List.forall_mem_singleton.mpr rfl⟩

/-- Seven more pairs fill the table. -/
theorem full : ∃ s, Filled s fullRows 0 := by
  obtain ⟨s0, f0⟩ := resolved
  obtain ⟨s1, f1⟩ := f0.teach 0x0a000004#u32 1#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])
  obtain ⟨s2, f2⟩ := f1.teach 0x0a000005#u32 2#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])
  obtain ⟨s3, f3⟩ := f2.teach 0x0a000006#u32 3#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])
  obtain ⟨s4, f4⟩ := f3.teach 0x0a000008#u32 4#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])
  obtain ⟨s5, f5⟩ := f4.teach 0x0a000009#u32 5#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])
  obtain ⟨s6, f6⟩ := f5.teach 0x0a00000a#u32 6#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])
  exact f6.teach 0x0a00000c#u32 7#u64 (by scalar_tac) (one _ (by decide)) (by simp [held_until]; simp [held, neighbour])

end LinkTaught
