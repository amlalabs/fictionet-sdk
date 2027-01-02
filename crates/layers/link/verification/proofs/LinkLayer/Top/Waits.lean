import LinkLayer.Effect.ArrivePasses
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.EmptyClearedCalls
import LinkLayer.Lemmas.Arp.NextArp
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.PlacesKeeper

/-! # How long a lookup is certain to wait

`Waits4 link address t`: until after `t` Link can give no answer about `address` by itself. Its row is
open and asks no more; or it has no row, and no row gives its place away.

Only an ARP packet can end the wait earlier. `waitsKeeper` says so for every step a call of Link is made
of, at a clock that has not passed `t`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U32} {now t : U64} {old row : Neighbour}

/-- Until when a row stays as it is: an open one is not asked for again and does not fail, another gives its place
to no lookup. -/
def restsUntil (n : Neighbour) : Nat := if isPending n.kept then arpRetryAt n else whenReady n.asked 1000

/-- Until after `t` the open row of `address` asks no more, or `address` has no row and gets none. -/
def Waits4 (link : lm.State) (address : U32) (t : U64) : Prop :=
  (∃ row ∈ link.neighbours.val, isPending row.kept ∧ row.address = address ∧ t.val < restsUntil row) ∨
    ∀ row ∈ link.neighbours.val, (row.kept ≠ .Empty → row.address ≠ address) ∧ t.val < restsUntil row

theorem Waits4.of_rows (waits : Waits4 a address t) (rows : b.neighbours = a.neighbours) : Waits4 b address t := by
  unfold Waits4
  rwa [rows]

/-- A row whose last request is a second old at `now`, and which has no failure to wait for once its requests are
sent, no longer rests at `t`. -/
theorem not_resting (spaced : spacedNow old.asked now = true)
    (over : isPending old.kept → old.sent.val = 3 → old.failed.until.val ≤ now.val) (le : now.val ≤ t.val) :
    ¬ t.val < restsUntil old := by
  have ready : whenReady old.asked 1000 ≤ now.val := by
    have := (spacedNow_iff old.asked now).mp spaced
    cases asked : old.asked <;> simp only [asked, whenReady] at this ⊢ <;> omega
  unfold restsUntil arpRetryAt
  split
  · split
    · have := over ‹_› ‹_›
      omega
    · omega
  · omega

/-- What a lookup makes of a row it finds: its request goes on, or a first one is to be written. -/
def askedFor (n : Neighbour) : Neighbour := { roundRow (isPending n.kept) n with want := .Yes, origin := .Ours }

/-- It is an open row for the same address, that rests as long. -/
theorem askedFor_rests (n : Neighbour) : isPending (askedFor n).kept ∧ (askedFor n).address = n.address ∧
    restsUntil (askedFor n) = restsUntil n ∧ (askedFor n).asked = n.asked := by
  unfold askedFor
  cases kept : n.kept <;> simp [restsUntil, arpRetryAt, roundRow, kept]

/-- One row written: a wait lasts if a row that rests is written only as one that is asked for. -/
private theorem Waits4.written {i : Nat} (waits : Waits4 a address t) (here : a.neighbours.val[i]? = some old)
    (wrote : b.neighbours.val = a.neighbours.val.set i row)
    (same : t.val < restsUntil old → old.kept ≠ .Empty ∧ row = askedFor old) : Waits4 b address t := by
  rcases waits with ⟨n, member, open_, named, young⟩ | all
  · obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
    have there : a.neighbours.val[j]? = some n := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
    by_cases this : i = j
    · subst this
      obtain rfl := Option.some.inj (there.symm.trans here)
      obtain ⟨-, rfl⟩ := same young
      obtain ⟨opened, address_, asked, -⟩ := askedFor_rests n
      exact .inl ⟨askedFor n, by rw [wrote]; exact List.mem_set inside _, opened, address_.trans named, asked ▸ young⟩
    · exact .inl ⟨n, List.mem_of_getElem? (by rw [wrote]; exact (List.getElem?_set_ne this).trans there), open_, named, young⟩
  · refine .inr fun n member => ?_
    rw [wrote] at member
    rcases List.mem_or_eq_of_mem_set member with before | rfl
    · exact all n before
    · obtain ⟨other, young⟩ := all old (List.mem_of_getElem? here)
      obtain ⟨used, rfl⟩ := same young
      obtain ⟨-, address_, asked, -⟩ := askedFor_rests old
      exact ⟨fun _ => address_ ▸ other used, asked ▸ young⟩

private theorem Waits4.failDueArp (waits : Waits4 a address t) (le : now.val ≤ t.val)
    (ran : Link.fail_due_arp lm.mem a now = ok b) : Waits4 b address t := by
  refine fail_due_arp_preserves (P := fun s => Waits4 s address t)
    (fun before queue => before.of_rows (queue_up_keeps_parts lm.mem queue).neighbours)
    (fun {a at_ n put _ late} before here _ write => ?_) waits ran
  exact before.written here ((nb_index_mut_bounds a.neighbours at_ n put write).2.2 _)
    fun young => absurd young (not_resting late.1 (fun _ _ => late.2) le)

private theorem Waits4.writeRequest {out out' : Slice U8} (waits : Waits4 a address t) (le : a.now.val ≤ t.val)
    (ran : Link.write_request lm.mem a out = ok (true, b, out')) : Waits4 b address t := by
  obtain ⟨at_, count, wanted, len, same, other⟩ := write_request_effect lm.mem ran
  obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
  by_cases last : at_ = a.neighbours.to_slice.len
  · rw [same last]; exact waits
  · obtain ⟨_, _, asMut, n, put, _, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, here, wrote⟩ := nb_index_mut_bounds a.neighbours at_ n put index
    obtain ⟨_, found⟩ := wanted_spec a a.now
    obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
    obtain ⟨-, m, there, -, -, unspent, spaced⟩ := found.found inside
    obtain rfl := Option.some.inj (there.symm.trans here)
    exact waits.written here (by rw [rows]; exact wrote _)
      fun young => absurd young (not_resting ((spacedNow_iff m.asked a.now).mpr spaced) (fun _ all => by omega) le)

/-- A place that a lookup gets at `now` has no open row, and no longer rests at `t`. -/
private theorem place_not_resting (cleared : EmptyCleared a.neighbours) (le : now.val ≤ t.val) {p : Usize}
    (place : Link.place_for lm.mem a now .Ours = ok p) (inside : p.val < a.neighbours.val.length)
    (here : a.neighbours.val[p.val]? = some old) : ¬ (isPending old.kept ∨ t.val < restsUntil old) := by
  obtain ⟨_, post⟩ := place_for_spec a now .Ours
  obtain rfl := Library.ok_inj (post.run.symm.trans place)
  obtain ⟨m, there, free⟩ := post.found inside
  obtain rfl := Option.some.inj (there.symm.trans here)
  have idle {kept : Kept} (is : m.kept = kept) (shut : isPending kept = false) (spaced : spacedNow m.asked now = true) :
      ¬ (isPending m.kept ∨ t.val < restsUntil m) :=
    have shut : ¬ isPending m.kept := by simp [is, shut]
    not_or.mpr ⟨shut, not_resting spaced (absurd · shut) le⟩
  rcases free with (empty | ⟨resolved, -, ready⟩) | way | ⟨-, way⟩
  · exact idle empty rfl (by rw [(cleared m (List.mem_of_getElem? there) empty).1]; rfl)
  · refine idle resolved rfl ((spacedNow_iff _ _).mpr ?_)
    cases asked : m.asked <;> simp only [asked, retry_ms_eq] at ready ⊢; scalar_tac
  · exact idle (givesWay_true way).resolved rfl (givesWay_true way).spaced
  · exact idle (givesWay_true way).resolved rfl (givesWay_true way).spaced

/-- What a lookup at `now` writes, where the clock is not past `t`: nothing, or the timer of a full table, or one row and
the time of its next request. A row that is open or rests past `t` is only asked for. -/
inductive LookupWrote (a b : lm.State) (t : U64) : Prop
  | same (same : b = a)
  | full {freed next : U64} (addressed : 0 < a.addresses_len.val) (freedAt : Link.freed_at lm.mem a = ok freed)
      (nextArp : Link.next_arp lm.mem a = ok next) (rows : b.neighbours = a.neighbours)
      (due : b.arp_due.val = min (activeAt freed.val) next.val)
  | row {i : Nat} {old row : Neighbour} (here : a.neighbours.val[i]? = some old)
      (wrote : b.neighbours.val = a.neighbours.val.set i row)
      (same : isPending old.kept ∨ t.val < restsUntil old → old.kept ≠ .Empty ∧ row = askedFor old)
      (due : b.arp_due.val = min (activeAt (whenReady row.asked 1000)) a.arp_due.val)

theorem lookup_wrote {other : U32} (table : LinkCoherent a ∧ Distinct a) (cleared : EmptyCleared a.neighbours)
    (le : now.val ≤ t.val) (ran : Link.resolve4 lm.mem a now other = ok b) :
    b = a ∨ ∃ s1, Resolve4Due lm.mem a now s1 ∧ LookupWrote s1 b t := by
  have htab : ∀ {s1}, Resolve4Due lm.mem a now s1 → LinkCoherent s1 ∧ Distinct s1 := fun due => by
    cases due with
    | skip => exact table
    | fail _ r => exact ⟨fail_due_arp_preserves_coherent table.1 r, fail_due_arp_distinct table.2 r⟩
  have hclr : ∀ {s1}, Resolve4Due lm.mem a now s1 → EmptyCleared s1.neighbours := fun due => by
    cases due with
    | skip => exact cleared
    | fail _ r => exact EmptyCleared.failDueArp cleared r
  cases (resolve4_effect lm.mem a now other b).mp ran with
  | group _ => exact .inl rfl
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact .inr ⟨_, due, .same rfl⟩
  | @full s1 _ _ _ freed next _ _ addressed _ _ _ _ freedAt nextArp ask due =>
    obtain ⟨_, asked⟩ := ask_at_spec { s1 with arp_due := next } freed
    obtain rfl := Library.ok_inj (ask.symm.trans asked.run)
    exact .inr ⟨s1, due, .full (Nat.pos_of_ne_zero fun none => addressed (UScalar.eq_of_val_eq none)) freedAt nextArp
      (ask_at_keeps_parts lm.mem ask).neighbours asked.due_eq⟩
  | @taken s1 _ count at_ p _ _ _ len place spot tail due =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq s1).symm.trans len)
    cases tail with
    | noCredit _ _ _ _ => exact .inr ⟨_, due, .same rfl⟩
    | @write _ rowsMut before n back put _ ready _ _ asRef read _ _ forget asMut write readyAt ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      rw [mem_nb_ref, ok.injEq] at asRef
      subst asRef
      obtain ⟨inside, here, wrote⟩ := nb_index_mut_bounds s1.neighbours p n put write
      obtain rfl := Option.some.inj ((nb_index_bounds s1.neighbours p before read).2.symm.trans here)
      obtain ⟨_, asked⟩ := ask_at_spec _ ready
      obtain rfl := Library.ok_inj (ask.symm.trans asked.run)
      obtain ⟨_, readyRun, value⟩ := ready_at_spec _ p
        (inside.trans_eq (tablePlaces_eq.mp (row_written_places write _)).1.symm)
      obtain rfl := Library.ok_inj (readyAt.symm.trans readyRun)
      have value := value _ ((congrArg (·[p.val]?) (wrote _)).trans (List.getElem?_set_self inside))
      refine .inr ⟨s1, due, .row here (by rw [(ask_at_keeps_parts lm.mem ask).neighbours]; exact wrote _)
        (fun young => ?_) (value ▸ asked.due_eq)⟩
      cases spot with
      | fresh _ offered _ => exact absurd young (place_not_resting (hclr due) le offered inside here)
      | own has _ =>
        obtain ⟨idx, post⟩ := neighbour_place (htab due) other
        obtain rfl := Library.ok_inj (post.run.symm.trans place)
        obtain ⟨m, there, used, -⟩ := post.found inside
        obtain rfl := Option.some.inj (there.symm.trans here)
        have started : startRow idx s1.neighbours.to_slice.len other m = m := ite_eq_right has
        exact ⟨used, by rw [lookupRow, started, pendingAt, ite_eq_right has]; rfl⟩

private theorem Waits4.resolve4 {other : U32} (waits : Waits4 a address t)
    (table : LinkCoherent a ∧ Distinct a) (cleared : EmptyCleared a.neighbours) (le : now.val ≤ t.val)
    (ran : Link.resolve4 lm.mem a now other = ok b) : Waits4 b address t := by
  rcases lookup_wrote table cleared le ran with rfl | ⟨s1, due, wrote⟩
  · exact waits
  · have waits1 : Waits4 s1 address t := by
      cases due with
      | skip => exact waits
      | fail _ r => exact waits.failDueArp le r
    cases wrote with
    | same same => exact same ▸ waits1
    | full _ _ _ rows _ => exact waits1.of_rows rows
    | row here wrote same _ => exact waits1.written here wrote (same ∘ .inr)

/-- What the wait is kept with: the table in order, and the wait itself while the clock has not passed `t`. -/
structure WaitsUntil (link : lm.State) (address : U32) (t : U64) : Prop where
  table : LinkCoherent link ∧ Distinct link
  cleared : EmptyCleared link.neighbours
  waits : link.now.val ≤ t.val → Waits4 link address t

/-- Every step of a call keeps the wait, but an ARP packet. -/
theorem waitsKeeper : Keeper (lm := lm) (WaitsUntil · address t) fun _ => False := by
  have clock (start : U64) : Keeper (lm := lm) fun s => start.val ≤ s.now.val :=
    clockKeeper (R := fun now => start.val ≤ now.val) fun _ le => le.trans (le_advancedNow _ _)
  exact {
    advance := fun {a now} _ h => ⟨neighbourReadyKeeper.advance trivial h.table, h.cleared,
      fun le => (h.waits ((le_advancedNow a.now now).trans le)).of_rows rfl⟩
    unch := fun h same step => ⟨neighbourReadyKeeper.unch h.table same step, emptyClearedKeeper.unch h.cleared same step,
      fun le => (h.waits (step.clock ▸ le)).of_rows same.1⟩
    dfs := fun {a b _ _} h ran => ⟨neighbourReadyKeeper.dfs h.table ran, emptyClearedKeeper.dfs h.cleared ran, fun le =>
      (h.waits (((clock a.now).dfs (Nat.le_refl _) ran).trans le)).of_rows (by
        cases (destination_for_send_effect lm.mem _ _ _).mp ran with
        | kept => rfl
        | remembered _ _ remember => cases (remember_neighbour_effect lm.mem _ _ _).mp remember; rfl)⟩
    resolve4 := fun {a _ _ _} h at_ ran => ⟨neighbourReadyKeeper.resolve4 h.table at_ ran, emptyClearedKeeper.resolve4 h.cleared at_ ran,
      fun le =>
        have before := ((clock a.now).resolve4 (Nat.le_refl _) at_ ran).trans le
        (h.waits before).resolve4 h.table h.cleared (at_.trans before) ran⟩
    requestHeader := fun {a b o} h ran => ⟨neighbourReadyKeeper.requestHeader h.table ran, emptyClearedKeeper.requestHeader h.cleared ran,
      fun le => by
        have before := ((clock a.now).requestHeader (Nat.le_refl _) ran).trans le
        cases (request_header_effect lm.mem a o b).mp ran with
        | early _ => exact h.waits before
        | scanned _ failed scan => exact ((h.waits before).failDueArp before failed).of_rows (by rw [scan.frame])⟩
    writeRequest := fun {a _ _ _} h ran => ⟨neighbourReadyKeeper.writeRequest h.table ran, emptyClearedKeeper.writeRequest h.cleared ran,
      fun le =>
        have before := ((clock a.now).writeRequest (Nat.le_refl _) ran).trans le
        (h.waits before).writeRequest before ran⟩
    failDueArp := fun {a _ _} h at_ ran => ⟨neighbourReadyKeeper.failDueArp h.table at_ ran, emptyClearedKeeper.failDueArp h.cleared at_ ran,
      fun le =>
        have before := ((clock a.now).failDueArp (Nat.le_refl _) at_ ran).trans le
        (h.waits before).failDueArp (at_.trans before) ran⟩
    arp := fun heard _ _ => heard.elim
    notice := fun took fewer h => ⟨neighbourReadyKeeper.notice took fewer h.table, h.cleared, h.waits⟩ }

/-- A frame that Link does not take itself keeps the wait. -/
theorem WaitsUntil.arrive {below : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (waits : WaitsUntil a address t) (ran : lm.takes.arrive a now below = ok (answer, b)) (more : answer ≠ .Done) :
    WaitsUntil b address t := by
  rcases arrive_passes ran more with rfl | advance
  · exact waits
  · exact waitsKeeper.advanced waits advance

end LinkLayerTop
