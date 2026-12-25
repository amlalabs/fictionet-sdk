import LinkLayer.Effect.ArrivePasses
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Table

/-! # How long a lookup is certain to wait

`Waits4 link address t`: until after `t` Link can give no answer about `address` by itself. Its row is
open and asks no more; or it has no row, and no row gives its place away.

Only an ARP packet can end the wait earlier. `waitsKeeper` says so for every step a call of Link is made
of, at a clock that has not passed `t`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {address : U32} {now t : U64} {old row : Neighbour}

/-- At `t` the last request of the row is less than a second old, or its lookup failed and it is held. -/
def RowStays (t : U64) (row : Neighbour) : Prop :=
  t.val < whenReady row.asked 1000 ∨ row.kept = .Empty ∧ t.val < row.until.val

/-- Until after `t` the open row of `address` asks no more, or `address` has no row and gets none. -/
def Waits4 (link : ArrayLink) (address : U32) (t : U64) : Prop :=
  (∃ row ∈ link.neighbours.val, isPending row.kept ∧ row.address = address ∧ t.val < whenReady row.asked 1000) ∨
    ∀ row ∈ link.neighbours.val, (row.kept ≠ .Empty → row.address ≠ address) ∧ RowStays t row

theorem Waits4.of_rows (waits : Waits4 a address t) (rows : b.neighbours = a.neighbours) : Waits4 b address t := by
  unfold Waits4
  rwa [rows]

/-- A row that may ask again by `t` does not stay, unless it is empty. -/
private theorem not_stays (used : old.kept ≠ .Empty) (spaced : spacedNow old.asked now = true)
    (le : now.val ≤ t.val) : ¬ RowStays t old := by
  have ready := (spacedNow_iff old.asked now).mp spaced
  rintro (young | ⟨empty, -⟩)
  · cases asked : old.asked <;> simp only [asked, whenReady] at ready young <;> omega
  · exact used empty

/-- One row written: a wait lasts if a row that stays is written only as an open one, for the same address and
with the same last request. -/
private theorem Waits4.written {i : Nat} (waits : Waits4 a address t) (here : a.neighbours.val[i]? = some old)
    (wrote : b.neighbours.val = a.neighbours.val.set i row)
    (same : RowStays t old → old.kept ≠ .Empty ∧ isPending row.kept ∧ row.address = old.address ∧
      row.asked = old.asked) : Waits4 b address t := by
  rcases waits with ⟨n, member, open_, named, young⟩ | all
  · obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
    have there : a.neighbours.val[j]? = some n := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
    by_cases this : i = j
    · subst this
      obtain rfl := Option.some.inj (there.symm.trans here)
      obtain ⟨-, opened, address_, asked⟩ := same (.inl young)
      exact .inl ⟨row, wrote ▸ List.mem_set inside row, opened, address_.trans named, asked ▸ young⟩
    · exact .inl ⟨n, List.mem_of_getElem? (wrote ▸ (List.getElem?_set_ne this).trans there), open_, named, young⟩
  · refine .inr fun n member => ?_
    rw [wrote] at member
    rcases List.mem_or_eq_of_mem_set member with before | rfl
    · exact all n before
    · obtain ⟨other, stays⟩ := all old (List.mem_of_getElem? here)
      obtain ⟨used, -, address_, asked⟩ := same stays
      exact ⟨fun _ => address_ ▸ other used, .inl (asked ▸ stays.resolve_right fun held => used held.1)⟩

private theorem Waits4.failDueArp (waits : Waits4 a address t) (le : now.val ≤ t.val)
    (ran : Link.fail_due_arp Mem a now = ok b) : Waits4 b address t := by
  refine fail_due_arp_preserves (P := fun s => Waits4 s address t)
    (fun before queue => before.of_rows (queue_up_keeps_parts Mem queue).neighbours)
    (fun {a at_ n put _ late} before here open_ write => ?_) waits ran
  exact before.written here ((LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write).2.2 _)
    fun stays => absurd stays (not_stays (isPending_ne_empty open_) late le)

private theorem Waits4.writeRequest {out out' : Slice U8} (waits : Waits4 a address t) (le : a.now.val ≤ t.val)
    (ran : Link.write_request Mem a out = ok (b, out')) : Waits4 b address t := by
  obtain ⟨at_, count, wanted, len, same, other⟩ := write_request_effect Mem ran
  obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
  by_cases last : at_ = 8#usize
  · rw [same last]; exact waits
  · obtain ⟨_, _, asMut, n, put, _, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
    rw [nb_len_8] at inside
    obtain ⟨_, found⟩ := wanted_spec a a.now
    obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
    obtain ⟨-, m, there, open_, -, -, spaced⟩ := found.found inside
    obtain rfl := Option.some.inj (there.symm.trans here)
    exact waits.written here (by rw [rows]; exact wrote _)
      fun stays => absurd stays (not_stays (isPending_ne_empty open_) ((spacedNow_iff m.asked a.now).mpr spaced) le)

/-- No place that a lookup gets at `now` stays until `t`. -/
private theorem place_not_stays (spaced : EmptySpacedAt a.neighbours a.now) (clock : a.now.val ≤ t.val)
    (le : now.val ≤ t.val) {p : Usize} (place : Link.place_for Mem a now .Ours = ok p) (inside : p.val < 8)
    (here : a.neighbours.val[p.val]? = some old) : ¬ RowStays t old := by
  obtain ⟨_, post⟩ := place_for_spec a now .Ours
  obtain rfl := Library.ok_inj (post.run.symm.trans place)
  obtain ⟨m, there, free⟩ := post.found inside
  obtain rfl := Option.some.inj (there.symm.trans here)
  have resolved {origin : Origin} (way : givesWay m origin now = true) : ¬ RowStays t m := by
    simp only [givesWay, Bool.and_eq_true] at way
    exact not_stays (fun empty => by simp [empty] at way) way.2 le
  rcases free with (⟨empty, unheld⟩ | ⟨-, ended, ready⟩) | way | ⟨-, way⟩
  · have young := spaced m (List.mem_of_getElem? there) empty
    rintro (last | ⟨-, held⟩)
    · cases asked : m.asked with
      | Never => simp [asked, whenReady] at last
      | At last_ => have := young last_ asked; simp only [asked, whenReady] at last; omega
    · simp [unheld] at held
  · rintro (last | ⟨-, held⟩)
    · cases asked : m.asked <;> simp only [asked, whenReady, retry_ms_eq] at ready last <;> scalar_tac
    · omega
  · exact resolved way
  · exact resolved way

private theorem Waits4.resolve4 {other : U32} (waits : Waits4 a address t)
    (table : LinkCoherent a ∧ Distinct a) (spaced : EmptySpacedAt a.neighbours a.now) (clock : a.now.val ≤ t.val)
    (le : now.val ≤ t.val) (ran : Link.resolve4 Mem a now other = ok b) : Waits4 b address t := by
  cases (resolve4_effect Mem a now other b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact waits
  | full _ _ _ _ _ _ _ _ _ ask => exact waits.of_rows (ask_at_keeps_parts Mem ask).neighbours
  | @taken count at_ p _ _ _ _ len place spot tail =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    cases tail with
    | noCredit _ _ _ _ => exact waits
    | @write _ rowsMut before n back put _ _ _ _ asRef read _ _ forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      rw [mem_nb_ref, ok.injEq] at asRef
      subst asRef
      obtain ⟨inside, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours p n put write
      obtain rfl := Option.some.inj ((LinkLayerResCap.slice_index_ok_bounds a.neighbours p before read).2.symm.trans here)
      rw [nb_len_8] at inside
      refine waits.written here (by rw [(ask_at_keeps_parts Mem ask).neighbours]; exact wrote _) fun stays => ?_
      cases spot with
      | fresh _ offered _ => exact absurd stays (place_not_stays spaced clock le offered inside here)
      | own has _ =>
        obtain ⟨idx, post⟩ := neighbour_place table other
        obtain rfl := Library.ok_inj (post.run.symm.trans place)
        obtain ⟨m, there, used, -⟩ := post.found inside
        obtain rfl := Option.some.inj (there.symm.trans here)
        have started : startRow idx 8#usize other m = m := ite_eq_right has
        exact ⟨used, lookupRow_pending .., (roundRow_address _ _).trans (congrArg (·.address) started),
          (roundRow_asked _ _).trans (congrArg (·.asked) started)⟩

/-- What the wait is kept with: the table in order, and the wait itself while the clock has not passed `t`. -/
structure WaitsUntil (link : ArrayLink) (address : U32) (t : U64) : Prop where
  table : LinkCoherent link ∧ Distinct link
  spaced : EmptySpacedAt link.neighbours link.now
  waits : link.now.val ≤ t.val → Waits4 link address t

/-- Every step of a call keeps the wait, but an ARP packet. -/
theorem waitsKeeper : Keeper (WaitsUntil · address t) fun _ => False := by
  have clock (start : U64) : Keeper fun s => start.val ≤ s.now.val :=
    clockKeeper (R := fun now => start.val ≤ now.val) fun on le => Nat.le_trans le on.not_back
  exact {
    unch := fun h same step => ⟨neighbourReadyKeeper.unch h.table same step, emptySpacedKeeper.unch h.spaced same step,
      fun le => (h.waits (step.clock.not_back.trans le)).of_rows same.1⟩
    dfs := fun {a b _ _} h ran => ⟨neighbourReadyKeeper.dfs h.table ran, emptySpacedKeeper.dfs h.spaced ran, fun le =>
      (h.waits (((clock a.now).dfs (Nat.le_refl _) ran).trans le)).of_rows (by
        cases (destination_for_send_effect Mem _ _ _).mp ran with
        | kept => rfl
        | remembered _ _ remember => cases (remember_neighbour_effect Mem _ _ _).mp remember; rfl)⟩
    resolve4 := fun {a _ _ _} h at_ ran => ⟨neighbourReadyKeeper.resolve4 h.table at_ ran, emptySpacedKeeper.resolve4 h.spaced at_ ran,
      fun le =>
        have before := ((clock a.now).resolve4 (Nat.le_refl _) at_ ran).trans le
        (h.waits before).resolve4 h.table h.spaced before (at_.trans before) ran⟩
    requestHeader := fun {a b o} h ran => ⟨neighbourReadyKeeper.requestHeader h.table ran, emptySpacedKeeper.requestHeader h.spaced ran,
      fun le => by
        have before := ((clock a.now).requestHeader (Nat.le_refl _) ran).trans le
        cases (request_header_effect Mem a o b).mp ran with
        | early _ => exact h.waits before
        | scanned _ failed scan => exact ((h.waits before).failDueArp before failed).of_rows (by rw [scan.frame])⟩
    writeRequest := fun {a _ _ _} h ran => ⟨neighbourReadyKeeper.writeRequest h.table ran, emptySpacedKeeper.writeRequest h.spaced ran,
      fun le =>
        have before := ((clock a.now).writeRequest (Nat.le_refl _) ran).trans le
        (h.waits before).writeRequest before ran⟩
    failDueArp := fun {a _ _} h at_ ran => ⟨neighbourReadyKeeper.failDueArp h.table at_ ran, emptySpacedKeeper.failDueArp h.spaced at_ ran,
      fun le =>
        have before := ((clock a.now).failDueArp (Nat.le_refl _) at_ ran).trans le
        (h.waits before).failDueArp (at_.trans before) ran⟩
    arp := fun heard _ _ => heard.elim
    notice := fun took fewer h => ⟨neighbourReadyKeeper.notice took fewer h.table, h.spaced, h.waits⟩ }

/-- A frame that Link does not take itself keeps the wait. -/
theorem WaitsUntil.arrive {below : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (waits : WaitsUntil a address t) (ran : linkTakes.arrive a now below = ok (answer, b)) (more : answer ≠ .Done) :
    WaitsUntil b address t := by
  rcases arrive_passes ran more with rfl | ⟨_, advance⟩
  · exact waits
  · exact waitsKeeper.step waits (advance_step_kept advance)

end LinkLayerTop
