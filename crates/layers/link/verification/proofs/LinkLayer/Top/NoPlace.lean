import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Top.LookupOwed

/-! # No row for an address, and no place for one

`NoPlaceUntil link address t`: at `t` a lookup of `address` found the table full. So it finds it as long as the clock
stands, whatever goes out meanwhile, and until Link's ARP timer goes, for the timer is set to the first time a row gives its
place away or is asked for again (`NoPlaceUntil.later`). Only an ARP packet ends that earlier (`noPlaceKeeper`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U32} {now t u : U64}

/-- While the clock is not past `t`, `n` holds its place, for another address: it rests until after `t`, or a request for it
has yet to go. It remembers a failure for no more than three seconds. -/
structure HoldsPlace (clock : Nat) (address : U32) (t : U64) (n : Neighbour) : Prop where
  other : n.kept ≠ .Empty → n.address ≠ address
  wanted : isPending n.kept → n.want = .Yes
  ends : HoldEnds clock 3000 n
  asked : isPending n.kept → 0 < n.sent.val → n.asked ≠ .Never
  rests : t.val < restsUntil n ∨ isPending n.kept ∧ n.sent.val < 3

/-- Each row holds its place, and the ARP timer goes no later than one has something to do. Where it goes at `t`, a request
is ready. -/
structure NoPlace (link : lm.State) (address : U32) (t : U64) : Prop where
  holds : ∀ n ∈ link.neighbours.val, HoldsPlace link.now.val address t n
  low : t.val < U64.max - 1
  timed : link.arp_due.val < U64.max
  rests : ∀ n ∈ link.neighbours.val, link.arp_due.val ≤ restsUntil n
  ready : link.arp_due.val ≤ t.val →
    link.now.val = t.val ∧ 0 < link.addresses_len.val ∧ ∃ n ∈ link.neighbours.val, restsUntil n ≤ t.val

namespace HoldsPlace

variable {clock later : Nat} {n : Neighbour}

theorem mono (holds : HoldsPlace clock address t n) (le : clock ≤ later) : HoldsPlace later address t n :=
  { holds with ends := holds.ends.imp_left (·.trans (Nat.add_le_add_right le _)) }

/-- The failure that its place remembers is over a second after its last request. -/
theorem rests_le (holds : HoldsPlace clock address t n) : restsUntil n ≤ whenReady n.asked 1000 := by
  unfold restsUntil arpRetryAt
  split
  · rename_i open_
    split
    · rename_i three
      cases asked : n.asked with
      | Never => exact absurd asked (holds.asked open_ (by omega))
      | At last =>
        have := holds.ends.2 open_ (by omega) last asked
        have := n.failed.until.hBounds
        simp only [whenReady]
        scalar_tac
    · exact le_rfl
  · exact le_rfl

/-- One that has something to do by `t` has a request to send. -/
theorem of_ready (holds : HoldsPlace clock address t n) (ready : restsUntil n ≤ t.val) :
    isPending n.kept ∧ n.sent.val < 3 ∧ whenReady n.asked 1000 ≤ t.val := by
  obtain ⟨open_, unspent⟩ := holds.rests.resolve_left ready.not_gt
  rw [restsUntil, ite_eq_left open_, arpRetryAt_of_unspent unspent.ne] at ready
  exact ⟨open_, unspent, ready⟩

/-- A lookup of its address. -/
theorem askedFor (holds : HoldsPlace clock address t n) (used : n.kept ≠ .Empty) :
    HoldsPlace clock address t (askedFor n) := by
  obtain ⟨other, -, ends, asked, rests⟩ := holds
  obtain ⟨-, named, as_long, -⟩ := askedFor_rests n
  refine ⟨fun _ => named ▸ other used, fun _ => rfl, ⟨?_, fun _ => ?_⟩, fun _ => ?_, as_long ▸ rests.imp_right ?_⟩ <;>
    unfold LinkLayerTop.askedFor roundRow <;> split
  exacts [ends.1, ends.1, ends.2 ‹_›, (absurd · (Nat.lt_irrefl _)), asked ‹_›, (absurd · (Nat.lt_irrefl _)), id,
    fun open_ => absurd open_.1 ‹_›]

/-- A request goes for it at `t`. -/
theorem request (holds : HoldsPlace clock address t n) (used : isPending n.kept) (unspent : n.sent.val < 3)
    (now_ : clock = t.val) (spaced : whenReady n.asked 1000 ≤ t.val) (low : t.val < U64.max - 1) {sent : U8}
    (counted : sent.val = n.sent.val + 1) :
    HoldsPlace clock address t { n with kept := .Unresolved, sent, asked := .At t } where
  other _ := holds.other fun empty => by rw [empty] at used; cases used
  wanted _ := holds.wanted used
  ends := ⟨holds.ends.1, fun _ _ last is => by
    cases is
    change n.failed.until.val + (sent.val - 1) * 1000 ≤ t.val + 3000
    rw [counted, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n.sent.val with none_ | some_
    · have := holds.ends.1; clear low; omega
    · cases asked : n.asked with
      | Never => exact absurd asked (holds.asked used some_)
      | At before =>
        have := holds.ends.2 used some_ before asked
        simp only [asked, whenReady] at spaced
        revert this spaced some_
        generalize n.failed.until.val = ends, n.sent.val = count, before.val = last
        omega⟩
  asked _ _ := nofun
  rests := .inl (by simp only [restsUntil, arpRetryAt, whenReady, isPending]; split_ifs <;> omega)

end HoldsPlace

/-- An open row goes on no later than it gives its place. -/
private theorem rests_until_free (n : Neighbour) : restsUntil n ≤ arpFreeAt n := by
  unfold restsUntil
  split
  · exact arpRetryAt_le_free ‹_›
  · rw [arpFreeAt, ite_eq_right ‹_›]

/-- A lookup that finds each place held sets the timer to when one has something to do. -/
theorem NoPlace.of_full {freed next : U64} (addressed : 0 < a.addresses_len.val) (freedAt : Link.freed_at lm.mem a = ok freed)
    (nextArp : Link.next_arp lm.mem a = ok next) (rows : b.neighbours = a.neighbours) (count : b.addresses_len = a.addresses_len)
    (due : b.arp_due.val = min (activeAt freed.val) next.val) (low : t.val < U64.max - 1)
    (holds : ∀ n ∈ b.neighbours.val, HoldsPlace b.now.val address t n)
    (clock : ∀ n ∈ b.neighbours.val, restsUntil n ≤ t.val → b.now.val = t.val) : NoPlace b address t := by
  unfold activeAt at due
  have timed : b.arp_due.val < U64.max := by omega
  have sooner : b.arp_due.val ≤ freed.val ∧ b.arp_due.val ≤ next.val := by omega
  have first : b.arp_due.val ≤ t.val → freed.val ≤ t.val ∨ next.val ≤ t.val := by omega
  obtain ⟨_, freedRun, least, free⟩ := freed_at_spec a
  obtain rfl := Library.ok_inj (freedAt.symm.trans freedRun)
  obtain ⟨_, nextRun, -, asks⟩ := next_arp_spec a
  obtain rfl := Library.ok_inj (nextArp.symm.trans nextRun)
  have ⟨below, reached⟩ := asks addressed
  rw [← rows] at least free below reached
  refine ⟨holds, low, timed, fun n member => ?_, fun soon => ?_⟩
  · by_cases open_ : isPending n.kept
    · rw [restsUntil, ite_eq_left open_]
      exact (sooner.2.trans (below n member open_ ((holds n member).wanted open_))).trans (activeAt_le _)
    · have := least n member
      rw [arpFreeAt, ite_eq_right open_] at this
      rw [restsUntil, ite_eq_right open_]
      exact sooner.1.trans this
  · suffices ∃ n ∈ b.neighbours.val, restsUntil n ≤ t.val from
      have ⟨n, member, ready⟩ := this
      ⟨clock n member ready, count ▸ addressed, this⟩
    rcases first soon with gone | gone
    · obtain ⟨-, never⟩ | ⟨n, member, first⟩ := free
      · exact absurd (never ▸ gone) (by omega)
      · exact ⟨n, member, (rests_until_free n).trans (first ▸ gone)⟩
    · obtain never | ⟨n, member, open_, -, value⟩ := reached
      · exact absurd (never ▸ gone) (by omega)
      · refine ⟨n, member, ?_⟩
        rw [value] at gone
        unfold activeAt at gone
        rw [restsUntil, ite_eq_left open_]
        omega

/-- No lookup is over, so none is ended. -/
private theorem NoPlace.fail_due_arp (none_ : NoPlace a address t) (le : now.val ≤ t.val)
    (ran : Link.fail_due_arp lm.mem a now = ok b) : b = a := by
  refine Library.ok_inj (ran.symm.trans (LinkDriven.fail_rest fun row member ⟨_, sent, late, over⟩ => ?_))
  have three : row.sent.val = 3 := by rw [sent, arp_attempts_eq]; rfl
  have rests := (none_.holds row member).rests.resolve_right fun open_ => open_.2.ne three
  exact not_resting (Library.ok_inj ((spaced_eq _ _).symm.trans late)) (fun _ _ => over) le rests

/-- A lookup finds the table as full, and sets the timer to no later than any row rests. -/
private theorem NoPlace.resolve4 {other : U32} (none_ : NoPlace a address t)
    (table : LinkCoherent a ∧ Distinct a) (cleared : EmptyCleared a.neighbours) (le : now.val ≤ t.val)
    (ran : Link.resolve4 lm.mem a now other = ok b) : NoPlace b address t := by
  have keeps := resolve4_keeps_parts ran
  have clock : b.now = a.now := keeps.now
  have count : b.addresses_len = a.addresses_len := keeps.addresses_len
  obtain rfl | ⟨mid, due, wrote⟩ := lookup_wrote table cleared le ran
  · exact none_
  obtain rfl : a = mid := by
    cases due with
    | skip => rfl
    | fail _ fail => exact (none_.fail_due_arp le fail).symm
  obtain ⟨holds, low, timed, rests, ready⟩ := none_
  cases wrote with
  | same same => exact same ▸ ⟨holds, low, timed, rests, ready⟩
  | full addressed freedAt nextArp rows due =>
    exact .of_full addressed freedAt nextArp rows count due low (by rw [rows, clock]; exact holds)
      fun n member soon => clock ▸ (ready ((rests n (rows ▸ member)).trans soon)).1
  | @row i old _ here wrote same due =>
    have member := List.mem_of_getElem? here
    obtain ⟨used, rfl⟩ := same ((holds old member).rests.symm.imp_left (·.1))
    obtain ⟨-, -, as_long, asked⟩ := askedFor_rests old
    have timer : b.arp_due.val = a.arp_due.val := by
      have := (rests old member).trans (holds old member).rests_le
      clear ready
      rw [asked] at due
      unfold activeAt at due
      omega
    have each {P : Neighbour → Prop} (kept : ∀ n ∈ a.neighbours.val, P n) (one : P (askedFor old)) :
        ∀ n ∈ b.neighbours.val, P n := by
      rw [wrote]
      exact fun n member => (List.mem_or_eq_of_mem_set member).elim (kept n) (· ▸ one)
    rw [← timer] at timed rests ready
    refine ⟨clock ▸ each holds ((holds old member).askedFor used), low, timed, each rests (as_long ▸ rests old member),
      fun soon => ?_⟩
    obtain ⟨now_, addressed, n, there, soon⟩ := ready soon
    obtain ⟨j, inside, at_⟩ := List.getElem_of_mem there
    refine ⟨clock ▸ now_, count ▸ addressed, ?_⟩
    rw [wrote]
    by_cases is : i = j
    · subst is
      obtain rfl := Option.some.inj (here.symm.trans (List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩))
      exact ⟨_, List.mem_set inside _, as_long ▸ soon⟩
    · exact ⟨n, List.mem_of_getElem? ((List.getElem?_set_ne is).trans (List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩)), soon⟩

/-- What it is kept with: the table in order, while the clock is not past `t`. -/
structure NoPlaceUntil (link : lm.State) (address : U32) (t : U64) : Prop where
  table : LinkCoherent link ∧ Distinct link
  cleared : EmptyCleared link.neighbours
  lacks : link.now.val ≤ t.val → NoPlace link address t

/-- Before the timer goes, it lasts until then. -/
theorem NoPlaceUntil.later (none_ : NoPlaceUntil a address t) (clock : a.now.val ≤ t.val) (early : u.val < a.arp_due.val) :
    NoPlaceUntil a address u :=
  ⟨none_.table, none_.cleared, fun _ =>
    have ⟨holds, _, timed, rests, _⟩ := none_.lacks clock
    ⟨fun n member => { holds n member with rests := .inl (early.trans_le (rests n member)) }, by omega, timed, rests,
      fun soon => absurd soon early.not_ge⟩⟩

theorem NoPlaceUntil.waits (none_ : NoPlaceUntil a address t) (clock : a.now.val ≤ t.val) (early : t.val < a.arp_due.val) :
    Waits4 a address t :=
  have none_ := none_.lacks clock
  .inr fun n member => ⟨(none_.holds n member).other, early.trans_le (none_.rests n member)⟩

/-- A step that leaves the rows and the timer, and moves the clock to no later than `t`. -/
theorem NoPlace.of_rows (none_ : NoPlace a address t) (rows : b.neighbours = a.neighbours) (timer : timerParts b = timerParts a)
    (clock : a.now.val ≤ b.now.val) (le : b.now.val ≤ t.val) : NoPlace b address t := by
  simp only [timerParts, addressParts, Prod.mk.injEq] at timer
  obtain ⟨holds, low, timed, rests, ready⟩ := none_
  refine ⟨fun n member => (holds n (rows ▸ member)).mono clock, low, timer.2 ▸ timed, by rwa [rows, timer.2], fun soon => ?_⟩
  obtain ⟨now_, addressed, some_⟩ := ready (timer.2 ▸ soon)
  exact ⟨by omega, timer.1.2 ▸ addressed, rows ▸ some_⟩

/-- A request that goes is written for a row that has one to send, and the timer goes to the next. -/
private theorem NoPlace.write_request {out out' : Slice U8} (none_ : NoPlace a address t) (le : a.now.val ≤ t.val)
    (ran : Link.write_request lm.mem a out = ok (true, b, out')) : NoPlace b address t := by
  obtain ⟨_, _, wanted, len, same, some_⟩ := write_request_effect lm.mem ran
  obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
  obtain ⟨at_, found⟩ := wanted_spec a a.now
  obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
  rcases found.idx_le.eq_or_lt with last | inside
  · rw [same (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact last))]; exact none_
  obtain ⟨⟨_, _, asMut, _, _, sent, index, write, counted⟩, rearmed, keeps⟩ :=
    some_ fun last => inside.ne ((congrArg UScalar.val last).trans (nb_slice_len _))
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
  obtain ⟨_, here, wrote⟩ := nb_index_mut_bounds _ _ _ _ index
  replace write := (congrArg (·.val) write).trans (wrote _)
  obtain ⟨addressed, n, there, open_, wants, unspent, spaced⟩ := found.found inside
  obtain rfl := Option.some.inj (there.symm.trans here)
  have member := List.mem_of_getElem? here
  obtain ⟨holds, low, -, rests, ready⟩ := none_
  have spaced : whenReady n.asked 1000 ≤ a.now.val := by
    cases asked : n.asked <;> simp only [asked, whenReady] at spaced ⊢ <;> omega
  have soon : restsUntil n ≤ t.val := by
    rw [restsUntil, ite_eq_left open_, arpRetryAt_of_unspent unspent.ne]; exact spaced.trans le
  have now_ : a.now = t := UScalar.eq_of_val_eq (ready ((rests n member).trans soon)).1
  have clock : b.now = t := keeps.now.trans now_
  rw [now_] at write spaced
  have holds : ∀ n ∈ b.neighbours.val, HoldsPlace b.now.val address t n := by
    rw [write, clock, ← now_]
    exact fun m there => (List.mem_or_eq_of_mem_set there).elim (now_ ▸ holds m) fun is =>
      is ▸ now_ ▸ (now_ ▸ holds n member).request open_ unspent rfl spaced low counted
  have count : b.addresses_len = a.addresses_len := keeps.addresses_len
  have some_ : 0 < b.neighbours.val.length := by rw [write, List.length_set]; exact Nat.zero_lt_of_lt inside
  have set := ArpRearmed.of_run (by exact some_) rearmed
  have free := set.free (count ▸ addressed) fun m there =>
    (holds m there).rests.symm.imp (fun open_ => ⟨open_.1, (holds m there).wanted open_.1⟩)
      fun late => clock ▸ late.trans_le (rests_until_free m)
  refine ⟨holds, low, ?_, fun m there => ?_, fun soon => ⟨congrArg _ clock, count ▸ addressed, ?_⟩⟩
  · have next := set.retry (count ▸ addressed) { n with kept := .Unresolved, sent, asked := .At t }
      (write.symm ▸ List.mem_set inside _) rfl wants
    unfold activeAt at next
    clear ready
    omega
  · by_cases waits : isPending m.kept
    · rw [restsUntil, ite_eq_left waits]
      exact (set.retry (count ▸ addressed) m there waits ((holds m there).wanted waits)).trans (activeAt_le _)
    · have := free m there
      rw [arpFreeAt, ite_eq_right waits] at this
      rwa [restsUntil, ite_eq_right waits]
  · have reached := set.reached
    unfold activeAt at reached
    rcases reached with never | ⟨m, there, ⟨waits, value⟩ | ⟨late, value⟩⟩
    · omega
    · exact ⟨m, there, by rw [restsUntil, ite_eq_left waits]; omega⟩
    · rw [clock] at late; omega

/-- With a request ready, or before the timer, the header of the next request changes nothing. -/
private theorem NoPlace.request_header {o} (none_ : NoPlace a address t) (le : a.now.val ≤ t.val)
    (ran : Link.request_header lm.mem a = ok (o, b)) : b = a := by
  cases (request_header_effect lm.mem a o b).mp ran with
  | early => rfl
  | scanned due fail scan =>
    cases none_.fail_due_arp le fail
    cases scan with
    | ready => rfl
    | idle wanted len missing =>
      obtain ⟨now_, addressed, n, member, soon⟩ := none_.ready ((Nat.le_of_not_lt due).trans le)
      have holds := none_.holds n member
      have low := none_.low
      obtain ⟨open_, unspent, spaced⟩ := holds.of_ready soon
      obtain ⟨_, found⟩ := wanted_spec a a.now
      obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
      obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
      obtain ⟨last, asked, late⟩ := (found.none_ready ((congrArg UScalar.val missing).trans (nb_slice_len _))).resolve_left
        addressed.ne' n member open_ (holds.wanted open_) unspent
      simp only [asked, whenReady] at spaced
      omega

/-- Every step of a call keeps it, but an ARP packet and a new address. -/
theorem noPlaceKeeper : Keeper (lm := lm) (NoPlaceUntil · address t) (fun _ => False) True False := by
  have clock (start : U64) : Keeper (lm := lm) fun s => start.val ≤ s.now.val :=
    clockKeeper (R := fun now => start.val ≤ now.val) fun _ le => le.trans (le_advancedNow _ _)
  exact {
    advance := fun {a now} _ h => ⟨neighbourReadyKeeper.advance trivial h.table, h.cleared, fun le =>
      have later := le_advancedNow a.now now
      (h.lacks (later.trans le)).of_rows rfl rfl later le⟩
    unch := fun h same step => ⟨neighbourReadyKeeper.unch h.table same (step.mono False.elim),
      emptyClearedKeeper.unch h.cleared same (step.mono False.elim), fun le =>
        (h.lacks (step.clock ▸ le)).of_rows same.1 (step.table.2.2.2.2.resolve_left id) step.clock.ge le⟩
    dfs := fun {a b _ _} h ran => ⟨neighbourReadyKeeper.dfs h.table ran, emptyClearedKeeper.dfs h.cleared ran, fun le => by
      have none_ := h.lacks (((clock a.now).dfs (Nat.le_refl _) ran).trans le)
      cases (destination_for_send_effect lm.mem _ _ _).mp ran with
      | kept => exact none_
      | remembered _ _ remember =>
        cases (remember_neighbour_effect lm.mem _ _ _).mp remember
        exact none_.of_rows rfl rfl le_rfl le⟩
    resolve4 := fun {a _ _ _} h at_ ran => ⟨neighbourReadyKeeper.resolve4 h.table at_ ran, emptyClearedKeeper.resolve4 h.cleared at_ ran,
      fun le =>
        have before := ((clock a.now).resolve4 (Nat.le_refl _) at_ ran).trans le
        (h.lacks before).resolve4 h.table h.cleared (at_.trans before) ran⟩
    requestHeader := fun {a b o} h ran => ⟨neighbourReadyKeeper.requestHeader h.table ran, emptyClearedKeeper.requestHeader h.cleared ran,
      fun le =>
        have before := ((clock a.now).requestHeader (Nat.le_refl _) ran).trans le
        (h.lacks before).request_header before ran ▸ h.lacks before⟩
    writeRequest := fun {a _ _ _} h ran => ⟨neighbourReadyKeeper.writeRequest h.table ran, emptyClearedKeeper.writeRequest h.cleared ran,
      fun le =>
        have before := ((clock a.now).writeRequest (Nat.le_refl _) ran).trans le
        (h.lacks before).write_request before ran⟩
    failDueArp := fun {a _ _} h at_ ran => ⟨neighbourReadyKeeper.failDueArp h.table at_ ran, emptyClearedKeeper.failDueArp h.cleared at_ ran,
      fun le =>
        have before := ((clock a.now).failDueArp (Nat.le_refl _) at_ ran).trans le
        (h.lacks before).fail_due_arp (at_.trans before) ran ▸ h.lacks before⟩
    arp := fun heard _ _ => heard.elim
    notice := fun took fewer h => ⟨neighbourReadyKeeper.notice took fewer h.table, h.cleared, fun le =>
      (h.lacks le).of_rows rfl rfl le_rfl le⟩ }

#print axioms noPlaceKeeper

end LinkLayerTop
