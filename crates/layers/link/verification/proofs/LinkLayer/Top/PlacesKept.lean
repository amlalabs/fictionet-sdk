import FictionetLayerLink.Groups.Link_takes_known
import LinkLayer.Inv.State.Awaits
import LinkLayer.Top.LooksUp6
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.TestsRest

/-! # A known neighbor keeps its place while other output goes first

After a pull at `now` no test of an address and no wait for the answer to a last probe is over (`PlacesRest.of_pull`). From
there on, every call of the sending side at `now` leaves a neighbor its place in the Neighbor Cache, and its link address,
as long as the host has an address to ask from (`PlacesKept`). `want` does so where `takes_known` answers that the
lookup takes the place of no known neighbor (`PlacesKept.want`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c : lm.State} {now : U64} {slot : Nat} {row new : nd.Neighbour6} {looks : Prop}

/-- An address has one entry, a lookup that failed left no link address, and at `now` no last probe waited its time. -/
structure RowsRest (now : U64) (a : lm.State) : Prop where
  distinct : CacheNodup a
  cold : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → row.entry.reach = .Incomplete
  probes : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.entry.reach = .Probe → ranOut a.nd now row = true →
    row.sent < nd.MAX_UNICAST_SOLICIT
  probeIdle : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.entry.reach = .Probe → row.want_ns = .Nothing →
    ranOut a.nd now row = false
  timely : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.entry.reach ≠ .Incomplete →
    Unsendable a now row → nd.Nd.has_tentative lm.mem a.nd = ok false

theorem Tested.same {t : Nat} (tested : Tested a t) (tests : testParts b = testParts a) : Tested b t := by
  simp only [testParts, Prod.mk.injEq] at tests
  obtain ⟨-, rows, count, retrans, -⟩ := tests
  unfold Tested
  rw [rows, count, retrans]
  exact tested

theorem NoneAsks.same (none_ : NoneAsks a.nd) (own : b.nd.own = a.nd.own) (count : b.nd.own_len = a.nd.own_len) :
    NoneAsks b.nd := by
  obtain ⟨source, untested⟩ := none_
  constructor
  · simpa only [nd.Nd.assigned_source, nd.Nd.owned, own, count] using source
  · simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, count] using untested

theorem NoneAsks.tests (none_ : NoneAsks a.nd) (tests : testParts b = testParts a) : NoneAsks b.nd := by
  simp only [testParts, Prod.mk.injEq] at tests
  exact none_.same tests.2.1 tests.2.2.1

/-- Writing one own address with the same state preserves `has_tentative`. -/
theorem has_tentative_written {old own : nd.Own} (ready : LinkReady a)
    (read : a.nd.own.val[slot]? = some old) (write : b.nd.own.val = a.nd.own.val.set slot own) (state : own.state = old.state)
    (keeps : LinkRecord.Keeps [.ndOwn, .due] a b) :
    nd.Nd.has_tentative lm.mem b.nd = nd.Nd.has_tentative lm.mem a.nd := by
  have few : b.nd.own_len.val ≤ 4 := keeps.nd_own_len ▸ ready.own_len
  obtain ⟨tb, runb, isb⟩ := has_tentative_spec b.nd few
  obtain ⟨ta, runa, isa⟩ := has_tentative_spec a.nd ready.own_len
  rw [runb, runa, ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [isb, isa]
  constructor <;> rintro ⟨own', member, tentative⟩
  · obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
    rw [keeps.nd_own_len, write, List.take_set, List.getElem?_set] at at_
    split at at_
    · split at at_
      · cases at_
        exact ⟨old, List.mem_of_getElem? (i := slot) (by rw [List.getElem?_take_of_lt (by simp_all), read]), state ▸ tentative⟩
      · cases at_
    · exact ⟨own', List.mem_of_getElem? at_, tentative⟩
  · obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
    have hlt : j < a.nd.own_len.val := by rw [List.length_take] at inside; omega
    have hget : (a.nd.own.val.take a.nd.own_len.val)[j]? = some own' :=
      List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
    by_cases hjs : slot = j
    · subst hjs
      rw [List.getElem?_take_of_lt hlt, read, Option.some.injEq] at hget
      subst hget
      exact ⟨own, List.mem_of_getElem? (i := slot) (by
        rw [keeps.nd_own_len, write, List.take_set, List.getElem?_set_self (by rw [List.length_take]; have := (List.getElem?_eq_some_iff.mp read).1; omega)]),
        state.symm ▸ tentative⟩
    · exact ⟨own', List.mem_of_getElem? (i := j) (by
        rw [keeps.nd_own_len, write, List.take_set, List.getElem?_set_ne hjs]; exact hget), tentative⟩

/-- One address written, in the same state. -/
theorem NoneAsks.written {old own : nd.Own} (none_ : NoneAsks a.nd) (ready : LinkReady a)
    (read : a.nd.own.val[slot]? = some old) (write : b.nd.own.val = a.nd.own.val.set slot own) (state : own.state = old.state)
    (named : own.address = old.address) (anycast : own.anycast = old.anycast)
    (keeps : LinkRecord.Keeps [.ndOwn, .due] a b) : NoneAsks b.nd := by
  have few : b.nd.own_len.val ≤ 4 := keeps.nd_own_len ▸ ready.own_len
  constructor
  · have source := Library.ok_inj ((assigned_source_eq a.nd ready.own_len).symm.trans none_.source)
    rw [assigned_source_eq b.nd few,
      of_decide_eq_true ((own_row_source read write state named anycast keeps).trans (decide_eq_true source))]
  · rw [has_tentative_written ready read write state keeps]; exact none_.untested

theorem unsendable_written {old own : nd.Own} (ready : LinkReady a)
    (read : a.nd.own.val[slot]? = some old) (write : b.nd.own.val = a.nd.own.val.set slot own) (state : own.state = old.state)
    (named : own.address = old.address) (anycast : own.anycast = old.anycast)
    (keeps : LinkRecord.Keeps [.ndOwn, .due] a b) {row : nd.Neighbour6}
    (ends : Unsendable b now row) : Unsendable a now row := by
  have few : b.nd.own_len.val ≤ 4 := keeps.nd_own_len ▸ ready.own_len
  have htent := has_tentative_written ready read write state keeps
  have hsrc : nd.Nd.assigned_source lm.mem a.nd = ok 0#u128 := by
    have sb := Library.ok_inj ((assigned_source_eq b.nd few).symm.trans ends.source)
    rw [assigned_source_eq a.nd ready.own_len,
      of_decide_eq_true ((own_row_source read write state named anycast keeps).symm.trans (decide_eq_true sb))]
  exact ⟨ends.wants, hsrc, by simpa only [discovery.Link.ns_ready, keeps.nd_retrans_ms] using ends.spaced,
    ends.due.imp (fun h => htent ▸ h) (fun ⟨h, hle⟩ => ⟨htent ▸ h, by rwa [keeps.nd_retrans_ms] at hle⟩)⟩

/-- Before Link's timer, no row is unsendable. -/
theorem not_unsendable_of_early {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (early : now.val < a.due.val) (member : row ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) :
    ¬ Unsendable a now row := by
  intro ends
  have bound := (inv.due_bound.2.2.1 row member some_).2 ends.wants
  obtain ⟨tested, run, is⟩ := has_tentative_spec a.nd inv.own_len_le
  have hwr_le : whenReady row.ns_spaced_from a.nd.retrans_ms.val ≤ now.val := by
    cases hsp : row.ns_spaced_from with
    | Never => simp [whenReady]
    | At t =>
      have hsp' := ends.spaced
      rw [LinkLayerNdWire.ns_ready_spec, hsp, ok.injEq, decide_eq_true_eq] at hsp'
      simp only [whenReady]; omega
  rcases ends.due with untested | ⟨ht, elapsed⟩
  · obtain rfl := Library.ok_inj (untested.symm.trans run)
    have noWaits : ¬ awaitsTest a.nd := fun w => Bool.false_ne_true (is.mpr w.2)
    rw [nsDueAt_sends noWaits] at bound
    have hle := bound.trans (activeAt_le _)
    omega
  · obtain rfl := Library.ok_inj (ht.symm.trans run)
    have waits : awaitsTest a.nd :=
      ⟨Library.ok_inj ((assigned_source_eq a.nd inv.own_len_le).symm.trans ends.source), is.mp rfl⟩
    rw [nsDueAt_awaits waits] at bound
    have hle := bound.trans (activeAt_le _)
    unfold unsendableTentativeAt at hle
    omega

namespace RowsRest

theorem same (rests : RowsRest now a) (cache : b.nd.cache = a.nd.cache) (retrans : b.nd.retrans_ms = a.nd.retrans_ms)
    (unsendable : ∀ row, Unsendable b now row → Unsendable a now row)
    (untested : nd.Nd.has_tentative lm.mem a.nd = ok false → nd.Nd.has_tentative lm.mem b.nd = ok false) :
    RowsRest now b where
  distinct := by unfold CacheNodup; rw [cache]; exact rests.distinct
  cold := cache ▸ rests.cold
  probes row member some_ probes out := rests.probes row (cache ▸ member) some_ probes (by
    simpa only [ranOut, lasts, probes, retrans] using out)
  probeIdle row member some_ probes idle := by
    simpa only [ranOut, lasts, probes, retrans] using rests.probeIdle row (cache ▸ member) some_ probes idle
  timely row member some_ known ends :=
    untested (rests.timely row (cache ▸ member) some_ known (unsendable row ends))

/-- One entry written. -/
theorem set (rests : RowsRest now a) (write : b.nd.cache.val = a.nd.cache.val.set slot new) (distinct : CacheNodup b)
    (retrans : b.nd.retrans_ms = a.nd.retrans_ms)
    (unsendable : ∀ row, Unsendable b now row → Unsendable a now row)
    (untested : nd.Nd.has_tentative lm.mem a.nd = ok false → nd.Nd.has_tentative lm.mem b.nd = ok false)
    (cold : new.address ≠ 0#u128 → new.failed = true → new.entry.reach = .Incomplete)
    (probes : new.address ≠ 0#u128 → new.entry.reach = .Probe → new.since = now)
    (timelyNew : new.address ≠ 0#u128 → new.entry.reach ≠ .Incomplete → Unsendable b now new →
      nd.Nd.has_tentative lm.mem b.nd = ok false)
    (wait : 0 < a.nd.retrans_ms.val) : RowsRest now b := by
  refine ⟨distinct, fun row member some_ failed => ?_, fun row member some_ probe out => ?_,
    fun row member some_ probe idle => ?_, fun row member some_ known ends => ?_⟩ <;> rw [write] at member <;>
    rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact rests.cold row old some_ failed
  · exact cold some_ failed
  · exact rests.probes row old some_ probe (by simpa only [ranOut, lasts, probe, retrans] using out)
  · simp only [ranOut, lasts, probe, probes some_ probe, retrans, Option.any_some, decide_eq_true_eq] at out
    omega
  · simpa only [ranOut, lasts, probe, retrans] using rests.probeIdle row old some_ probe idle
  · simp only [ranOut, lasts, probe, probes some_ probe, retrans, Option.any_some, decide_eq_false_iff_not]
    omega
  · exact untested (rests.timely row old some_ known (unsendable row ends))
  · exact timelyNew some_ known ends

/-- The other entries stay where one is written. -/
private theorem resolved_set {address : U128} (read : a.nd.cache.val[slot]? = some row)
    (write : b.nd.cache.val = a.nd.cache.val.set slot new) (held : Resolved6 a address)
    (stays : row.address = address → row.entry.reach ≠ .Incomplete → new.address = address ∧ new.entry.reach ≠ .Incomplete) :
    Resolved6 b address := by
  obtain ⟨some_, other, member, named, known⟩ := held
  obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
  have there : a.nd.cache.val[j]? = some other := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
  by_cases is : slot = j
  · subst is
    obtain rfl := Option.some.inj (there.symm.trans read)
    exact ⟨some_, new, by rw [write]; exact List.mem_set inside new, stays named known⟩
  · exact ⟨some_, other, List.mem_of_getElem? (i := j) (by rw [write, List.getElem?_set_ne is]; exact there), named, known⟩

/-- By Link's invariant, where no entry that owes no solicitation waited its time as a last probe. -/
private theorem of_inv {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (quiet : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = false → row.want_ns = .Nothing →
      row.entry.reach = .Probe → now.val < row.since.val + a.nd.retrans_ms.val)
    (unsendable : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.entry.reach ≠ .Incomplete →
      Unsendable a now row → nd.Nd.has_tentative lm.mem a.nd = ok false) : RowsRest now a where
  distinct := inv.cache_nodup
  cold row member some_ failed := (inv.cache_failed row member some_ failed).1
  probes row member some_ probe out := by
    have live : row.failed = false := Bool.eq_false_iff.mpr fun failed => by
      have := (inv.cache_failed row member some_ failed).1
      rw [probe] at this
      cases this
    by_cases owes : row.want_ns = .Nothing
    · have := quiet row member some_ live owes probe
      simp only [ranOut, lasts, probe, Option.any_some, decide_eq_true_eq] at out
      omega
    · have := ((inv.cache_fields row member some_).want_ns_sent owes).1
      rw [max_unicast_solicit_eq]
      exact this
  probeIdle row member some_ probe idle := by
    have live : row.failed = false := Bool.eq_false_iff.mpr fun failed => by
      have := (inv.cache_failed row member some_ failed).1
      rw [probe] at this
      cases this
    have := quiet row member some_ live idle probe
    simp only [ranOut, lasts, probe, Option.any_some, decide_eq_false_iff_not]
    omega
  timely := unsendable

/-- Before Link's timer. -/
theorem of_early {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (early : now.val < a.due.val) : RowsRest now a :=
  of_inv inv
    (fun row member some_ live owes probe => by
      have due := early.trans_le (inv.due_bound.2.2.1 row member some_).1
      rw [(inv.cache_fields row member some_).deadline_eq live] at due
      simp only [cacheDeadline, probe, owes] at due
      exact due.trans_le (activeAt_le _))
    (fun row member some_ _ ends => absurd ends (not_unsendable_of_early inv early member some_))

/-- One step at `now`. -/
theorem step (rests : RowsRest now a) (ready : LinkReady a) (step : CacheStep now a b)
    (tells : TellsNone a b) :
    RowsRest now b ∧ ∀ address, Resolved6 a address → Resolved6 b address ∨ NoneAsks a.nd := by
  have parts := tells.tests
  simp only [testParts, Prod.mk.injEq] at parts
  obtain ⟨-, own, len, retrans, -⟩ := parts
  have uns : ∀ row, Unsendable b now row → Unsendable a now row :=
    fun _ e => e.of_same own.symm len.symm retrans.symm
  have unt : nd.Nd.has_tentative lm.mem a.nd = ok false → nd.Nd.has_tentative lm.mem b.nd = ok false :=
    fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using h
  have distinct := step.distinct rests.distinct
  cases step with
  | same cache => exact ⟨rests.same cache retrans uns unt, fun _ held => .inl (by unfold Resolved6; rwa [cache])⟩
  | @row slot row new read write goes =>
    have member := List.mem_of_getElem? read
    cases goes with
    | stays named known since cold _ base =>
      have cold (some_ : new.address ≠ 0#u128) (failed : new.failed = true) : new.entry.reach = .Incomplete :=
        known.mp ((cold failed).elim (rests.cold row member (named ▸ some_)) (·.2.1.1))
      refine ⟨rests.set write distinct retrans uns unt cold (fun some_ probe => since (Bool.eq_false_iff.mpr fun failed => by
          rw [cold some_ failed] at probe; cases probe)) (fun some_ notInc ends => ?_) ready.retrans,
        fun address held => .inl (resolved_set read write held fun is looks => ⟨named.trans is, mt known.mpr looks⟩)⟩
      rcases ends.due with untested | ⟨tested, elapsed⟩
      · exact untested
      · have live : new.failed = false := Bool.eq_false_iff.mpr fun failed => notInc (cold some_ failed)
        have hwait_pos : 0 < unsendableWaitVal b.nd.retrans_ms.val := by
          unfold unsendableWaitVal
          have := ready.retrans
          have hu : 0 < U64.max := by simp [U64.max, U64.numBits]
          rw [retrans]; omega
        rcases base ends.wants live with h0 | ⟨hsent, hsp, hout, hreach⟩
        · have hbase : unsendableBaseVal new = now.val := by
            unfold unsendableBaseVal; simp [h0, since live]
          omega
        · have hprobe : row.entry.reach = .Probe := hreach.resolve_left (mt known.mp notInc)
          by_cases hrow0 : row.want_ns = .Nothing
          · exact absurd hout (by simp [rests.probeIdle row member (named ▸ some_) hprobe hrow0])
          · by_cases hs0 : new.sent = 0#u8
            · have hbase : unsendableBaseVal new = now.val := by
                unfold unsendableBaseVal; simp [hs0, since live]
              omega
            · have hpos_new : 0 < new.sent.val := by
                have : new.sent.val ≠ 0 := fun h => hs0 (UScalar.eq_of_val_eq h); omega
              have hpos_row : 0 < row.sent.val := by rw [← hsent]; exact hpos_new
              cases hnsf : row.ns_spaced_from with
              | Never =>
                have hbase : unsendableBaseVal new = now.val := by
                  unfold unsendableBaseVal; simp [hpos_new, hsp, hnsf, since live]
                omega
              | At t0 =>
                have hbase_eq : unsendableBaseVal row = unsendableBaseVal new := by
                  unfold unsendableBaseVal; simp [hpos_new, hpos_row, hsp, hnsf]
                have hends_a : Unsendable a now row :=
                  ⟨hrow0, by simpa only [nd.Nd.assigned_source, nd.Nd.owned, own, len] using ends.source,
                    by simpa only [discovery.Link.ns_ready, retrans, hsp] using ends.spaced,
                    .inr ⟨by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using tested, by
                      rw [hbase_eq, ← retrans]; exact elapsed⟩⟩
                exact unt (rests.timely row member (named ▸ some_) (mt known.mp notInc) hends_a)
    | goes some_row empty why =>
      have none_ : new.address = 0#u128 ∧ new.entry.reach = .Incomplete := by rw [empty, no_neighbour6_eq]; exact ⟨rfl, rfl⟩
      refine ⟨rests.set write distinct retrans uns unt (fun some_ => absurd none_.1 some_) (fun some_ => absurd none_.1 some_)
        (fun some_ => absurd none_.1 some_) ready.retrans, fun address held => ?_⟩
      have some_ := held.1
      rcases why with failed | ⟨out, probe, spent⟩ | none_
      · exact .inl (resolved_set read write held fun is looks => absurd (rests.cold row member (is ▸ some_) failed) looks)
      · exact .inl (resolved_set read write held fun is _ => absurd (rests.probes row member (is ▸ some_) probe out) spent)
      · by_cases hinc : row.entry.reach = .Incomplete
        · exact .inl (resolved_set read write held fun _ known => absurd hinc known)
        · exact .inr ⟨none_.source, rests.timely row member some_row hinc none_⟩

/-- Any number of them, while no test of an address is over. -/
private theorem steps (rests : RowsRest now a) (ready : LinkReady a) (tested : Tested a now.val) (steps : CacheSteps now a b) :
    TellsNone a b ∧ RowsRest now b ∧ ∀ address, Resolved6 a address → Resolved6 b address ∨ NoneAsks b.nd := by
  induction steps with
  | refl => exact ⟨.refl a, rests, fun _ => .inl⟩
  | @tail mid next _ last ih =>
    obtain ⟨tells, rests, held⟩ := ih
    have ready := tells.kept.ready ready
    have tells' := last.2.2 ready (tested.same tells.tests)
    have ⟨rests, held'⟩ := rests.step ready last.2.1 tells'
    exact ⟨tells.trans tells', rests, fun address there =>
      ((held address there).elim (held' address) .inr).imp_right (·.tests tells'.tests)⟩

end RowsRest

/-- At `now` no test of an address and no wait for the answer to a last probe is over. -/
structure PlacesRest (now : U64) (a : lm.State) : Prop where
  tests : TestsRest now True a
  rows : RowsRest (advancedNow a.now now) a

/-- The limit of a received frame is no matter of these. -/
theorem PlacesRest.any_limit {limit : Usize} : PlacesRest now (LinkLayerTop.limited limit a) ↔ PlacesRest now a := by
  rw [LinkLayerTop.limited]
  constructor <;> exact fun rests => ⟨rests.tests.unread, rests.rows.same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id⟩

/-- They are not over at `b`, and a neighbor whose link address Link had at `a` has it at `b`, or the host has no address left
to ask from and tests none. -/
structure PlacesKept (now : U64) (a b : lm.State) : Prop extends PlacesRest now b where
  known : ∀ address, Resolved6 a address → Resolved6 b address ∨ NoneAsks b.nd

namespace PlacesKept

theorem refl (rests : PlacesRest now a) : PlacesKept now a a := ⟨rests, fun _ => .inl⟩

/-- **An IPv6 hop that Link answers `Later` for at `b`** had no link address at `a`. -/
theorem later (kept : PlacesKept now a b) {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header b request = ok (.Later, c)) :
    ¬ Resolved6 a (core.num.U128.from_be_bytes hop) := fun known =>
  (kept.known _ known).elim (later_looks kept.rows.distinct kept.rows.cold to_ later).2 (later_asks to_ later)

/-- A step that leaves the cache, and whether there is an address to ask from. -/
private theorem same (kept : PlacesKept now a b) (tests : TestsRest now True c) (clock : c.now = b.now)
    (cache : c.nd.cache = b.nd.cache) (retrans : c.nd.retrans_ms = b.nd.retrans_ms)
    (unsendable : ∀ row, Unsendable c (advancedNow b.now now) row → Unsendable b (advancedNow b.now now) row)
    (untested : nd.Nd.has_tentative lm.mem b.nd = ok false → nd.Nd.has_tentative lm.mem c.nd = ok false)
    (asks : NoneAsks b.nd → NoneAsks c.nd) :
    PlacesKept now a c :=
  ⟨⟨tests, clock ▸ kept.rows.same cache retrans unsendable untested⟩, fun address held =>
    (kept.known address held).imp (by unfold Resolved6; rw [cache]; exact id) asks⟩

private theorem run (kept : PlacesKept now a b) (reached : min now.val (U64.max - 1) ≤ b.now.val) (tests : TestsRest now True c)
    (steps : CacheSteps b.now b c) : PlacesKept now a c := by
  have at_ : advancedNow b.now now = b.now := congrArg (·.now) (advancedLink_at reached)
  have tested := kept.tests.tested
  rw [callClock, Nat.max_eq_right reached] at tested
  obtain ⟨tells, rests, held⟩ := (at_ ▸ kept.rows).steps kept.tests.ready tested steps
  refine ⟨⟨tests, by rw [tells.kept.clock, at_]; exact rests⟩, fun address there => ?_⟩
  exact (kept.known address there).elim (held address) (.inr <| ·.tests tells.tests)

/-- Where `takes_known` answers no, the entry that a lookup replaces has no link address. -/
private theorem _root_.LinkLayerTop.LookupTakes.victim_unresolved {hop : Std.Array U8 16#usize} {slot : Usize} {early : U64}
    (takes : LookupTakes now { b with now := early } c (core.num.U128.from_be_bytes hop) slot row new)
    (unknown : Link.takes_known lm.mem b (.V6 hop) = ok false) : nd.Nd.resolved lm.mem b.nd row.address = ok none := by
  obtain ⟨claim, claimed, victim⟩ := takes.victim
  replace claimed : discovery.Link.claim_of lm.mem b (core.num.U128.from_be_bytes hop) .Multicast = ok claim := claimed
  have inside : slot.val < b.nd.cache.val.length := (List.getElem?_eq_some_iff.mp takes.read).1
  obtain ⟨found, index, value⟩ := Library.ok_of_spec (Slice.index_usize_spec b.nd.cache.to_slice slot
    (by simpa [cache_slice_val] using inside))
  obtain rfl : found = row := by simpa [cache_slice_val, value] using (List.getElem?_eq_some_iff.mp takes.read).2
  obtain ⟨link, resolved, -⟩ := resolved_spec b.nd found.address
  simp only [Link.takes_known, lift, Std.bind_ok, discovery.Link.takes_known6, cache_len_eq,
    show nd.Nd.place lm.mem b.nd _ = _ from takes.absent, claimed, show nd.Nd.victim lm.mem b.nd claim = ok slot from victim] at unknown
  rw [ite_eq_right (lt_irrefl _), ite_eq_left (show slot < b.nd.cache.to_slice.len by simpa using inside),
    show lm.neighbours6Ref.as_ref b.nd.cache = _ from lm.neighbours6_ref _, Std.bind_ok, index, Std.bind_ok,
    resolved, Std.bind_ok] at unknown
  cases link with
  | none => exact resolved
  | some => exact nomatch Library.ok_inj unknown

/-- What a pull does after its timers leaves the cache, and whether there is an address to ask from. -/
private theorem pulled {answer} (run : Link.pull_owed lm.mem a now = ok (answer, b)) : ∃ timed mid, Swept lm.mem a now timed mid ∧
    b.now = mid.now ∧ b.nd.cache = mid.nd.cache ∧ b.nd.own = mid.nd.own ∧ b.nd.own_len = mid.nd.own_len ∧
      b.nd.retrans_ms = mid.nd.retrans_ms ∧ (NoneAsks mid.nd → NoneAsks b.nd) := by
  cases (pull_owed_effect lm.mem _ _ _ _).mp run with
  | nothing passes => exact ⟨_, _, passes, rfl, rfl, rfl, rfl, rfl, id⟩
  | up =>
    obtain ⟨_, _, _, popped, passes, -, -, tells, cache, -, nd, clock, -⟩ := pull_owed_up run
    have parts := tells.tests
    simp only [testParts, Prod.mk.injEq] at parts
    exact ⟨_, _, passes, parts.1.trans clock, cache.trans (by rw [nd]), parts.2.1.trans (by rw [nd]),
      parts.2.2.1.trans (by rw [nd]), parts.2.2.2.1.trans (by rw [nd]),
      fun none_ => (none_.same (by rw [nd]) (by rw [nd])).tests tells.tests⟩

/-- **Every call of the sending side but a lookup** keeps the places. -/
theorem keeper : SendKeeperIf False now (PlacesKept now a) where
  advance {s} kept := by
    refine ⟨⟨kept.tests.advance, ?_⟩, kept.known⟩
    have at_ : advancedNow (advancedLink s now).now now = advancedNow s.now now :=
      congrArg (·.now) (advancedLink_at (advancedLink_reaches s now))
    rw [at_]
    exact kept.rows.same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id
  dfs {b _ _ _} kept ran := by
    have tests := testsRestKeeper.dfs kept.tests ran
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact kept
    | remembered _ _ remember =>
      cases (remember_neighbour_effect lm.mem _ _ _).mp remember
      exact kept.same tests rfl rfl rfl (fun _ e => e.of_same rfl rfl rfl) id (·.same rfl rfl)
  step {b _} reached kept step := by
    have tests := testsRestKeeper.step reached kept.tests step.any
    rcases step.quiet_or_nd with step | ⟨nd, clock⟩
    · rcases step.cache kept.rows.distinct with cache | steps | asked
      · rcases kept.tests.tests_step reached step.any with tells | ⟨-, keeps, read, write, state, named, anycast, -⟩
        · have parts := tells.tests
          simp only [testParts, Prod.mk.injEq] at parts
          exact kept.same tests parts.1 cache parts.2.2.2.1
            (fun _ e => e.of_same parts.2.1.symm parts.2.2.1.symm parts.2.2.2.1.symm)
            (fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, parts.2.1, parts.2.2.1] using h)
            (·.tests tells.tests)
        · exact kept.same tests keeps.now cache keeps.nd_retrans_ms
            (fun _ e => unsendable_written kept.tests.ready read write state named anycast keeps e)
            (fun h => by rw [has_tentative_written kept.tests.ready read write state keeps]; exact h)
            (·.written kept.tests.ready read write state named anycast keeps)
      · exact kept.run reached tests steps
      · exact asked.elim
    · exact kept.same tests clock (by rw [nd]) (by rw [nd])
        (fun _ e => e.of_same (by rw [nd]) (by rw [nd]) (by rw [nd]))
        (fun h => by rw [nd]; exact h) (nd ▸ id)

/-- **A lookup** keeps the places before Link's timer, where it takes the place of no known neighbor. -/
theorem want {request} (kept : PlacesKept now a b) (early : advancedNow b.now now < b.due)
    (unknown : Link.takes_known lm.mem b request.next_hop = ok false) (run : lm.layer.want b now request = ok c) :
    PlacesKept now a c := by
  by_cases looks : b.medium = .Ethernet ∧ ∃ hop, request.next_hop = .V6 hop
  swap
  · exact want_preserves keeper kept run fun ethernet hop to_ => looks ⟨ethernet, hop, to_⟩
  obtain ⟨ethernet, hop, to_⟩ := looks
  have tests := kept.tests.want run
  replace kept := keeper.advance kept
  rw [want_v6_eq ethernet to_] at run
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact kept
  rw [ite_eq_right (show ¬ advancedNow b.now now ≥ b.due from not_le.mpr early)] at timers
  obtain rfl := Library.ok_inj timers
  rcases resolve6_now_takes look with rfl | ⟨slot, row, new, takes⟩
  · exact kept
  have rows := kept.rows
  have member := List.mem_of_getElem? takes.read
  have cold (some_ : row.address ≠ 0#u128) : row.entry.reach = .Incomplete :=
    looks_of_unresolved rows.distinct rows.cold member some_ (takes.victim_unresolved (to_ ▸ unknown))
  have parts := takes.tells.tests
  simp only [testParts, Prod.mk.injEq] at parts
  refine ⟨⟨tests, parts.1 ▸ rows.set takes.write (takes.distinct rows.distinct) parts.2.2.2.1
    (fun _ e => e.of_same parts.2.1.symm parts.2.2.1.symm parts.2.2.2.1.symm)
    (fun h => by
      have hnd_adv : (advancedLink b now).nd = b.nd := rfl
      rw [hnd_adv] at h
      simpa only [nd.Nd.has_tentative, nd.Nd.owned, parts.2.1, parts.2.2.1] using h)
    (fun _ _ => takes.looks.1)
    (fun _ probe => by rw [takes.looks.1] at probe; cases probe)
    (fun _ notInc => absurd takes.looks.1 notInc) kept.tests.ready.retrans⟩, fun address held => ?_⟩
  exact (kept.known address held).imp (fun there => RowsRest.resolved_set takes.read takes.write there fun is known =>
    absurd (cold (is ▸ there.1)) known) (·.tests takes.tells.tests)

/-- The header of a frame reads the caches. -/
theorem header {request answer} (kept : PlacesKept now a b) (run : lm.layer.header b request = ok (answer, c)) :
    PlacesKept now a c := by
  have tests := kept.tests.header run
  rw [header_frame lm.mem run] at tests ⊢
  exact kept.same tests rfl rfl rfl (fun _ e => e.of_same rfl rfl rfl) id id

theorem send_to {request answer} (kept : PlacesKept now a b) (run : Link.send_to lm.mem b request = ok (answer, c)) :
    PlacesKept now a c :=
  have ⟨_, header⟩ := header_of_send_to lm.mem _ _ _ _ run
  kept.header header

theorem any_limit {limit : Usize} : PlacesKept now a (LinkLayerTop.limited limit b) ↔ PlacesKept now a b := by
  have rests := PlacesRest.any_limit (now := now) (a := b) (limit := limit)
  rw [LinkLayerTop.limited] at rests ⊢
  exact ⟨fun kept => ⟨rests.mp kept.toPlacesRest, kept.known⟩, fun kept => ⟨rests.mpr kept.toPlacesRest, kept.known⟩⟩

/-- Another pull at the same time keeps the places, whatever it hands up. -/
theorem pull {answer} (kept : PlacesKept now a b) (run : lm.takes.pull b now = ok (answer, c)) : PlacesKept now a c := by
  by_cases quiet : Quiet b now
  · exact (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)).2 ▸ kept
  obtain ⟨_, _, passes, clock, cache, own, len, retrans, source⟩ := pulled ((pull_busy lm.mem quiet).symm.trans run)
  exact (swept_advanced keeper kept passes).holds.same (kept.tests.pull run) clock cache retrans
    (fun _ e => e.of_same own.symm len.symm retrans.symm)
    (fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using h) source

end PlacesKept

namespace PlacesRest

/-- **After a `pull`** at `now`, on a link whose clock may be behind the one its rules have. -/
theorem of_pull {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {clock : U64} {answer} (ready : LinkReady a)
    (inv : StateInv c { a with now := clock } q) (behind : a.now.val ≤ clock.val)
    (reached : clock.val ≤ min now.val (U64.max - 1)) (run : lm.takes.pull a now = ok (answer, b)) : PlacesRest now b := by
  refine ⟨.of_pull ready inv behind reached run, ?_⟩
  have moved : (advancedNow a.now now).val = min now.val (U64.max - 1) := by rw [advancedNow_val]; omega
  by_cases quiet : Quiet a now
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at quiet
    have early : now.val < a.due.val := quiet.1.2
    exact (RowsRest.of_early inv (show (advancedNow a.now now).val < a.due.val by omega)).same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id
  obtain ⟨timed, mid, passes, clock_, cache, own, len, retrans, -⟩ := PlacesKept.pulled ((pull_busy lm.mem quiet).symm.trans run)
  have inv := inv.tick (advancedLink a now).now (moved ▸ reached)
  have ⟨there, rows⟩ : timed.now = advancedNow a.now now ∧ RowsRest (advancedNow a.now now) timed := by
    have timers := passes.timers
    split at timers
    · obtain ⟨_, _, _, post⟩ := LinkLayerNdBridge.timers_quiescent_full inv
      obtain rfl := Library.ok_inj (post.run.symm.trans timers)
      exact ⟨post.now_eq, .of_inv post.inv
        (fun row member some_ live owes probe => by
          have := (post.quiescent.2.1 row member some_ live owes).2.2 (.inr probe)
          rwa [post.now_eq] at this)
        (fun row member some_ notInc ends =>
          absurd ⟨post.now_eq.symm ▸ ends, fun h => absurd h notInc⟩ (post.goes_on row member some_))⟩
    · rename_i early
      obtain rfl := Library.ok_inj timers
      exact ⟨rfl, .of_early inv (Nat.lt_of_not_le early)⟩
  have ⟨hnd, now_⟩ : mid.nd = timed.nd ∧ mid.now = timed.now := by
    have arp := passes.arp
    split at arp
    · exact ⟨(fail_due_arp_keeps_parts lm.mem arp).nd, (fail_due_arp_keeps_parts lm.mem arp).now⟩
    · exact Library.ok_inj arp ▸ ⟨rfl, rfl⟩
  have at_ : advancedNow b.now now = advancedNow a.now now :=
    UScalar.eq_of_val_eq (by rw [advancedNow_val, clock_, now_, there]; omega)
  exact at_ ▸ rows.same (cache.trans (by rw [hnd])) (retrans.trans (by rw [hnd]))
    (fun _ e => e.of_same (own.trans (by rw [hnd])).symm (len.trans (by rw [hnd])).symm (retrans.trans (by rw [hnd])).symm)
    (fun h => by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own.trans (by rw [hnd]), len.trans (by rw [hnd])] using h)

/-- A link that tests no address and knows no neighbor. -/
theorem of_empty (tests : TestsRest now True a) (none_ : ∀ row ∈ a.nd.cache.val, row.address = 0#u128) : PlacesRest now a where
  tests := tests
  rows := ⟨fun _ _ _ _ _ _ _ read _ some_ _ => absurd (none_ _ (List.mem_of_getElem? read)) some_,
    fun row member some_ => absurd (none_ row member) some_, fun row member some_ => absurd (none_ row member) some_,
    fun row member some_ => absurd (none_ row member) some_, fun row member some_ => absurd (none_ row member) some_⟩

end PlacesRest

end LinkLayerTop
