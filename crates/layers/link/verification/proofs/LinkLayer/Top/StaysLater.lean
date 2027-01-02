import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.ArpRests
import LinkLayer.Top.EthernetAt
import LinkLayer.Top.LooksUp6
import LinkLayer.Top.NoneEnds

/-! # What waits for a lookup goes on waiting while the sending side goes on at one time

`LinkSettled now a b`: from `a` to `b` the sending side went on at the time `now`, which `a` had reached, and no lookup ended.
Every call of the sending side keeps it, and so does a pull. So a frame that `a` answers `Later` for `b` does too
(`LinkSettled.stays_later`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c : lm.State} {now : U64} {address : U128}

/-- A frame that `a` answers `Later` for, `b` does too. -/
def StaysLater (a b : lm.State) : Prop :=
  ∀ {request a'}, lm.layer.header a request = ok (.Later, a') → ∃ b', lm.layer.header b request = ok (.Later, b')

/-- An address of the host is tested. -/
def Testing (n : lm.NdState) : Prop := ∃ i < n.own_len.val, ∃ own, n.own.val[i]? = some own ∧ own.state = .Tentative

/-- What a frame's answer reads of the settings: the host may change its own link address. -/
def hostParts (s : lm.State) := (s.device_mtu, s.medium, s.upward_notices, broadcastParts s)

private theorem hostParts_of_held (same : heldParts b = heldParts a) : hostParts b = hostParts a := by
  simp only [heldParts, settingParts, Prod.mk.injEq] at same
  simp only [hostParts, same]

/-- `b` is the link of the same host at the same time: its MTUs, its addresses to ask from and its broadcasts are those of `a`. -/
structure SameHost (a b : lm.State) : Prop where
  clock : b.now = a.now
  held : hostParts b = hostParts a
  own : addressParts b = addressParts a
  mtu : b.nd.link_mtu = a.nd.link_mtu
  source : noSource b.nd = noSource a.nd
  testing : Testing b.nd ↔ Testing a.nd
  used : (∀ own ∈ a.nd.own.val.take a.nd.own_len.val, own.address ≠ 0#u128) →
    ∀ own ∈ b.nd.own.val.take b.nd.own_len.val, own.address ≠ 0#u128

namespace SameHost

theorem refl (a : lm.State) : SameHost a a := ⟨rfl, rfl, rfl, rfl, rfl, .rfl, id⟩

theorem trans (first : SameHost a b) (next : SameHost b c) : SameHost a c :=
  ⟨next.clock.trans first.clock, next.held.trans first.held, next.own.trans first.own, next.mtu.trans first.mtu,
    next.source.trans first.source, next.testing.trans first.testing, next.used ∘ first.used⟩

theorem of_tells (step : TellsNone a b) : SameHost a b := by
  refine ⟨step.kept.clock, hostParts_of_held step.kept.held, step.kept.own, congrArg (·.1) step.advertised,
    noSource_same step.tests, ?_, ?_⟩ <;>
    have tests := step.tests <;> simp only [testParts, Prod.mk.injEq] at tests
  · unfold Testing
    rw [tests.2.1, tests.2.2.1]
  · rw [tests.2.1, tests.2.2.1]
    exact id

/-- A step that writes the ARP table. -/
theorem of_keeps (keeps : LinkRecord.Keeps [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] a b) : SameHost a b := by
  refine ⟨keeps.now, ?_, ?_, by rw [keeps.nd], by rw [keeps.nd], by rw [keeps.nd],
    by rw [keeps.nd]; exact id⟩
  · simp only [hostParts, broadcastParts, keeps.device_mtu, keeps.upward_notices, keeps.medium, keeps.ipv4_broadcasts,
      keeps.broadcasts_len]
  · simp only [addressParts, keeps.addresses, keeps.addresses_len]

theorem of_step (step : TestsStep now a b) : SameHost a b := by
  cases step with
  | tells step => exact of_tells step
  | @written i own new kept keeps read write state named anycast _ =>
    refine ⟨kept.clock, hostParts_of_held kept.held, kept.own, keeps.nd_link_mtu,
      own_row_source read write state named anycast keeps, ?_, fun used row member => ?_⟩
    swap
    · rw [keeps.nd_own_len, write, List.take_set] at member
      by_cases counted : i < a.nd.own_len.val
      · exact (List.mem_or_eq_of_mem_set member).elim (used row) fun is =>
          is ▸ named ▸ used own (List.mem_of_getElem? ((List.getElem?_take_of_lt counted).trans read))
      · rw [List.set_eq_of_length_le (by simp; omega)] at member
        exact used row member
    have inside := (List.getElem?_eq_some_iff.mp read).1
    unfold Testing
    rw [keeps.nd_own_len, write]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    by_cases is : i = j
    · subst is
      simp [read, List.getElem?_set_self inside, state]
    · rw [List.getElem?_set_ne is]

/-- Link has an IPv6 address to ask from, or tests one, where it had. -/
theorem asks (same : SameHost a b) (ready : LinkReady a) (ready' : LinkReady b) {source : U128} {tentative : Bool}
    (assigned : nd.Nd.assigned_source lm.mem a.nd = ok source) (tentatives : nd.Nd.has_tentative lm.mem a.nd = ok tentative)
    (some_ : ¬ (source = 0#u128 ∧ tentative = false)) :
    ∃ source tentative, nd.Nd.assigned_source lm.mem b.nd = ok source ∧ nd.Nd.has_tentative lm.mem b.nd = ok tentative ∧
      ¬ (source = 0#u128 ∧ tentative = false) := by
  have testing {link : lm.State} (ready : LinkReady link) : ∃ found, nd.Nd.has_tentative lm.mem link.nd = ok found ∧
      (found = true ↔ Testing link.nd) := by
    obtain ⟨found, run, is⟩ := has_tentative_spec link.nd ready.own_len
    refine ⟨found, run, is.trans ⟨fun ⟨own, member, state⟩ => ?_, fun ⟨i, inside, own, read, state⟩ => ?_⟩⟩
    · obtain ⟨i, inside, at_⟩ := List.getElem_of_mem member
      rw [List.getElem_take] at at_
      rw [List.length_take] at inside
      exact ⟨i, by omega, own, List.getElem?_eq_some_iff.mpr ⟨by omega, at_⟩, state⟩
    · exact ⟨own, List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt inside, read]), state⟩
  obtain ⟨_, run, is⟩ := testing ready
  obtain ⟨found, run', is'⟩ := testing ready'
  obtain rfl := Library.ok_inj (tentatives.symm.trans run)
  refine ⟨_, found, assigned_source_eq b.nd ready'.own_len, run', fun ⟨none_, idle⟩ => some_ ⟨?_, ?_⟩⟩
  · have none_ : noSource b.nd = true := decide_eq_true none_
    rw [same.source] at none_
    exact (Library.ok_inj (assigned.symm.trans (assigned_source_eq a.nd ready.own_len))).trans
      (of_decide_eq_true none_)
  · exact Bool.eq_false_iff.mpr fun tests => by
      rw [is'.mpr (same.testing.mpr (is.mp tests))] at idle
      cases idle

/-- Link has no IPv6 address to ask from, and tests none, only where it had none. -/
theorem none_asks (same : SameHost a b) (ready : LinkReady a) (ready' : LinkReady b) (none_ : NoneAsks b.nd) : NoneAsks a.nd := by
  obtain ⟨_, run, -⟩ := has_tentative_spec a.nd ready.own_len
  by_contra asks
  obtain ⟨_, _, assigned, tentatives, some_⟩ := same.asks ready ready' (assigned_source_eq a.nd ready.own_len) run
    fun ⟨source, idle⟩ => asks ⟨by rw [assigned_source_eq a.nd ready.own_len, source], idle ▸ run⟩
  exact some_ ⟨Library.ok_inj (assigned.symm.trans none_.source), Library.ok_inj (tentatives.symm.trans none_.untested)⟩

theorem has_tentative_eq (same : SameHost a b) (ready : LinkReady a) (ready' : LinkReady b) :
    nd.Nd.has_tentative lm.mem b.nd = nd.Nd.has_tentative lm.mem a.nd := by
  have testing {link : lm.State} (r : LinkReady link) : ∃ found, nd.Nd.has_tentative lm.mem link.nd = ok found ∧
      (found = true ↔ Testing link.nd) := by
    obtain ⟨found, run, is⟩ := has_tentative_spec link.nd r.own_len
    refine ⟨found, run, is.trans ⟨fun ⟨own, member, state⟩ => ?_, fun ⟨i, inside, own, read, state⟩ => ?_⟩⟩
    · obtain ⟨i, inside, at_⟩ := List.getElem_of_mem member
      rw [List.getElem_take] at at_
      rw [List.length_take] at inside
      exact ⟨i, by omega, own, List.getElem?_eq_some_iff.mpr ⟨by omega, at_⟩, state⟩
    · exact ⟨own, List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt inside, read]), state⟩
  obtain ⟨fb, runb, isb⟩ := testing ready'
  obtain ⟨fa, runa, isa⟩ := testing ready
  rw [runb, runa, ok.injEq]
  exact Bool.eq_iff_iff.mpr (isb.trans (same.testing.trans isa.symm))

theorem unsendable (same : SameHost a b) (ready : LinkReady a) (ready' : LinkReady b)
    (retrans : b.nd.retrans_ms = a.nd.retrans_ms) {row : nd.Neighbour6}
    (ends : Unsendable b now row) : Unsendable a now row := by
  have htent := same.has_tentative_eq ready ready'
  have hsrc : nd.Nd.assigned_source lm.mem a.nd = ok 0#u128 := by
    have sb := Library.ok_inj ((assigned_source_eq b.nd ready'.own_len).symm.trans ends.source)
    rw [assigned_source_eq a.nd ready.own_len,
      of_decide_eq_true (same.source.symm.trans (decide_eq_true sb))]
  exact ⟨ends.wants, hsrc, by simpa only [discovery.Link.ns_ready, retrans] using ends.spaced,
    ends.due.imp (fun h => htent ▸ h) (fun ⟨h, hle⟩ => ⟨htent ▸ h, by rwa [retrans] at hle⟩)⟩

end SameHost

/-- A link in order, with room for what it reports to IP. -/
structure LinkStart (a : lm.State) : Prop where
  ready : LinkReady a
  ether : a.medium = .Ethernet → EthernetAt a
  room : 2 < a.upward_notices.val

/-- From `a` to `b` the sending side went on at `now`, no lookup ended, and no link address was
learned. -/
structure LinkSettled (now : U64) (a b : lm.State) : Prop where
  host : SameHost a b
  reached : min now.val (U64.max - 1) ≤ b.now.val
  tests : TestsRest now True b
  cache : NoneEnds b.now a b
  arp : ArpRests a b
  learns : NoneLearned a b
  start : LinkStart a

namespace LinkSettled

theorem ready (kept : LinkSettled now a b) : LinkReady b := kept.tests.ready

/-- What went on settled is settled itself. -/
theorem here (kept : LinkSettled now a b) (ether : b.medium = .Ethernet → EthernetAt b) : LinkSettled now b b where
  host := .refl b
  reached := kept.reached
  tests := kept.tests
  cache := { kept.cache with failed := fun row member some_ is =>
    (kept.cache.failed row member some_ is).imp_right (.imp_right fun _ => member) }
  arp := .refl kept.arp.table kept.arp.spent
  learns := .refl b
  start := ⟨kept.ready, ether, by
    have places : b.upward_notices = a.upward_notices := congrArg (·.2.2.1) kept.host.held
    exact places ▸ kept.start.room⟩

private theorem tested (kept : LinkSettled now a b) : Tested b b.now.val := by
  have tested := kept.tests.tested
  rwa [callClock, Nat.max_eq_right kept.reached] at tested

/-- Link's timers have nothing to do where there is an address to ask from. -/
theorem timers_leave (kept : LinkSettled now a b) : TimersLeave (advancedLink b now) :=
  (advancedLink_at kept.reached).symm ▸ kept.cache.timers_leave kept.ready kept.tested

/-- A step that writes the ARP table. -/
private theorem table {changed : List LinkRecord.Part} (kept : LinkSettled now a b) (arp : ArpRests a c)
    (keeps : LinkRecord.Keeps changed b c) (places : tablePlaces c = tablePlaces b := by exact rfl)
    (few : ∀ part ∈ changed, part ∈ [LinkRecord.Part.neighbours, .neighboursUsed, .neighbourHint, .arpDue] := by decide) :
    LinkSettled now a c := by
  have keeps := keeps.mono (cs₂ := [.neighbours, .neighboursUsed, .neighbourHint, .arpDue]) few
  exact ⟨kept.host.trans (.of_keeps keeps), keeps.now ▸ kept.reached, kept.tests.unread_keeps keeps places,
    keeps.now ▸ kept.cache.same kept.ready (by rw [keeps.nd]) ((Queues.refl b).keeps keeps)
      (by rw [keeps.nd]; exact ⟨rfl, rfl, fun _ e => e.of_same (by rw [keeps.nd]) (by rw [keeps.nd]) (by rw [keeps.nd]), id⟩), arp,
    kept.learns.trans (.same (by rw [keeps.nd])), kept.start⟩

/-- **Every call of the sending side** keeps it. -/
theorem keeper : SendKeeper (lm := lm) now (LinkSettled now a) where
  advance kept := (advancedLink_at kept.reached).symm ▸ kept
  dfs {b _ _ _} kept ran := by
    have table := neighbourReadyKeeper.dfs kept.arp.table ran
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact kept
    | remembered _ _ remember =>
      cases (remember_neighbour_effect lm.mem _ _ _).mp remember
      exact kept.table (changed := [.neighbourHint]) (kept.arp.same table rfl rfl fun _ _ => rfl) (by frame_same)
  step {b c} reached kept step := by
    cases step with
    | quiet step =>
      have tests := kept.tests.tests_step reached step
      have same := SameHost.of_step tests
      have ⟨retrans, times⟩ : c.nd.retrans_ms = b.nd.retrans_ms ∧ lasts c.nd = lasts b.nd := by
        cases tests with
        | tells step => have := step.tests; simp only [testParts, Prod.mk.injEq] at this; exact ⟨this.2.2.2.1, step.lasts⟩
        | written _ keeps => exact ⟨keeps.nd_retrans_ms, lasts_same keeps.nd_retrans_ms keeps.nd_reachable_ms⟩
      exact ⟨kept.host.trans same, same.clock ▸ kept.reached, kept.tests.quiet_step reached step,
        same.clock ▸ kept.cache.quiet kept.ready kept.tested step
          ⟨times, same.source, fun _ => same.unsendable kept.ready (kept.tests.quiet_step reached step).ready retrans,
            fun h => by rw [same.has_tentative_eq kept.ready (kept.tests.quiet_step reached step).ready]; exact h⟩,
        kept.arp.same (neighbourReadyKeeper.step kept.arp.table step.kept) step.kept.unchanged.1 same.clock
          fun _ _ => step.kept.table.2.2.2.2.resolve_left id,
        noneLearnedKeeper.step reached kept.learns (.quiet step), kept.start⟩
    | resolve4 run =>
      rcases resolve4_due_split run with rfl | ⟨s1, due, keeps⟩
      · exact kept
      · have hs1 : s1 = b := by
          cases due with
          | skip => rfl
          | fail hge r => exact kept.arp.fail_due_arp le_rfl hge r
        subst hs1
        exact kept.table (kept.arp.resolve4 run) keeps (resolve4_places run)
    | writeRequest run =>
      have arp := kept.arp.write_request run
      obtain ⟨at_, count, -, -, none, some⟩ := write_request_effect lm.mem run
      by_cases last : at_ = count
      · exact none last ▸ kept
      · exact kept.table arp (some last).keeps (write_request_places run)
    | failDueArp clock due run => exact kept.arp.fail_due_arp clock due run ▸ kept
    | requestHeader run =>
      cases (request_header_effect lm.mem _ _ _).mp run with
      | early => exact kept
      | scanned due fail scan =>
        have due := Nat.le_of_not_lt due
        have frame := scan.frame
        rw [kept.arp.fail_due_arp le_rfl due fail] at frame
        have table := neighbourReadyKeeper.requestHeader kept.arp.table run
        exact kept.table (changed := [.arpDue]) (kept.arp.same table (by rw [frame]) (by rw [frame]) fun _ early => absurd due (by omega))
          (by frame_same [frame]) (request_header_places run)

/-- Link has no link address for what has no entry with one. -/
private theorem unresolved_none (unknown : ¬ Resolved6 b address) : nd.Nd.resolved lm.mem b.nd address = ok none := by
  obtain ⟨found, run, value⟩ := resolved_spec b.nd address
  cases found with
  | none => exact run
  | some mac =>
    obtain ⟨row, first, live⟩ := Option.bind_eq_some_iff.mp value.symm
    have named := List.find?_some first
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at named
    split_ifs at live with failed looks
    obtain rfl := ip6Of_inj named.2
    exact absurd ⟨named.1, row, List.mem_of_find?_eq_some first, rfl, looks⟩ unknown

/-- The link carries the families it carried. -/
theorem supports_family (kept : LinkSettled now a b) (address : fictionet_core.addresses.Address) :
    Link.supports_family lm.mem b address = Link.supports_family lm.mem a address := by
  have settings := kept.host.held
  simp only [hostParts, Prod.mk.injEq] at settings
  rw [LinkEffect.supports_family_eq, LinkEffect.supports_family_eq, settings.1]

/-- **A frame that `a` answers `Later` for, `b` does too.** -/
theorem stays_later (kept : LinkSettled now a b) : StaysLater a b := by
  intro request a' later
  have ⟨ready, ether, _⟩ := kept.start
  have eth := ether (later_ethernet later)
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have coherent := LinkCoherent.of_stateInv inv
  have coherent : LinkCoherent a := { coherent with }
  have settings := kept.host.held
  simp only [hostParts, Prod.mk.injEq] at settings
  obtain ⟨device, medium, -, broadcasts⟩ := settings
  have mtu : sendMtu b request.next_hop = sendMtu a request.next_hop := by
    unfold sendMtu
    split
    exacts [device, kept.host.mtu]
  suffices answer : HeaderRun lm.mem b request .Later from
    have ⟨b', run, _⟩ := header_from_run_stable b request kept.arp.table.1 _ answer
    ⟨b', run⟩
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a a' request _ later) with
  | v4 fits eth hop send =>
    refine .v4 (mtu ▸ fits) (medium.trans eth) hop ?_
    cases send with
    | waiting unknown open_ addressed =>
      obtain ⟨unknown, open_⟩ := kept.arp.unanswered ⟨coherent, inv.nb_nodup⟩ kept.host.clock broadcasts unknown open_
      exact .waiting unknown open_ ((congrArg (·.2) kept.host.own).trans_ne addressed)
  | @v6 hop _ enabled fits ether to_ send =>
    refine .v6 (device ▸ enabled) (mtu ▸ fits) (medium.trans ether) to_ ?_
    have wide : 1280 ≤ b.device_mtu.val := by rw [device]; rw [min_link_mtu_eq] at enabled; scalar_tac
    cases send with
    | waiting usable unknown open_ assigned tentatives some_ =>
      obtain ⟨_, _, assigned, tentatives, some_⟩ := kept.host.asks ready kept.ready assigned tentatives some_
      refine .waiting usable ?_ ?_ assigned tentatives some_
      · obtain ⟨_, -, -, host⟩ := destination_v6_spec b hop wide
        exact (host (later_no_group to_ later)).trans
          (unresolved_none (kept.learns.unresolved (later_unresolved eth to_ later)).2)
      · obtain ⟨place, failed, read⟩ := resolution_failed6_read b hop
        refine read.run.trans (congrArg ok (Bool.eq_false_iff.mpr fun is => ?_))
        obtain ⟨row, there, failed, lasts⟩ := read.check.mp is
        obtain ⟨_, post⟩ := nd_place_spec b.nd (core.num.U128.from_be_bytes hop)
        obtain rfl := Library.ok_inj (read.place_run.symm.trans post.run)
        obtain ⟨_, _, there', named⟩ := post.found (by have := (List.getElem?_eq_some_iff.mp there).1; exact this)
        obtain rfl := Option.some.inj (there.symm.trans there')
        have some_ : core.num.U128.from_be_bytes hop ≠ 0#u128 := mt .inl usable
        have member := (kept.cache.failed row (List.mem_of_getElem? there) (named ▸ some_) failed).2.2
        obtain ⟨_, run, is⟩ := resolution_failed6_lookup inv hop some_
        obtain rfl := Library.ok_inj (open_.symm.trans run)
        exact absurd (is.mpr ⟨row, member, named, failed, kept.host.clock ▸ lasts⟩) Bool.false_ne_true

/-- Before Link's timer for ARP no lookup of an IPv4 address is over. -/
theorem _root_.LinkLayerTop.EthernetAt.none_over (eth : EthernetAt a) (early : a.now.val < a.arp_due.val) : NoneOver a := by
  by_cases addressed : a.addresses_len = 0#usize
  · exact .inr ⟨addressed, early⟩
  refine .inl fun row member ⟨open_, sent, late, over⟩ => ?_
  have due := early.trans_le ((eth.rows_due (Nat.pos_of_ne_zero fun none_ =>
      addressed (UScalar.eq_of_val_eq none_)) row member open_).trans
    (activeAt_le _))
  rw [spaced_spec, ok.injEq] at late
  rw [arpRetryAt, ite_eq_left (by rw [sent, arp_attempts_eq]; rfl)] at due
  have over : row.failed.until.val ≤ a.now.val := over
  cases asked : row.asked with
  | Never => simp only [asked, whenReady] at due; omega
  | At t =>
    simp only [asked, whenReady, decide_eq_true_eq] at due late
    omega

/-- **It holds where Link's timers have run** and Link owes IP nothing. -/
theorem of_settled (eth : EthernetAt a) (ready : LinkReady a) (room : 2 < a.upward_notices.val)
    (reached : min now.val (U64.max - 1) ≤ a.now.val) (settled : LinkLayerNdBridge.Settled a) (arp : NoneOver a)
    (none_ : a.owed_up_len.val = 0)
    (lasts : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → a.now.val < row.deadline.val) :
    LinkSettled now a a := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have cache := NoneEnds.of_settled inv (settled.of_mtu rfl rfl le_rfl) none_ ready.enough_places.notice lasts
  refine ⟨.refl a, reached, ⟨ready, ?_, fun _ _ => trivial⟩, { cache with
    rows := cache.rows.same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id
    sendable := fun row member some_ ends => cache.sendable row member some_ (ends.of_same rfl rfl rfl) },
    .refl ⟨{ LinkCoherent.of_stateInv inv with }, inv.nb_nodup⟩ arp, .refl a, ⟨ready, fun _ => eth, room⟩⟩
  rw [callClock, Nat.max_eq_right reached]
  exact settled.quiescent.1

/-- So it does where Link has nothing to do and owes IP nothing. -/
theorem of_start (eth : EthernetAt a) (ready : LinkReady a) (room : 2 < a.upward_notices.val)
    (reached : min now.val (U64.max - 1) ≤ a.now.val) (idle : Idle a) (none_ : a.owed_up_len.val = 0) : LinkSettled now a a := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have ⟨arp, early⟩ := idle.timers none_
  exact .of_settled eth ready room reached ((LinkLayerNdBridge.Settled.of_early inv early).of_mtu rfl rfl le_rfl)
    (eth.none_over arp)
    none_ fun row member some_ _ => early.trans_le (inv.due_bound.2.2.1 row member some_).1

/-- Link's timers have run there. -/
theorem settled (kept : LinkSettled now a b) : LinkLayerNdBridge.Settled b := by
  have quiet (row) (member : row ∈ b.nd.cache.val) (used : row.address ≠ 0#u128) (live : row.failed = false)
      (idle : row.want_ns = .Nothing) : LinkLayerNdBridge.LiveRowQuiet b row := by
    have rests := kept.cache.rows.idle row member used live idle
    unfold ranOut lasts at rests
    refine ⟨fun reach => ?_, fun reach => ?_, fun reach => ?_⟩
    on_goal 3 => rcases reach with ⟨reach, -⟩ | reach
    all_goals simpa [reach, delay_first_probe_time_ms_eq] using rests
  refine ⟨⟨fun i inside own read tentative sent => (Nat.le_max_right ..).trans_lt
    (kept.tests.tested i inside own read tentative sent),
    quiet, fun router member used => ?_⟩, fun row member used => ⟨quiet row member used,
    fun failed _ => (kept.cache.failed row member used failed).2.1,
    fun failed _ => by have := (kept.cache.failed row member used failed).2.1; omega,
    fun ends => kept.cache.sendable row member used ends.1⟩⟩
  simpa [lifetimeOver, used] using kept.cache.lives router member

end LinkSettled

end LinkLayerTop
