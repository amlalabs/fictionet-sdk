import LinkLayer.Effect.Decide
import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Effect.Ipv6Disabled
import LinkLayer.Effect.Medium
import LinkLayer.Effect.Nd.OwnCapacity
import LinkLayer.Effect.OweUp
import LinkLayer.Effect.Schedule
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core

/-! # The link's own IPv6 addresses: an install and a withdrawal

On a ready link, on either medium, at any clock and with or without room, each returns; `Installed` and
`Withdrawn` say which rows it leaves. On any link they keep the ARP table. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerArp LinkLayerReady

set_option autoImplicit false

namespace LinkLayerReady

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What the link has to tell the layer above, the first one first. -/
def toldUp (s : lm.State) : List OwedUp := ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length

/-- What the link has to tell once `more` is to be told: with room it goes behind the others, and a full queue
drops it. -/
def tells (s : lm.State) (more : List OwedUp) : List OwedUp :=
  if s.owed_up_len.val < s.upward_notices.val then toldUp s ++ more else toldUp s

/-- The parts of the queue to the layer above. -/
def upParts (s : lm.State) := (s.owed_up, s.owed_up_start, s.owed_up_len, s.upward_notices)

/-- A step that leaves the rows, and what is to be told, as they are. -/
structure RowsSame (a b : lm.State) : Prop where
  up : upParts b = upParts a
  medium : b.medium = a.medium
  device_mtu : b.device_mtu = a.device_mtu
  own : b.nd.own = a.nd.own
  own_len : b.nd.own_len = a.nd.own_len
  ready : LinkReady b

/-- `b` holds the rows of `a` but the one of `address`. -/
structure Withdrawn (a : lm.State) (address : U128) (b : lm.State) : Prop where
  up : upParts b = upParts a
  medium : b.medium = a.medium
  device_mtu : b.device_mtu = a.device_mtu
  rows : b.nd.own.val.take b.nd.own_len.val =
    (a.nd.own.val.take a.nd.own_len.val).filter (fun row => row.address != address)
  ready : LinkReady b

/-- The row of an address just taken (RFC 4862 section 5.4): under test, with no solicitation sent, on a
link with Neighbor Discovery and unless it is anycast; assigned otherwise. -/
def NewRow (medium : Medium) (address : U128) (anycast : Bool) (row : nd.Own) : Prop :=
  row.address = address ∧ row.anycast = anycast ∧
    match medium, anycast with
    | .Ethernet, false => row.state = .Tentative ∧ row.dad.sent.val = 0
    | _, _ => row.state = .Assigned

theorem told_of {a b : lm.State} (up : upParts b = upParts a) : toldUp b = toldUp a := by
  simp only [upParts, Prod.mk.injEq] at up
  rw [toldUp, up.1, up.2.1, up.2.2.1, toldUp]

theorem tells_nil (s : lm.State) : tells s [] = toldUp s := by
  unfold tells
  split
  · exact List.append_nil _
  · rfl

theorem tells_of {a b : lm.State} (up : upParts b = upParts a) (more : List OwedUp) : tells b more = tells a more := by
  have told := told_of up
  simp only [upParts, Prod.mk.injEq] at up
  rw [tells, told, up.2.2.1, up.2.2.2, tells]

theorem LinkReady.rows_length {s : lm.State} (ready : LinkReady s) :
    (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
  have four : s.nd.own.val.length = 4 := s.nd.own.property
  rw [List.length_take, four]
  exact Nat.min_eq_left ready.own_len

theorem withdraw_own_rows {s : lm.State} (ready : LinkReady s) (address : U128) :
    discovery.Link.withdraw_own lm.mem s address ⦃ s' => Withdrawn s address s' ⦄ := by
  obtain ⟨s', post⟩ := withdraw_own_pure s address ready.own_len ready.own_distinct
  rw [post.run, Std.WP.spec_ok]
  refine ⟨by rw [post.frame]; rfl, by rw [post.frame], by rw [post.frame], post.take_eq, ?_⟩
  have len : s'.nd.own_len.val ≤ 4 := by
    have := post.own_len
    have := ready.own_len
    split_ifs at * <;> omega
  have distinct : ((s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address).Nodup := by
    rw [post.take_eq]
    exact (List.filter_sublist.map _).nodup ready.own_distinct
  rw [post.frame]
  exact { ready with own_len := len, own_distinct := distinct, enough_places := ready.enough_places.same rfl }

theorem drop_owed_na_rows {s : lm.State} (ready : LinkReady s) (address : U128) :
    discovery.Link.drop_owed_na lm.mem s address ⦃ s' => RowsSame s s' ⦄ := by
  obtain ⟨s', run, frame, -, -, -⟩ := drop_owed_na_spec s address ready.owed_start ready.owed_len
  rw [run, Std.WP.spec_ok]
  exact ⟨by rw [frame]; rfl, by rw [frame], by rw [frame], by rw [frame], by rw [frame],
    (drop_owed_na_step_kept run).ready ready⟩

/-- **A withdrawal removes the address's row and no other.** -/
theorem withdraw_rows {s : lm.State} (ready : LinkReady s) (address : U128) :
    discovery.Link.withdraw lm.mem s address ⦃ s' => Withdrawn s address s' ⦄ := by
  unfold discovery.Link.withdraw
  refine Std.WP.spec_bind (drop_owed_na_rows ready address) fun s1 same => ?_
  refine Std.WP.spec_mono (withdraw_own_rows same.ready address) fun s' gone => ?_
  exact ⟨gone.up.trans same.up, gone.medium.trans same.medium, gone.device_mtu.trans same.device_mtu,
    by rw [gone.rows, same.own, same.own_len], gone.ready⟩

/-- Setting an alarm leaves the rows as they are. -/
theorem schedule_rows {a s : lm.State} (same : RowsSame a s) (at_ : U64) :
    Link.schedule lm.mem s at_ ⦃ s' => RowsSame a s' ⦄ := by
  have ready := fun {s'} (h : Link.schedule lm.mem s at_ = ok s') => (schedule_step_kept h).ready same.ready
  rw [schedule_spec, Std.WP.spec_ok]
  exact ⟨same.up, same.medium, same.device_mtu, same.own, same.own_len, ready (schedule_spec s at_)⟩

/-- The new row, and the link it goes into. -/
theorem new_own_rows {s : lm.State} (ready : LinkReady s) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.new_own lm.mem s now address anycast
      ⦃ r => NewRow s.medium address anycast r.1 ∧ RowsSame s r.2 ⦄ := by
  obtain ⟨test, tests, needs⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.needs_dad_rfc s.nd.dad_transmits anycast)
  rw [ready.dad_transmits] at needs
  have test_eq : test = !anycast := by rw [needs]; cases anycast <;> rfl
  subst test_eq
  obtain ⟨at_, active, -⟩ := active_at_val now
  obtain ⟨nonce, nonces', drawn, run⟩ := LinkEffect.Nd.draw_nonce_spec lm.mem s.nd ready.nonces
  unfold discovery.Link.new_own
  rw [tests, active, drawn]
  have quiet : RowsSame s { s with nd := { s.nd with nonces := nonces' } } :=
    ⟨rfl, rfl, rfl, rfl, rfl, { ready with nonces := run.ok, enough_places := ready.enough_places.same rfl }⟩
  have same : RowsSame s s := ⟨rfl, rfl, rfl, rfl, rfl, ready⟩
  cases medium : s.medium <;> cases anycast <;>
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, ← medium]
  · refine Std.WP.spec_bind (schedule_rows quiet at_) fun s' set => ?_
    rw [Std.WP.spec_ok]
    refine ⟨⟨rfl, rfl, ?_⟩, set⟩
    rw [medium]
    exact ⟨rfl, by simp [LinkEffect.no_own_eq]⟩
  all_goals
    rw [Std.WP.spec_ok]
    refine ⟨⟨rfl, rfl, ?_⟩, same⟩
    rw [medium]

/-- The first address turns Neighbor Discovery on (RFC 4861 section 6.3.7); the rows stay. -/
theorem enable_rows {s : lm.State} (ready : LinkReady s) (now : U64) (start : Bool) (on : nd.Enabled) :
    (if start = true then do
        let most ← nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64
        let (drawn, n) ← nd.Nd.draw lm.mem { s.nd with enabled := .Yes, enabled_at := now } most
        let delay ← 1#u64 + drawn
        let later ← lift (core.num.U64.saturating_add now delay)
        let at_ ← discovery.active_at later
        Link.schedule lm.mem { s with
          nd := { n with solicitations := 0#u8, solicit_at := at_, rs_delay := delay, last_rs := When.Never } } at_
      else ok { s with nd := { s.nd with enabled := on } })
      ⦃ s' => RowsSame s s' ⦄ := by
  split
  · have most : nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64 = ok 999#u64 := by
      simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; rfl
    obtain ⟨drawn, random', run, draw⟩ := LinkEffect.Nd.draw_spec lm.mem
      { s.nd with enabled := .Yes, enabled_at := now } 999#u64 ready.random
    have small := draw.le (by decide)
    obtain ⟨delay, added, -⟩ := LinkStationSend.ok_of_spec (U64.add_spec (x := 1#u64) (y := drawn) (by scalar_tac))
    obtain ⟨at_, active, -⟩ := active_at_val (core.num.U64.saturating_add now delay)
    rw [most, Std.bind_ok, run]
    simp only [Std.bind_ok, uncurry_apply_pair, added, lift, active]
    have same : RowsSame s { s with nd := { s.nd with
        enabled := .Yes, enabled_at := now, random := random', solicitations := 0#u8, solicit_at := at_,
        rs_delay := delay, last_rs := .Never } } :=
      ⟨rfl, rfl, rfl, rfl, rfl, { ready with random := draw.ok, enough_places := ready.enough_places.same rfl }⟩
    exact schedule_rows same at_
  · rw [Std.WP.spec_ok]
    exact ⟨rfl, rfl, rfl, rfl, rfl, ready.unread⟩

/-- A notice to the layer above leaves the rows as they are, and is told after the others or dropped. -/
theorem owe_up_rows {s : lm.State} (ready : LinkReady s) (item : OwedUp) :
    Link.owe_up lm.mem s item ⦃ r => r.2.nd = s.nd ∧ r.2.device_mtu = s.device_mtu ∧ LinkReady r.2 ∧
      toldUp r.2 = tells s [item] ⦄ := by
  obtain ⟨b, s', post⟩ := owe_up_any_spec s item ready.owed_up_start ready.owed_up_len
    ready.enough_places.notices
  rw [post.run, Std.WP.spec_ok]
  refine ⟨by rw [post.frame], by rw [post.frame], (owe_up_step_kept post.run).ready ready, ?_⟩
  unfold tells
  split <;> rename_i room
  · obtain ⟨_, told⟩ := owe_up_spec s item ready.owed_up_start ready.enough_places.notices room
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (post.run.symm.trans told.run)
    exact told.ring
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj (post.run.symm.trans
      ((LinkEffect.owe_up_effect lm.mem _ _ _ _).mpr (.full (Nat.le_of_not_lt room))))
    rfl

/-- A row put after the held ones. -/
theorem append_row {s : lm.State} (ready : LinkReady s) (room : s.nd.own_len.val < 4) {row : nd.Own}
    (new : ∀ held ∈ s.nd.own.val.take s.nd.own_len.val, held.address ≠ row.address)
    {own : Std.Array nd.Own 4#usize} (written : own.val = s.nd.own.val.set s.nd.own_len.val row)
    {len : Usize} (more : len.val = s.nd.own_len.val + 1) (generation : U64) :
    own.val.take len.val = s.nd.own.val.take s.nd.own_len.val ++ [row] ∧
      LinkReady { s with nd := { s.nd with own := own, own_len := len, generation := generation } } := by
  have four : s.nd.own.val.length = 4 := s.nd.own.property
  have rows : own.val.take len.val = s.nd.own.val.take s.nd.own_len.val ++ [row] := by
    rw [written, more, List.take_succ_eq_append_getElem (by rw [List.length_set, four]; exact room),
      List.take_set_of_le (le_refl _), List.getElem_set_self]
  refine ⟨rows, { ready with
    own_len := by change len.val ≤ 4; omega
    enough_places := ready.enough_places.same rfl
    own_distinct := ?_ }⟩
  change ((own.val.take len.val).map nd.Own.address).Nodup
  rw [rows, List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨ready.own_distinct, List.nodup_singleton _, ?_⟩
  intro held inside added here
  obtain ⟨other, member, rfl⟩ := List.mem_map.mp inside
  rw [List.mem_singleton.mp here]
  exact new other member

/-- What IP is told of an address just taken: that it is assigned, where there is no test. -/
def newReport (medium : Medium) (address : U128) (anycast : Bool) : List OwedUp :=
  match medium, anycast with
  | .Ethernet, false => []
  | _, _ => [.Address (.Assigned address)]

/-- The rows an install of `address` leaves, and what is told of it. -/
structure Installed (a : lm.State) (address : U128) (anycast : Bool) (b : lm.State) : Prop where
  rows : (1280 ≤ a.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∧
      ((a.nd.own.val.take a.nd.own_len.val).filter (fun row => row.address != address)).length < 4 ∧
      (∃ row, NewRow a.medium address anycast row ∧ b.nd.own.val.take b.nd.own_len.val =
        (a.nd.own.val.take a.nd.own_len.val).filter (fun row => row.address != address) ++ [row]) ∨
    (¬ (1280 ≤ a.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∨
      4 ≤ ((a.nd.own.val.take a.nd.own_len.val).filter (fun row => row.address != address)).length) ∧
      b.nd.own.val.take b.nd.own_len.val = a.nd.own.val.take a.nd.own_len.val
  told : (1280 ≤ a.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∧
      ((a.nd.own.val.take a.nd.own_len.val).filter (fun row => row.address != address)).length < 4 ∧
      toldUp b = tells a (newReport a.medium address anycast) ∨
    (¬ (1280 ≤ a.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∨
      4 ≤ ((a.nd.own.val.take a.nd.own_len.val).filter (fun row => row.address != address)).length) ∧
      toldUp b = toldUp a
  device_mtu : b.device_mtu = a.device_mtu
  ready : LinkReady b

/-- **An install puts the address's new row after the others, or leaves the rows as they were** when the
link cannot have the address or has no row left. -/
theorem install_rows {s : lm.State} (ready : LinkReady s) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.install lm.mem s now address anycast ⦃ s' => Installed s address anycast s' ⦄ := by
  unfold discovery.Link.install
  rw [LinkEffect.ipv6_disabled_eq, (is_multicast_spec address).1]
  have least : nd.MIN_LINK_MTU.val = 1280 := by simp [nd.MIN_LINK_MTU]
  simp only [Std.bind_ok]
  split
  · rename_i refused
    rw [Std.WP.spec_ok]
    have not_ : ¬ (1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) := ?_
    exact ⟨.inr ⟨.inl not_, rfl⟩, .inr ⟨.inl not_, rfl⟩, rfl, ready⟩
    rintro ⟨mtu, above, unicast⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at refused
    rcases refused with ((small | zero) | one) | multicast
    · have small : s.device_mtu.val < nd.MIN_LINK_MTU.val := small
      omega
    · rw [zero] at above; exact absurd above (by decide)
    · rw [one] at above; exact absurd above (by decide)
    · exact unicast multicast
  rename_i allowed
  have usable : 1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at allowed
    obtain ⟨⟨⟨mtu, zero⟩, one⟩, unicast⟩ := allowed
    have mtu : ¬ s.device_mtu.val < nd.MIN_LINK_MTU.val := mtu
    have zero : address.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    have one : address.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq e)
    exact ⟨by omega, by omega, unicast⟩
  obtain ⟨place, placed⟩ := own_place_spec s.nd address ready.own_len
  rw [placed.run, Std.bind_ok]
  refine Std.WP.spec_bind (Pₘ := fun _ => True) ?_ fun keep _ => ?_
  · split
    · rename_i held
      have held : place.val < s.nd.own_len.val := held
      have four : s.nd.own.val.length = 4 := s.nd.own.property
      have := ready.own_len
      obtain ⟨old, read, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.own.to_slice place (by simp [Slice.length, Array.val_to_slice, four]; omega))
      rw [array_as_ref_eq, Std.bind_ok, read, Std.bind_ok]
      cases old.state <;> simp only [Std.bind_ok, Std.WP.spec_ok]
    · rw [Std.WP.spec_ok]; trivial
  refine Std.WP.spec_bind (Pₘ := RowsSame s) ?_ fun s1 same1 => ?_
  · split
    · rw [Std.WP.spec_ok]; exact ⟨rfl, rfl, rfl, rfl, rfl, ready⟩
    · exact drop_owed_na_rows ready address
  refine Std.WP.spec_bind (withdraw_own_rows same1.ready address) fun s2 gone => ?_
  have rows2 := gone.rows
  rw [same1.own, same1.own_len] at rows2
  have len2 := gone.ready.rows_length
  rw [rows2] at len2
  rw [own_capacity_eq, Std.bind_ok]
  split
  · rename_i full
    rw [Std.WP.spec_ok]
    have full : s2.nd.own_len.val = 4 := by rw [full]; rfl
    refine ⟨.inr ⟨.inr (by omega), ?_⟩, .inr ⟨.inr (by omega), told_of (gone.up.trans same1.up)⟩,
      gone.device_mtu.trans same1.device_mtu, gone.ready⟩
    rw [rows2]
    refine List.filter_sublist.eq_of_length_le ?_
    rw [len2, ready.rows_length, full]
    exact ready.own_len
  rename_i notFull
  have room : s2.nd.own_len.val < 4 := by
    have : s2.nd.own_len.val ≠ 4 := fun e => notFull (UScalar.eq_of_val_eq e)
    have := gone.ready.own_len
    omega
  refine Std.WP.spec_bind (Pₘ := fun r => r.1 = s2.medium) (by cases s2.medium <;> simp only [Std.WP.spec_ok])
    fun ⟨m, ethernet⟩ sameMedium => ?_
  obtain rfl : m = s2.medium := sameMedium
  refine Std.WP.spec_bind (Pₘ := fun _ => True) (by cases s2.nd.enabled <;> simp only [Std.WP.spec_ok])
    fun ⟨on, off⟩ _ => ?_
  refine Std.WP.spec_bind (enable_rows gone.ready now (ethernet && off) on) fun s3 same3 => ?_
  refine Std.WP.spec_bind (new_own_rows same3.ready now address anycast) fun ⟨own, s4⟩ ⟨new, same4⟩ => ?_
  refine Std.WP.spec_bind (Pₘ := fun r => r.1 = own.state ∧ (r.2 = true ↔ own.state = .Assigned))
    (by cases own.state <;> simp [Std.WP.spec_ok]) fun ⟨state, assigned⟩ ⟨sameState, isAssigned⟩ => ?_
  obtain rfl : state = own.state := sameState
  have own4 : s4.nd.own = s2.nd.own := same4.own.trans same3.own
  have len4 : s4.nd.own_len = s2.nd.own_len := same4.own_len.trans same3.own_len
  have room4 : s4.nd.own_len.val < 4 := by rw [len4]; exact room
  have four4 : s4.nd.own.val.length = 4 := s4.nd.own.property
  obtain ⟨⟨old, back⟩, write, -, backs⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s4.nd.own.to_slice s4.nd.own_len
      (by simp only [Slice.length, Array.val_to_slice, four4]; exact room4))
  obtain ⟨len, more, moreVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s4.nd.own_len) (y := 1#usize) (by scalar_tac))
  have written : (arrayMutBack s4.nd.own (back own)).val = s4.nd.own.val.set s4.nd.own_len.val own := by
    have put : (back own).val = s4.nd.own.val.set s4.nd.own_len.val own := by
      rw [show back own = s4.nd.own.to_slice.set s4.nd.own_len own from congrFun backs own, slice_set_val,
        Array.val_to_slice]
    exact (arrayMutBack_val s4.nd.own (back own) (by rw [put, List.length_set, four4]; rfl)).trans put
  have fresh : ∀ held ∈ s4.nd.own.val.take s4.nd.own_len.val, held.address ≠ own.address := by
    rw [own4, len4, rows2, new.1]
    intro held inside
    exact bne_iff_ne.mp (List.mem_filter.mp inside).2
  obtain ⟨rows, done⟩ := append_row same4.ready room4 fresh written (by simpa using moreVal)
    (core.num.U64.wrapping_add s4.nd.generation 1#u64)
  rw [show s4.nd.own.val.take s4.nd.own_len.val = _ by rw [own4, len4, rows2]] at rows
  have medium : s3.medium = s.medium := same3.medium.trans (gone.medium.trans same1.medium)
  rw [medium] at new
  have up : upParts s4 = upParts s := same4.up.trans (same3.up.trans (gone.up.trans same1.up))
  have report : newReport s.medium address anycast = if assigned = true then [.Address (.Assigned address)] else [] := by
    have state := new.2.2
    unfold newReport
    cases medium' : s.medium <;> cases anycast <;> simp only [medium'] at state ⊢ <;>
      first
        | rw [ite_eq_left (isAssigned.mpr state)]
        | rw [ite_eq_right fun yes => by rw [isAssigned.mp yes] at state; exact nomatch state.1]
  have result : ∀ {s' : lm.State}, s'.nd.own = arrayMutBack s4.nd.own (back own) → s'.nd.own_len = len →
      s'.device_mtu = s4.device_mtu → LinkReady s' →
      toldUp s' = tells s (if assigned = true then [.Address (.Assigned address)] else []) →
      Installed s address anycast s' := by
    intro s' own' len' mtu' ready' told
    refine ⟨.inl ⟨usable, by omega, own, new, ?_⟩, .inl ⟨usable, by omega, by rw [report]; exact told⟩,
      mtu'.trans (same4.device_mtu.trans (same3.device_mtu.trans (gone.device_mtu.trans same1.device_mtu))), ready'⟩
    rw [own', len']
    exact rows
  simp only [Std.bind_ok, uncurry_apply_pair, link_places, write, more, lift]
  split <;> rename_i isNow
  · refine Std.WP.spec_bind (Pₘ := fun _ => True) (by split <;> simp only [Std.WP.spec_ok]) fun due _ => ?_
    refine Std.WP.spec_bind (owe_up_rows done.unread _) fun ⟨_, s5⟩ ⟨sameNd, mtu5, ready5, told⟩ => ?_
    change s5.nd = _ at sameNd
    rw [uncurry_apply_pair, Std.WP.spec_ok]
    refine result (by rw [sameNd]) (by rw [sameNd]) mtu5 ready5 ?_
    rw [ite_eq_left isNow]
    exact told.trans (tells_of up _)
  · rw [Std.WP.spec_ok]
    refine result rfl rfl rfl done ?_
    rw [ite_eq_right isNow, tells_nil]
    exact told_of up

/-- What a request for an address leaves of the rows. An install with a lifetime changes nothing
(stateless autoconfiguration is outside the claim). -/
def Requested (a : lm.State) : fictionet_interface_packets.AddressRequest → lm.State → Prop
  | .Install address anycast none none, b => Installed a address anycast b
  | .Install _ _ _ _, b => b = a
  | .Withdraw address, b => Withdrawn a address b

/-- **A request for an address returns, and leaves the rows `Requested` says.** -/
theorem request_rows {s : lm.State} (ready : LinkReady s) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request lm.mem s now request ⦃ s' => Requested s request s' ⦄ := by
  unfold discovery.Link.request
  cases request with
  | Withdraw address => exact withdraw_rows ready address
  | Install address anycast preferred valid =>
    cases preferred <;> cases valid
    case none.none => exact install_rows ready now address anycast
    all_goals exact (Std.WP.spec_ok _).mpr rfl

end LinkLayerReady

/-! ## The ARP table -/

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

open LinkLayerTop

/-- A step that leaves the ARP table as it is, and the number of places of each table. -/
def PlacesKept (a b : lm.State) : Prop := TableKept a b ∧ tablePlaces b = tablePlaces a

theorem PlacesKept.refl (a : lm.State) : PlacesKept a a := ⟨.refl a, rfl⟩

theorem PlacesKept.trans {a b c : lm.State} (first : PlacesKept a b) (next : PlacesKept b c) : PlacesKept a c :=
  ⟨first.1.trans next.1, next.2.trans first.2⟩

theorem StepKept.places_kept {a b : lm.State} (step : StepKept a b) : PlacesKept a b := ⟨step.table, step.places⟩

theorem withdraw_own_places_kept {s s' : lm.State} {address : U128}
    (h : discovery.Link.withdraw_own lm.mem s address = ok s') : PlacesKept s s' := by
  unfold discovery.Link.withdraw_own at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .refl _
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; exact .refl _

theorem withdraw_places_kept {s s' : lm.State} {address : U128}
    (h : discovery.Link.withdraw lm.mem s address = ok s') : PlacesKept s s' := by
  unfold discovery.Link.withdraw at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  exact (drop_owed_na_step_kept hs1).places_kept.trans (withdraw_own_places_kept h)

theorem new_own_places_kept {s s' : lm.State} {now : U64} {address : U128}
    {anycast : Bool} {own : nd.Own}
    (h : discovery.Link.new_own lm.mem s now address anycast = ok (own, s')) :
    PlacesKept s s' := by
  unfold discovery.Link.new_own at h
  obtain ⟨_, _, read, h⟩ := bind_pair_ok_elim h
  cases LinkEffect.medium_is read
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, drawn, h⟩ := bind_pair_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    have kept := schedule_step_kept hs1
    exact ⟨kept.table, kept.places.trans (by simp only [tablePlaces, LinkEffect.Nd.draw_nonce_cache drawn])⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact .refl _

theorem install_places_kept {s s' : lm.State} {now : U64} {address : U128}
    {anycast : Bool}
    (h : discovery.Link.install lm.mem s now address anycast = ok s') :
    PlacesKept s s' := by
  unfold discovery.Link.install at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .refl _
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : PlacesKept s s1 := by
      split at hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact .refl _
      · exact (drop_owed_na_step_kept hs1).places_kept
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 := h1.trans (withdraw_own_places_kept hs2)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h2
    · obtain ⟨_, _, read, h⟩ := bind_pair_ok_elim h
      cases LinkEffect.medium_is read
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
      have h3 : PlacesKept s2 s3 := by
        split at hs3
        · obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, _, drawn, hs3⟩ := bind_pair_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          have kept := schedule_step_kept hs3
          exact ⟨kept.table, kept.places.trans (by simp only [tablePlaces, LinkEffect.Nd.draw_cache drawn])⟩
        · rw [ok.injEq] at hs3; rw [← hs3]; exact .refl _
      obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
      have h4 := (h2.trans h3).trans (new_own_places_kept hs4)
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, s5, hs5, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact h4.trans (owe_up_step_kept hs5).places_kept
      · rw [ok.injEq] at h; rw [← h]; exact h4

theorem request_step_kept {s s' : lm.State} {now : U64} {req : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request lm.mem s now req = ok s') : StepKept s s' := by
  unfold discovery.Link.request at h
  cases req with
  | Install address anycast preferred valid =>
    dsimp only at h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact .refl s
    · have kept := install_places_kept h
      refine ⟨kept.1, fun ready => ?_, kept.2⟩
      have post := install_rows ready now address anycast
      rw [h, Std.WP.spec_ok] at post
      exact post.ready
  | Withdraw address =>
    have h : discovery.Link.withdraw lm.mem s address = ok s' := h
    have kept := withdraw_places_kept h
    refine ⟨kept.1, fun ready => ?_, kept.2⟩
    have post := withdraw_rows ready address
    rw [h, Std.WP.spec_ok] at post
    exact post.ready

end LinkLayerArp

/-! ## An install of an address the link does not hold

What a run that returned did to the rows. It asks only that the count fits the table and that no address is
held twice, so it holds on a link that is not ready too. -/

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

section Rows

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
  {s s₁ s' : Link M A N O N6 R6 D6 Ow OU}

/-- A step that leaves the link's IPv6 addresses and its device MTU as they are. -/
structure RowsKept (s s' : Link M A N O N6 R6 D6 Ow OU) : Prop where
  own : s'.nd.own = s.nd.own
  own_len : s'.nd.own_len = s.nd.own_len
  device_mtu : s'.device_mtu = s.device_mtu

theorem RowsKept.trans (first : RowsKept s s₁) (second : RowsKept s₁ s') : RowsKept s s' :=
  ⟨second.own.trans first.own, second.own_len.trans first.own_len, second.device_mtu.trans first.device_mtu⟩

theorem RowsKept.of_keeps {changed : List LinkRecord.Part} (keeps : LinkRecord.Keeps changed s s')
    (own : .ndOwn ∉ changed := by decide) (own_len : .ndOwnLen ∉ changed := by decide)
    (device_mtu : .deviceMtu ∉ changed := by decide) : RowsKept s s' :=
  ⟨keeps .ndOwn own, keeps .ndOwnLen own_len, keeps .deviceMtu device_mtu⟩

end Rows

/-- The link's IPv6 address rows after an install of `address`, which it did not hold: the address comes last when
IPv6 is on, it is one an interface can have, and a row is free; otherwise the rows are as they were. -/
theorem install_missing_rows {s s' : lm.State} {now : U64} {address : U128} {anycast : Bool}
    (small : s.nd.own_len.val ≤ 4) (distinct : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup)
    (missing : ∀ row ∈ s.nd.own.val.take s.nd.own_len.val, row.address ≠ address)
    (run : discovery.Link.request lm.mem s now (.Install address anycast none none) = ok s') :
    s'.device_mtu = s.device_mtu ∧
      (((1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∧ s.nd.own_len.val < 4 ∧
          s'.nd.own_len.val = s.nd.own_len.val + 1 ∧
          ∃ row, row.address = address ∧
            s'.nd.own.val.take s'.nd.own_len.val = s.nd.own.val.take s.nd.own_len.val ++ [row]) ∨
        (¬ ((1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∧ s.nd.own_len.val < 4) ∧
          s'.nd.own_len.val = s.nd.own_len.val ∧
          s'.nd.own.val.take s'.nd.own_len.val = s.nd.own.val.take s.nd.own_len.val)) := by
  have least : nd.MIN_LINK_MTU.val = 1280 := by simp [nd.MIN_LINK_MTU]
  unfold discovery.Link.request at run
  simp only [core.option.Option.is_some, Option.isSome, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at run
  unfold discovery.Link.install at run
  rw [ipv6_disabled_eq, Std.bind_ok, (is_multicast_spec address).1, Std.bind_ok] at run
  split at run
  · rename_i refused
    cases Library.ok_inj run
    refine ⟨rfl, .inr ⟨?_, rfl, rfl⟩⟩
    rintro ⟨⟨mtu, above, unicast⟩, -⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at refused
    rcases refused with ((low | zero) | one) | multicast
    · have low : s.device_mtu.val < nd.MIN_LINK_MTU.val := low
      omega
    · rw [zero] at above; exact absurd above (by decide)
    · rw [one] at above; exact absurd above (by decide)
    · exact unicast multicast
  rename_i allowed
  have usable : 1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at allowed
    obtain ⟨⟨⟨mtu, zero⟩, one⟩, unicast⟩ := allowed
    have mtu : ¬ s.device_mtu.val < nd.MIN_LINK_MTU.val := mtu
    have zero : address.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq e)
    have one : address.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq e)
    exact ⟨by omega, by omega, unicast⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨keepNa, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨s1, drop, run⟩ := Library.bind_ok_inv run
  have kept1 : RowsKept s s1 := by
    cases keepNa with
    | true =>
      simp only [↓reduceIte] at drop
      cases Library.ok_inj drop
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at drop
      exact .of_keeps (drop_owed_na_keeps_parts lm.mem drop)
  -- the address is not held, so nothing is withdrawn
  obtain ⟨s2, withdraw, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, gone⟩ := withdraw_own_pure s1 address (by rw [kept1.own_len]; exact small)
    (by rw [kept1.own, kept1.own_len]; exact distinct)
  cases Library.ok_inj (withdraw.symm.trans gone.run)
  have rows2 : s2.nd.own.val.take s2.nd.own_len.val = s.nd.own.val.take s.nd.own_len.val := by
    rw [gone.take_eq, kept1.own, kept1.own_len, List.filter_eq_self]
    exact fun row held => bne_iff_ne.mpr (missing row held)
  have mtu2 : s2.device_mtu = s.device_mtu := by rw [gone.frame]; exact kept1.device_mtu
  have size2 : s2.nd.own.val.length = 4 := s2.nd.own.property
  have size : s.nd.own.val.length = 4 := s.nd.own.property
  have len2 : s2.nd.own_len.val = s.nd.own_len.val := by
    have fits : s2.nd.own_len.val ≤ 4 := by
      have count := gone.own_len
      rw [kept1.own_len] at count
      split at count <;> omega
    have same := congrArg List.length rows2
    rw [List.length_take, List.length_take, size2, size] at same
    omega
  obtain ⟨cap, capacity, run⟩ := Library.bind_ok_inv run
  have four : cap.val = 4 := by
    rw [own_capacity_eq] at capacity
    rw [← Library.ok_inj capacity]
    rfl
  by_cases full : s2.nd.own_len = cap
  · simp only [full, ↓reduceIte, ok.injEq] at run
    subst run
    refine ⟨mtu2, .inr ⟨fun both => ?_, len2, rows2⟩⟩
    have : s2.nd.own_len.val = cap.val := congrArg _ full
    omega
  simp only [full, ↓reduceIte] at run
  have room : s.nd.own_len.val < 4 := by
    have : s2.nd.own_len.val ≠ cap.val := fun same => full (UScalar.eq_of_val_eq same)
    omega
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨s3, start, run⟩ := Library.bind_ok_inv run
  have kept3 : RowsKept s2 s3 := by
    split at start
    · obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      obtain ⟨⟨_, _⟩, draw, start⟩ := Library.bind_ok_inv start
      obtain ⟨own, own_len⟩ := Nd.draw_own draw
      obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      have timed := RowsKept.of_keeps (schedule_keeps_parts lm.mem start)
      exact ⟨timed.own.trans own, timed.own_len.trans own_len, timed.device_mtu⟩
    · cases Library.ok_inj start
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨own, s4⟩, make, run⟩ := Library.bind_ok_inv run
  obtain ⟨named, own4, len4, mtu4⟩ := new_own_rows_kept make
  have kept := kept3.trans ⟨own4, len4, mtu4⟩
  obtain ⟨⟨state, assigned⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨places, back⟩, mutable, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, rowBack⟩, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  have last : s'.nd.own = back (rowBack { own with state := state }) ∧ s'.nd.own_len = count ∧
      s'.device_mtu = s4.device_mtu := by
    cases assigned with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
      subst run
      exact ⟨rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, owe, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have same := RowsKept.of_keeps (queue_up_keeps_parts lm.mem ((owe_up_run lm.mem).mp owe))
      exact ⟨same.own, same.own_len, same.device_mtu⟩
  simp only [link_places, ok.injEq, Prod.mk.injEq] at mutable
  obtain ⟨rfl, rfl⟩ := mutable
  have size4 : s4.nd.own.val.length = 4 := s4.nd.own.property
  obtain ⟨place, placed, -, written⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s4.nd.own.to_slice s4.nd.own_len
      (by simp [Array.val_to_slice, size4, kept.own_len]; omega))
  have rowBackEq : rowBack = place.2 := congrArg Prod.snd (Library.ok_inj (row.symm.trans placed))
  have value : (place.2 { own with state := state }).val =
      s4.nd.own.val.set s4.nd.own_len.val { own with state := state } := by
    rw [written]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
  have table : s'.nd.own.val = s2.nd.own.val.set s2.nd.own_len.val { own with state := state } := by
    rw [last.1, rowBackEq, arrayMutBack_val _ _ (by rw [value]; simp), value, kept.own, kept.own_len]
  have longer : s'.nd.own_len.val = s2.nd.own_len.val + 1 := by
    rw [last.2.1, Library.add_val counted, kept.own_len]
    rfl
  refine ⟨(last.2.2.trans kept.device_mtu).trans mtu2,
    .inl ⟨usable, room, by omega, { own with state := state }, named, ?_⟩⟩
  rw [table, longer, List.take_succ_eq_append_getElem (by rw [List.length_set, size2]; omega),
    List.take_set_of_le (le_refl _), List.getElem_set_self, rows2]

end LinkEffect
