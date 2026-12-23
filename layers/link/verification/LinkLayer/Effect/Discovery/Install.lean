import LinkLayer.Effect.Decide
import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Effect.Nd.OwnCapacity
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.WithDest

/-! # The link's own IPv6 addresses: an install and a withdrawal

On a ready link, on either medium, at any clock and with or without room, each returns; `Installed` and
`Withdrawn` say which rows it leaves. On any link they keep the ARP table. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerArp LinkLayerReady

set_option autoImplicit false

namespace LinkLayerReady

/-- What the link has to tell the layer above, the first one first. -/
def toldUp (s : ArrayLink) : List OwedUp := ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32

/-- What the link has to tell once `more` is to be told: with room it goes behind the others, and a full queue
drops it. -/
def tells (s : ArrayLink) (more : List OwedUp) : List OwedUp :=
  if s.owed_up_len.val < s.upward_notices.val then toldUp s ++ more else toldUp s

/-- The parts of the queue to the layer above. -/
def upParts (s : ArrayLink) := (s.owed_up, s.owed_up_start, s.owed_up_len, s.upward_notices)

/-- A step that leaves the rows, and what is to be told, as they are. -/
structure RowsSame (a b : ArrayLink) : Prop where
  up : upParts b = upParts a
  medium : b.medium = a.medium
  device_mtu : b.device_mtu = a.device_mtu
  own : b.nd.own = a.nd.own
  own_len : b.nd.own_len = a.nd.own_len
  ready : LinkReady b

/-- `b` holds the rows of `a` but the one of `address`. -/
structure Withdrawn (a : ArrayLink) (address : U128) (b : ArrayLink) : Prop where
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

theorem told_of {a b : ArrayLink} (up : upParts b = upParts a) : toldUp b = toldUp a := by
  simp only [upParts, Prod.mk.injEq] at up
  rw [toldUp, up.1, up.2.1, up.2.2.1, toldUp]

theorem tells_nil (s : ArrayLink) : tells s [] = toldUp s := by
  unfold tells
  split
  · exact List.append_nil _
  · rfl

theorem tells_of {a b : ArrayLink} (up : upParts b = upParts a) (more : List OwedUp) : tells b more = tells a more := by
  have told := told_of up
  simp only [upParts, Prod.mk.injEq] at up
  rw [tells, told, up.2.2.1, up.2.2.2, tells]

theorem LinkReady.rows_length {s : ArrayLink} (ready : LinkReady s) :
    (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
  have four : s.nd.own.val.length = 4 := s.nd.own.property
  rw [List.length_take, four]
  exact Nat.min_eq_left ready.own_len

theorem withdraw_own_rows {s : ArrayLink} (ready : LinkReady s) (address : U128) :
    discovery.Link.withdraw_own Mem s address ⦃ s' => Withdrawn s address s' ⦄ := by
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
  exact { ready with own_len := len, own_distinct := distinct }

theorem drop_owed_na_rows {s : ArrayLink} (ready : LinkReady s) (address : U128) :
    discovery.Link.drop_owed_na Mem s address ⦃ s' => RowsSame s s' ⦄ := by
  obtain ⟨s', run, frame, -, -, -⟩ := drop_owed_na_spec s address ready.owed_start ready.owed_len
  rw [run, Std.WP.spec_ok]
  exact ⟨by rw [frame]; rfl, by rw [frame], by rw [frame], by rw [frame], by rw [frame],
    (drop_owed_na_step_kept run).ready ready⟩

/-- **A withdrawal removes the address's row and no other.** -/
theorem withdraw_rows {s : ArrayLink} (ready : LinkReady s) (address : U128) :
    discovery.Link.withdraw Mem s address ⦃ s' => Withdrawn s address s' ⦄ := by
  unfold discovery.Link.withdraw
  refine Std.WP.spec_bind (drop_owed_na_rows ready address) fun s1 same => ?_
  refine Std.WP.spec_mono (withdraw_own_rows same.ready address) fun s' gone => ?_
  exact ⟨gone.up.trans same.up, gone.medium.trans same.medium, gone.device_mtu.trans same.device_mtu,
    by rw [gone.rows, same.own, same.own_len], gone.ready⟩

/-- Setting an alarm leaves the rows as they are. -/
theorem schedule_rows {a s : ArrayLink} (same : RowsSame a s) (at_ : U64) :
    Link.schedule Mem s at_ ⦃ s' => RowsSame a s' ⦄ := by
  have ready := fun {s'} (h : Link.schedule Mem s at_ = ok s') => (schedule_step_kept h).ready same.ready
  rw [schedule_spec, Std.WP.spec_ok]
  exact ⟨same.up, same.medium, same.device_mtu, same.own, same.own_len, ready (schedule_spec s at_)⟩

/-- The new row, and the link it goes into. -/
theorem new_own_rows {s : ArrayLink} (ready : LinkReady s) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.new_own Mem s now address anycast
      ⦃ r => NewRow s.medium address anycast r.1 ∧ RowsSame s r.2 ⦄ := by
  obtain ⟨test, tests, needs⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.needs_dad_rfc s.nd.dad_transmits anycast)
  rw [ready.dad_transmits] at needs
  have test_eq : test = !anycast := by rw [needs]; cases anycast <;> rfl
  subst test_eq
  obtain ⟨at_, active, -⟩ := active_at_val now
  obtain ⟨nonce, nonces', drawn, run⟩ := LinkEffect.Nd.draw_nonce_spec Mem s.nd ready.nonces
  unfold discovery.Link.new_own
  rw [tests, active, drawn]
  have quiet : RowsSame s { s with nd := { s.nd with nonces := nonces' } } :=
    ⟨rfl, rfl, rfl, rfl, rfl, { ready with nonces := run.ok }⟩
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
theorem enable_rows {s : ArrayLink} (ready : LinkReady s) (now : U64) (start : Bool) (on : nd.Enabled) :
    (if start = true then do
        let most ← nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64
        let (drawn, n) ← nd.Nd.draw Mem { s.nd with enabled := .Yes, enabled_at := now } most
        let delay ← 1#u64 + drawn
        let later ← lift (core.num.U64.saturating_add now delay)
        let at_ ← discovery.active_at later
        Link.schedule Mem { s with
          nd := { n with solicitations := 0#u8, solicit_at := at_, rs_delay := delay, last_rs := When.Never } } at_
      else ok { s with nd := { s.nd with enabled := on } })
      ⦃ s' => RowsSame s s' ⦄ := by
  split
  · have most : nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64 = ok 999#u64 := by
      simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; rfl
    obtain ⟨drawn, random', run, draw⟩ := LinkEffect.Nd.draw_spec Mem
      { s.nd with enabled := .Yes, enabled_at := now } 999#u64 ready.random
    have small := draw.le (by decide)
    obtain ⟨delay, added, -⟩ := LinkStationSend.ok_of_spec (U64.add_spec (x := 1#u64) (y := drawn) (by scalar_tac))
    obtain ⟨at_, active, -⟩ := active_at_val (core.num.U64.saturating_add now delay)
    rw [most, Std.bind_ok, run]
    simp only [Std.bind_ok, uncurry_apply_pair, added, lift, active]
    have same : RowsSame s { s with nd := { s.nd with
        enabled := .Yes, enabled_at := now, random := random', solicitations := 0#u8, solicit_at := at_,
        rs_delay := delay, last_rs := .Never } } := ⟨rfl, rfl, rfl, rfl, rfl, { ready with random := draw.ok }⟩
    exact schedule_rows same at_
  · rw [Std.WP.spec_ok]
    exact ⟨rfl, rfl, rfl, rfl, rfl, ready.unread⟩

/-- A notice to the layer above leaves the rows as they are, and is told after the others or dropped. -/
theorem owe_up_rows {s : ArrayLink} (ready : LinkReady s) (item : OwedUp) :
    Link.owe_up Mem s item ⦃ r => r.2.nd = s.nd ∧ r.2.device_mtu = s.device_mtu ∧ LinkReady r.2 ∧
      toldUp r.2 = tells s [item] ⦄ := by
  obtain ⟨b, s', post⟩ := owe_up_any_spec s item ready.owed_up_start ready.owed_up_len
    (ready.upward_notices.trans (by decide))
  rw [post.run, Std.WP.spec_ok]
  refine ⟨by rw [post.frame], by rw [post.frame], (owe_up_step_kept post.run).ready ready, ?_⟩
  unfold tells
  split <;> rename_i room
  · obtain ⟨_, told⟩ := owe_up_spec s item ready.owed_up_start (ready.upward_notices.trans (by decide)) room
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (post.run.symm.trans told.run)
    exact told.ring
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj (post.run.symm.trans
      ((LinkEffect.owe_up_effect Mem _ _ _ _).mpr (.full (Nat.le_of_not_lt room))))
    rfl

/-- A row put after the held ones. -/
theorem append_row {s : ArrayLink} (ready : LinkReady s) (room : s.nd.own_len.val < 4) {row : nd.Own}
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
structure Installed (a : ArrayLink) (address : U128) (anycast : Bool) (b : ArrayLink) : Prop where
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
theorem install_rows {s : ArrayLink} (ready : LinkReady s) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.install Mem s now address anycast ⦃ s' => Installed s address anycast s' ⦄ := by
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
  have result : ∀ {s' : ArrayLink}, s'.nd.own = arrayMutBack s4.nd.own (back own) → s'.nd.own_len = len →
      s'.device_mtu = s4.device_mtu → LinkReady s' →
      toldUp s' = tells s (if assigned = true then [.Address (.Assigned address)] else []) →
      Installed s address anycast s' := by
    intro s' own' len' mtu' ready' told
    refine ⟨.inl ⟨usable, by omega, own, new, ?_⟩, .inl ⟨usable, by omega, by rw [report]; exact told⟩,
      mtu'.trans (same4.device_mtu.trans (same3.device_mtu.trans (gone.device_mtu.trans same1.device_mtu))), ready'⟩
    rw [own', len']
    exact rows
  simp only [Std.bind_ok, uncurry_apply_pair, array_as_mut_eq, write, more, lift]
  split <;> rename_i isNow
  · refine Std.WP.spec_bind (owe_up_rows done _) fun ⟨_, s5⟩ ⟨sameNd, mtu5, ready5, told⟩ => ?_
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
def Requested (a : ArrayLink) : fictionet_interface_packets.AddressRequest → ArrayLink → Prop
  | .Install address anycast none none, b => Installed a address anycast b
  | .Install _ _ _ _, b => b = a
  | .Withdraw address, b => Withdrawn a address b

/-- **A request for an address returns, and leaves the rows `Requested` says.** -/
theorem request_rows {s : ArrayLink} (ready : LinkReady s) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request Mem s now request ⦃ s' => Requested s request s' ⦄ := by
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

open LinkLayerTop

theorem withdraw_own_table_kept {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.withdraw_own Mem s address = ok s') : TableKept s s' := by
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

theorem withdraw_table_kept {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.withdraw Mem s address = ok s') : TableKept s s' := by
  unfold discovery.Link.withdraw at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  exact (drop_owed_na_step_kept hs1).table.trans (withdraw_own_table_kept h)

theorem new_own_table_kept {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool} {own : nd.Own}
    (h : discovery.Link.new_own Mem s now address anycast = ok (own, s')) :
    TableKept s s' := by
  unfold discovery.Link.new_own at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact (schedule_step_kept hs1).table
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact .refl _

theorem install_table_kept {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool}
    (h : discovery.Link.install Mem s now address anycast = ok s') :
    TableKept s s' := by
  unfold discovery.Link.install at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .refl _
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : TableKept s s1 := by
      split at hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact .refl _
      · exact (drop_owed_na_step_kept hs1).table
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 := h1.trans (withdraw_own_table_kept hs2)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h2
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
      have h3 : TableKept s2 s3 := by
        split at hs3
        · obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, _, -, hs3⟩ := bind_pair_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          exact (schedule_step_kept hs3).table
        · rw [ok.injEq] at hs3; rw [← hs3]; exact .refl _
      obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
      have h4 := (h2.trans h3).trans (new_own_table_kept hs4)
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, s5, hs5, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact h4.trans (owe_up_step_kept hs5).table
      · rw [ok.injEq] at h; rw [← h]; exact h4

theorem request_step_kept {s s' : ArrayLink} {now : U64} {req : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request Mem s now req = ok s') : StepKept s s' := by
  unfold discovery.Link.request at h
  cases req with
  | Install address anycast preferred valid =>
    dsimp only at h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact .refl s
    · refine ⟨install_table_kept h, fun ready => ?_⟩
      have post := install_rows ready now address anycast
      rw [h, Std.WP.spec_ok] at post
      exact post.ready
  | Withdraw address =>
    have h : discovery.Link.withdraw Mem s address = ok s' := h
    refine ⟨withdraw_table_kept h, fun ready => ?_⟩
    have post := withdraw_rows ready address
    rw [h, Std.WP.spec_ok] at post
    exact post.ready

end LinkLayerArp
