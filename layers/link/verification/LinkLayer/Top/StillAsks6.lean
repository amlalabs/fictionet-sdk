import LinkLayer.Lemmas.Nd.Wire.OwnPlace
import LinkLayer.Top.CalledTables
import LinkLayer.Top.LookupOwed6
import LinkLayer.Top.WaitsAfterPrepare

/-! # Link looks an IPv6 hop up

Link answers `Later` for an IPv6 hop and is asked to look it up. Then the lookup goes on, or it waits for an address to
ask from, or Link owes IP a notice, or no entry of the Neighbor Cache gives its place to it (`LinkCalled.looks_up6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b link headed asked : ArrayLink} {address : U128} {now : U64}

/-- No entry of the Neighbor Cache gives its place to a lookup of `address`. -/
def NoPlace6 (link : ArrayLink) (address : U128) : Prop :=
  ∃ claim, discovery.Link.claim_of Mem link address .Multicast = ok claim ∧ nd.Nd.victim Mem link.nd claim = ok 8#usize

/-- An address has one entry. -/
private theorem one_row (distinct : CacheNodup a) {row other : nd.Neighbour6} (member : row ∈ a.nd.cache.val)
    (there : other ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) (same : row.address = other.address) : row = other := by
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨j, inside', rfl⟩ := List.getElem_of_mem there
  by_cases is : i = j
  · subst is; rfl
  · exact absurd same (distinct i j (by simpa using inside) (by simpa using inside') is _ _
      (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside') some_ (same ▸ some_))

/-- Link may look `address` up, or looks it up, and does not know it. -/
private structure MayAsk6 (link : ArrayLink) (address : U128) : Prop where
  specified : address ≠ 0#u128
  notLoopback : address ≠ 1#u128
  unicast : nd.is_multicast address = ok false
  token : link.resolution_serial = core.num.U64.MAX → RowOpen6 link address
  source : nd.Nd.assigned_source Mem link.nd = ok 0#u128 → NoSource6 link
  unknown : ∀ row ∈ link.nd.cache.val, row.address = address → LooksUp row

private theorem MayAsk6.looked_up (ask : MayAsk6 a address) (distinct : CacheNodup a) (places : 0 < a.upward_notices.val)
    (width : a.owed_up_len.val ≤ 32) (run : discovery.Link.resolve6_now Mem a now address = ok b) :
    LookupOwed6 b address ∨ NoPlace6 b address := by
  cases (resolve6_now_effect Mem _ _ _ _).mp run with
  | stays why =>
    cases why with
    | unaskable group no =>
      rcases no with none_ | zero | one | many
      · exact .inl ⟨distinct, places, .inr (.inl (ask.token none_))⟩
      · exact absurd zero ask.specified
      · exact absurd one ask.notLoopback
      · exact absurd (Library.ok_inj ((many ▸ group).symm.trans ask.unicast)) (by decide)
    | held _ place size found =>
      obtain ⟨i, post⟩ := place_spec a.nd address
      obtain rfl := Library.ok_inj (place.symm.trans post.run)
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans size)
      obtain ⟨-, row, read, named⟩ := post.found (by simpa using found)
      have member := List.mem_of_getElem? read
      exact .inl ⟨distinct, places, .inr (.inl ⟨ask.specified, row, member, ask.unknown row member named, named⟩)⟩
    | noSource _ none_ => exact .inl ⟨distinct, places, .inr (.inr (ask.source none_))⟩
    | noCredit _ _ _ denied => exact .inl ⟨distinct, places, .inl (denied_resolution_has_upward_work width denied)⟩
    | full allowed claim full =>
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans allowed.wanted.size)
      exact .inr ⟨_, claim, full⟩
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full _ claim full => exact .inr ⟨_, claim, full⟩
    | exhaustedFresh _ _ _ _ _ _ _ exhausted =>
      rw [(apply6Exhausted_eq_false _ _ _).mpr fun _ _ => allowed.wanted.serial] at exhausted
      cases exhausted
    | exhaustedUpdate found | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp =>
      cases (give_up_place_effect Mem _ _ _ _).mp giveUp with
      | resolving _ _ capacity queue =>
        obtain rfl := Library.ok_inj ((up_capacity_spec _).symm.trans capacity)
        cases (queue_up_effect Mem _ _ _ _ _).mp queue with
        | full full => exact .inl ⟨distinct, places, .inl (Nat.lt_of_lt_of_le (by decide) full)⟩
    | fresh _ _ _ _ new =>
      exact .inl (.opened distinct places ask.specified (absent_of_place ask.specified absent) rfl new)

/-- Link answers `Later` for an IPv6 hop before its timer. -/
private theorem may_ask6 (eth : EthernetAt a) (early : a.now.val < a.due.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize} (to_ : request.next_hop = .V6 hop)
    (later : linkLayer.header a request = ok (.Later, headed)) :
    a.medium = .Ethernet ∧ Link.ipv6_disabled Mem a = ok false ∧ MayAsk6 a (core.num.U128.from_be_bytes hop) := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  cases (header_effect Mem a request _).mp (header_answer_of_ok Mem a headed request _ later) with
  | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
  | v6 enabled _ ethernet hop6 send =>
    obtain rfl := fictionet_core.addresses.Address.V6.inj (to_.symm.trans hop6)
    have mtu : 1280 ≤ a.device_mtu.val := by rw [min_link_mtu_eq] at enabled; scalar_tac
    cases send with
    | waiting usable unknown warm room =>
      obtain ⟨specified, notLoopback⟩ := not_or.mp usable
      obtain ⟨_, dest, group, host⟩ := destination_v6_spec a _ mtu
      obtain rfl := Library.ok_inj (dest.symm.trans unknown)
      have single : ¬ _ = 255#u8 := fun is => by obtain ⟨_, some_, -⟩ := group is; cases some_
      have unresolved := (host single).symm.trans unknown
      refine ⟨ethernet, ipv6_disabled_false Mem a mtu, specified, notLoopback, ?_, fun max => ?_, fun none_ => ?_,
        fun row member named => ?_⟩
      · rw [(is_multicast_spec _).1, (is_multicast_spec _).2]
        exact congrArg ok (Bool.eq_false_iff.mpr (mt (isMulticast_from_be_bytes _).mp single))
      · obtain ⟨token, going⟩ := room.resolve_left (not_not.mpr max)
        obtain ⟨_, read, holds⟩ := resolving_v6_read a request
        obtain rfl := (Library.ok_pair_inj ((resolving_v6_of_next a request to_ going).symm.trans read)).1
        obtain ⟨_, _, row, next, -, -, here, named, live, looks, -⟩ := holds _ rfl
        obtain rfl := fictionet_core.addresses.Address.V6.inj (to_.symm.trans next)
        exact ⟨specified, row, List.mem_of_getElem? here, ⟨looks, live⟩, named⟩
      · obtain ⟨_, source, ⟨i, inside, own, read, -, zero⟩ | ⟨-, none_'⟩⟩ := assigned_source_first a.nd inv.own_len_le
        · exact absurd (zero.trans (Library.ok_inj (source.symm.trans none_))) (inv.own_nonzero i inside own read).1
        · exact none_'
      · have some_ : row.address ≠ 0#u128 := named ▸ specified
        have live : row.failed = false := Bool.eq_false_iff.mpr fun failed => by
          obtain ⟨_, run, cools⟩ := resolution_failed6_lookup inv hop specified
          obtain rfl := Library.ok_inj (warm.symm.trans run)
          exact Bool.false_ne_true (cools.mpr ⟨row, member, named, failed, early.trans_le (inv.due_bound.2.2.1 row member some_).1⟩)
        obtain ⟨_, run, value⟩ := resolved_spec a.nd (core.num.U128.from_be_bytes hop)
        obtain rfl := Library.ok_inj (unresolved.symm.trans run)
        cases first : a.nd.cache.val.find? (fun nb => nb.address != 0#u128 &&
            decide (ip6Of nb.address = ip6Of (core.num.U128.from_be_bytes hop))) with
        | none => exact absurd (List.find?_eq_none.mp first row member) (by simp [named, specified])
        | some other =>
          have found := List.find?_some first
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at found
          obtain rfl := one_row inv.cache_nodup member (List.mem_of_find?_eq_some first) some_ (named.trans (ip6Of_inj found.2).symm)
          rw [first] at value
          by_contra known
          simp [live, show row.entry.reach ≠ .Incomplete from fun looks => known ⟨looks, live⟩] at value

/-- Link had nothing to do, answered `Later` for an IPv6 hop and was asked to look it up. -/
theorem LinkCalled.looks_up6 {defers : Prop} (called : LinkCalled .DEFAULT defers link) (eth : EthernetAt headed)
    (idle : Idle link) {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : linkLayer.header link request = ok (.Later, headed))
    (ran : linkLayer.want headed link.now request = ok asked) :
    LookupOwed6 asked (core.num.U128.from_be_bytes hop) ∨ NoPlace6 asked (core.num.U128.from_be_bytes hop) := by
  have frame := header_frame Mem later
  have clock : headed.now = link.now := by rw [frame]
  have idle : Idle headed := by rw [frame]; exact ⟨idle.frames, idle.timers⟩
  have again := called.later_again later
  have called := called.header later
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have distinct : CacheNodup headed := inv.cache_nodup
  rcases Nat.eq_zero_or_pos headed.owed_up_len.val with none_ | owed
  · have early := (idle.timers none_).2
    obtain ⟨ethernet, enabled, ask⟩ := may_ask6 eth early to_ again
    rw [want_v6_eq ethernet to_, ← clock, show advancedNow headed.now headed.now = headed.now from
      UScalar.eq_of_val_eq (by rw [advancedNow_val]; omega)] at ran
    rcases resolve6_run ran with ⟨-, off | zero | one | many⟩ | ⟨timed, timers, look⟩
    · exact absurd (Library.ok_inj (off.symm.trans enabled)) (by decide)
    · exact absurd zero ask.specified
    · exact absurd one ask.notLoopback
    · exact absurd (Library.ok_inj (many.symm.trans ask.unicast)) (by decide)
    · split at timers
      · rename_i late
        exact absurd (show headed.due.val ≤ headed.now.val from late) (Nat.not_le.mpr early)
      · obtain rfl := Library.ok_inj timers
        exact ask.looked_up distinct called.notices called.ready.1.owed_up_len look
  · have owes : LookupOwed6 headed (core.num.U128.from_be_bytes hop) := ⟨distinct, called.notices, .inl owed⟩
    exact .inl (want_preserves lookupOwed6Keeper owes ran)

end LinkLayerTop
