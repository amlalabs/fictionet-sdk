import AddressOctets
import LinkLayer.Effect.CachedLink
import LinkLayer.Effect.Constants
import LinkLayer.Lemmas.StationSend.Broadcast

/-! # `Link::destination_slot`: the link address of a next hop

169.254.255.255 is answered as broadcast first of all. Any other IPv4 next hop is
answered from the hint, then as broadcast or multicast, then from the ARP table, with the place of its row. An IPv6 next hop is answered as
multicast or from the ND cache, never with a place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- 169.254.255.255 is answered as broadcast, whatever the ARP table and the hint hold. -/
theorem destination_slot_link_local (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (a : Std.Array U8 4#usize) (all : core.num.U32.from_be_bytes a = LINK_LOCAL_BROADCAST) :
    Link.destination_slot mem s (.V4 a) = ok (some BROADCAST, core.num.Usize.MAX) := by
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok, all, ↓reduceIte]

/-- An IPv4 next hop the hint holds at the link's time is answered from the
hint, with no place, unless it is 169.254.255.255. -/
theorem destination_slot_v4_cached (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (a : Std.Array U8 4#usize) (link : Std.Array U8 6#usize)
    (other : core.num.U32.from_be_bytes a ≠ LINK_LOCAL_BROADCAST)
    (cached : Link.cached_link mem s (core.num.U32.from_be_bytes a) s.now = ok (some link)) :
    Link.destination_slot mem s (.V4 a) = ok (some link, core.num.Usize.MAX) := by
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok]
  rw [ite_eq_right other, cached, Std.bind_ok]

/-- An IPv6 next hop is answered with no place. -/
theorem destination_slot_v6_slot (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 16#usize}
    {d : Option (Std.Array U8 6#usize)} {slot : Usize}
    (run : Link.destination_slot mem s (.V6 a) = ok (d, slot)) : slot = core.num.Usize.MAX := by
  unfold Link.destination_slot at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · exact (Prod.mk.inj (Library.ok_inj run)).2.symm
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      exact (Prod.mk.inj (Library.ok_inj run)).2.symm
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      exact (Prod.mk.inj (Library.ok_inj run)).2.symm

/-- 255.255.255.255 is answered as broadcast unless the hint holds it. -/
theorem destination_slot_broadcast (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (a : Std.Array U8 4#usize) (all : core.num.U32.from_be_bytes a = core.num.U32.MAX)
    (cold : Link.cached_link mem s core.num.U32.MAX s.now = ok none) :
    Link.destination_slot mem s (.V4 a) = ok (some BROADCAST, core.num.Usize.MAX) := by
  have other : core.num.U32.MAX ≠ LINK_LOCAL_BROADCAST := by rw [link_local_broadcast_eq]; decide
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok, all, other, cold, ↓reduceIte]

/-- An IPv4 group is answered with its Ethernet group unless the hint holds it. -/
theorem destination_slot_v4_group (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (a : Std.Array U8 4#usize) (group : (a.val[0]'(by rw [a.property]; decide)).val / 16 = 14)
    (limited : core.num.U32.from_be_bytes a ≠ core.num.U32.MAX)
    (cold : Link.cached_link mem s (core.num.U32.from_be_bytes a) s.now = ok none) :
    Link.destination_slot mem s (.V4 a) =
      ok (some (Std.Array.make 6#usize [1#u8, 0#u8, 94#u8, a.val[1]'(by rw [a.property]; decide) &&& 127#u8,
        a.val[2]'(by rw [a.property]; decide), a.val[3]'(by rw [a.property]; decide)]), core.num.Usize.MAX) := by
  have read (i : Usize) (inside : i.val < a.val.length) : Array.index_usize a i = ok (a.val[i.val]) := by
    obtain ⟨b, run, value⟩ := Library.ok_of_spec (Array.index_usize_spec a i inside)
    rw [run, value]
  have length : a.val.length = 4 := a.property
  obtain ⟨top, shift, value, _⟩ := Library.ok_of_spec
    (U8.ShiftRight_IScalar_spec (a.val[0]'(by rw [length]; decide)) 4#i32 (by decide) (by decide))
  have is : top = 14#u8 := UScalar.eq_of_val_eq (by
    rw [value, Nat.shiftRight_eq_div_pow]
    exact group)
  have first : Array.index_usize a 0#usize = ok (a.val[0]'(by rw [length]; decide)) :=
    read 0#usize (by rw [length]; decide)
  have other : core.num.U32.from_be_bytes a ≠ LINK_LOCAL_BROADCAST := fun linkLocal => by
    have same : a = Std.Array.make 4#usize [169#u8, 254#u8, 255#u8, 255#u8] :=
      AddressOctets.u32_from_be_bytes_inj _ _ (by rw [linkLocal, link_local_broadcast_eq]; decide)
    subst same
    exact absurd group (by decide)
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok, cold, limited, other, ↓reduceIte, first, shift, is, read 1#usize (by rw [length]; decide),
    read 2#usize (by rw [length]; decide), read 3#usize (by rw [length]; decide)]
  rfl

/-- An IPv6 group is answered with the Ethernet group of its last four octets. -/
theorem destination_slot_v6_group (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (a : Std.Array U8 16#usize) (on : Link.ipv6_disabled mem s = ok false)
    (group : a.val[0]'(by rw [a.property]; decide) = 255#u8) :
    Link.destination_slot mem s (.V6 a) =
      ok (some (Std.Array.make 6#usize [51#u8, 51#u8, a.val[12]'(by rw [a.property]; decide),
        a.val[13]'(by rw [a.property]; decide), a.val[14]'(by rw [a.property]; decide),
        a.val[15]'(by rw [a.property]; decide)]), core.num.Usize.MAX) := by
  have read (i : Usize) (inside : i.val < a.val.length) : Array.index_usize a i = ok (a.val[i.val]) := by
    obtain ⟨b, run, value⟩ := Library.ok_of_spec (Array.index_usize_spec a i inside)
    rw [run, value]
  have length : a.val.length = 16 := a.property
  unfold Link.destination_slot
  simp only [on, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, read 0#usize (by rw [length]; decide),
    read 12#usize (by rw [length]; decide), read 13#usize (by rw [length]; decide),
    read 14#usize (by rw [length]; decide), read 15#usize (by rw [length]; decide)]
  exact ite_eq_left group

/-- Any other IPv6 next hop is answered from the ND cache. -/
theorem destination_slot_v6_host (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (a : Std.Array U8 16#usize) (on : Link.ipv6_disabled mem s = ok false)
    (host : a.val[0]'(by rw [a.property]; decide) ≠ 255#u8) {link : Option (Std.Array U8 6#usize)}
    (known : nd.Nd.resolved mem s.nd (core.num.U128.from_be_bytes a) = ok link) :
    Link.destination_slot mem s (.V6 a) = ok (link, core.num.Usize.MAX) := by
  obtain ⟨b, run, value⟩ := Library.ok_of_spec (Array.index_usize_spec a 0#usize (by simp [a.property]))
  have other : b ≠ 255#u8 := value ▸ host
  unfold Link.destination_slot
  simp only [on, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, run, other, lift, known]

/-- An IPv6 next hop with an answer is a group, answered with its Ethernet address, or a neighbor that the cache has resolved. -/
theorem destination_slot_v6_inv {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s : Link M A N O N6 R6 D6 Ow OU}
    {a : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize} {slot : Usize}
    (run : Link.destination_slot mem s (.V6 a) = ok (some mac, slot)) :
    if a.val.head? = some 255#u8 then mac.val = 51#u8 :: 51#u8 :: a.val.drop 12
    else nd.Nd.resolved mem s.nd (core.num.U128.from_be_bytes a) = ok (some mac) := by
  have on : Link.ipv6_disabled mem s = ok false := by
    unfold Link.destination_slot at run
    obtain ⟨disabled, is, run⟩ := Library.bind_ok_inv run
    cases disabled
    · exact is
    · exact nomatch (Prod.mk.inj (Library.ok_inj run)).1
  have first : a.val.head? = some (a.val[0]'(by rw [a.property]; decide)) := by rw [List.head?_eq_getElem?]; simp
  split
  next group =>
    rw [destination_slot_v6_group mem s a on (Option.some.inj (first.symm.trans group))] at run
    obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj run)).1
    match a.val, a.property with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
  next host =>
    unfold Link.destination_slot at run
    obtain ⟨i, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec a 0#usize (by simp [a.property]))
    have other : i ≠ 255#u8 := fun is => host (first.trans (congrArg some (value.symm.trans is)))
    simp only [on, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, read, other, lift] at run
    obtain ⟨_, known, run⟩ := Library.bind_ok_inv run
    exact (Prod.mk.inj (Library.ok_inj run)).1 ▸ known

end LinkEffect

namespace LinkStationSend

variable {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)

/-- The IPv4 destination slot is broadcast, the group's Ethernet address,
or a live resolved neighbour in the cache (with its slot when found by scan). -/
theorem destination_slot_v4_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (used_le : s.neighbours_used.val ≤ v.length)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (a : Std.Array U8 4#usize) :
    Link.destination_slot mi s (.V4 a) ⦃ p =>
      (p.2 ≠ core.num.Usize.MAX →
        p.2.val < v.length ∧
        ∃ n, v.val[p.2.val]? = some n ∧ n.kept = .Resolved ∧
          n.address = core.num.U32.from_be_bytes a ∧ s.now.val < n.until.val ∧
          p.1 = some n.link) ∧
      (∀ dst, p.1 = some dst →
        (IsIpv4Broadcast bcast s.broadcasts_len (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
        ((a.val.getD 0 0#u8).val / 16 = 14 ∧
          dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
        (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
          s.now.val < n.until.val ∧ n.link = dst)) ⦄ := by
  by_cases linkLocal : core.num.U32.from_be_bytes a = LINK_LOCAL_BROADCAST
  · rw [LinkEffect.destination_slot_link_local mi s a linkLocal, WP.spec_ok]
    refine ⟨fun h => absurd rfl h, ?_⟩
    rintro dst ⟨⟩
    exact .inl ⟨Or.inr ⟨a, rfl, .inr (.inr linkLocal)⟩, rfl⟩
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok]
  rw [ite_eq_right linkLocal]
  obtain ⟨oc, eoc, hoc⟩ := ok_of_spec
    (cached_link_spec mi s v hint_ok (core.num.U32.from_be_bytes a) s.now)
  rw [eoc, Std.bind_ok]
  cases oc with
  | some d =>
    simp only [WP.spec_ok]
    refine ⟨fun h => absurd rfl h, ?_⟩
    rintro dst ⟨⟩
    obtain ⟨n, hn, hres, hna, hnt, hnl⟩ := hoc d rfl
    exact .inr (.inr ⟨n, hn, hna, hres, hnt, hnl⟩)
  | none =>
    by_cases hmax : core.num.U32.from_be_bytes a = core.num.U32.MAX
    · rw [ite_eq_left hmax]
      simp only [WP.spec_ok]
      refine ⟨fun h => absurd rfl h, ?_⟩
      rintro dst ⟨⟩
      exact .inl ⟨Or.inr ⟨a, rfl, Or.inl hmax⟩, rfl⟩
    · rw [ite_eq_right hmax]
      have ha := a.property
      obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
        match h : a.val, ha with
        | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
      obtain ⟨i, ei, i_post⟩ := ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
      obtain ⟨i1, ei1, i1_post, _⟩ := ok_of_spec
        (U8.ShiftRight_IScalar_spec i 4#i32 (by decide) (by decide))
      rw [ei, Std.bind_ok, ei1, Std.bind_ok]
      by_cases hmc : i1 = 14#u8
      · rw [ite_eq_left hmc]
        obtain ⟨i2, ei2, i2_post⟩ := ok_of_spec (Array.index_usize_spec a 1#usize (by scalar_tac))
        obtain ⟨i4, ei4, i4_post⟩ := ok_of_spec (Array.index_usize_spec a 2#usize (by scalar_tac))
        obtain ⟨i5, ei5, i5_post⟩ := ok_of_spec (Array.index_usize_spec a 3#usize (by scalar_tac))
        simp only [ei2, ei4, ei5, Std.bind_ok, WP.spec_ok]
        refine ⟨fun h => absurd rfl h, ?_⟩
        rintro dst ⟨⟩
        right; left
        have hi0 : i = x0 := by simpa [hx] using i_post
        have hi2 : i2 = x1 := by simpa [hx] using i2_post
        have hi4 : i4 = x2 := by simpa [hx] using i4_post
        have hi5 : i5 = x3 := by simpa [hx] using i5_post
        subst hi0 hi2 hi4 hi5
        have e4 := congrArg UScalar.val hmc
        rw [i1_post, Nat.shiftRight_eq_div_pow] at e4
        refine ⟨by simpa [hx] using e4, ?_⟩
        simp [hx, Array.make]
      · rw [ite_eq_right hmc]
        obtain ⟨os, eos, hos⟩ := ok_of_spec
          (lookup_slot_spec mi s v hv used_le hint_ok (core.num.U32.from_be_bytes a) s.now)
        rw [eos, Std.bind_ok]
        cases os with
        | some p =>
          obtain ⟨slot, d⟩ := p
          simp only [Std.uncurry_apply_pair, WP.spec_ok]
          obtain ⟨hslot, n, hget, hres, hna, hnt, hnl⟩ := hos slot d rfl
          refine ⟨fun _ => ⟨hslot, n, hget, hres, hna, hnt, by rw [hnl]⟩, ?_⟩
          rintro dst ⟨⟩
          exact .inr (.inr ⟨n, List.mem_of_getElem? hget, hna, hres, hnt, hnl⟩)
        | none =>
          obtain ⟨i2, ei2, i2_post⟩ := ok_of_spec (Array.index_usize_spec a 3#usize (by scalar_tac))
          simp only [ei2, Std.bind_ok]
          by_cases hlow : (i2 &&& 3#u8) = 3#u8
          · rw [ite_eq_left hlow]
            obtain ⟨b, eb, hb'⟩ := ok_of_spec (broadcast4_spec mi s bcast hb (core.num.U32.from_be_bytes a))
            rw [eb, Std.bind_ok]
            cases b with
            | true =>
              rw [ite_eq_left rfl]
              simp only [WP.spec_ok]
              refine ⟨fun h => absurd rfl h, ?_⟩
              rintro dst ⟨⟩
              exact .inl ⟨Or.inr ⟨a, rfl, (hb'.mp rfl).imp_right .inl⟩, rfl⟩
            | false =>
              rw [ite_eq_right Bool.false_ne_true]
              simp
          · rw [ite_eq_right hlow]
            simp

end LinkStationSend
