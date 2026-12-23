import LinkLayer.Lemmas.StationSend.Lookup
import LinkLayer.Effect.Constants

/-! # IPv4 broadcast, destination lookup, and Ethernet send wrapping -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkStationSend

section Memory

variable {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)

/-- The limited broadcast and the active prefix of directed broadcasts
configured on the link's broadcast arena. -/
def IsIpv4Broadcast (bcast : Slice U32) (len : Usize) (p : Link.Bytes) : Prop :=
  p = [255, 255, 255, 255] ∨
    ∃ a : Std.Array U8 4#usize, p = a.val.map Link.ofWire ∧
      let address := core.num.U32.from_be_bytes a
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take len.val

private theorem broadcast4_loop_spec (len : Usize) (address : U32) (bcast : Slice U32)
    (at_ : Usize) :
    Link.broadcast4_loop len address bcast at_ ⦃ b => b = true ↔
      address ∈ (bcast.val.take len.val).drop at_.val ⦄ := by
  have hl := Slice.len_val bcast
  have htakeLen : (bcast.val.take len.val).length = min len.val bcast.val.length :=
    List.length_take
  generalize hf : min len.val bcast.val.length - at_.val = fuel
  induction fuel generalizing at_ with
  | zero =>
    rw [Link.broadcast4_loop.eq_1]
    have hge : ¬ ((at_ < len) && (at_ < Slice.len bcast)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨h1, h2⟩
      have : at_.val < len.val := h1
      have : at_.val < bcast.val.length := by simpa [hl] using (h2 : at_.val < (Slice.len bcast).val)
      omega
    have rest : (bcast.val.take len.val).drop at_.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [ite_eq_right hge]
    simp [rest]
  | succ fuel ih =>
    rw [Link.broadcast4_loop.eq_1]
    have hlt1 : at_.val < len.val := by omega
    have hlt2 : at_.val < bcast.val.length := by omega
    have hcond : ((at_ < len) && (at_ < Slice.len bcast)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt1, by simpa [hl] using hlt2⟩
    simp only [hcond, ↓reduceIte]
    obtain ⟨entry, he, heval⟩ := ok_of_spec (Slice.index_usize_spec bcast at_ hlt2)
    rw [he, bind_ok]
    have hinside : at_.val < (bcast.val.take len.val).length := by omega
    have hgetTake : (bcast.val.take len.val)[at_.val]'hinside = entry := by
      rw [List.getElem_take]
      exact heval.symm
    split
    · rename_i same
      simp [List.drop_eq_getElem_cons hinside, hgetTake, same]
    · rename_i different
      obtain ⟨next, hnext, hnextval⟩ := ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [hnext, bind_ok]
      have tail : min len.val bcast.val.length - next.val = fuel := by scalar_tac
      have nextAt : next.val = at_.val + 1 := by scalar_tac
      simpa [nextAt, List.drop_eq_getElem_cons hinside, hgetTake, different, Ne.symm different] using
        ih next tail

theorem broadcast4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.broadcast4 mi s address ⦃ b => b = true ↔
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ⦄ := by
  unfold Link.broadcast4
  by_cases hmax : address = core.num.U32.MAX
  · simp [hmax]
  · simp only [hmax, ↓reduceIte, lift, bind_ok]
    by_cases hlow : (address &&& 3#u32) = 3#u32
    · simp only [hlow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb, bind_ok]
      simpa [hlow] using broadcast4_loop_spec s.broadcasts_len address bcast 0#usize
    · simp [hlow]

/-- With a zero-length broadcast arena or zero active broadcasts, `broadcast4`
still recognizes the limited broadcast `255.255.255.255` and rejects every
other address. -/
theorem broadcast4_zero_capacity (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (hzero : s.broadcasts_len.val = 0 ∨ bcast.val.length = 0) (address : U32) :
    Link.broadcast4 mi s address = ok (decide (address = core.num.U32.MAX)) := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (broadcast4_spec mi s bcast hb address)
  have hnil : bcast.val.take s.broadcasts_len.val = [] := by
    rcases hzero with h0 | h0
    · simp [h0]
    · simp [List.eq_nil_of_length_eq_zero h0]
  rw [hnil] at hr
  simp only [List.not_mem_nil, and_false, or_false] at hr
  rw [er]
  cases r <;> by_cases hmax : address = core.num.U32.MAX <;> simp_all

/-- Any stale entry residing past `s.broadcasts_len` in the physical tail of
the broadcast arena is ignored by `broadcast4` whenever it is not also in the
live prefix and is not the limited broadcast. -/
theorem broadcast4_ignores_physical_tail (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) (hnotMax : address ≠ core.num.U32.MAX)
    (hnotLive : address ∉ bcast.val.take s.broadcasts_len.val) :
    Link.broadcast4 mi s address = ok false := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (broadcast4_spec mi s bcast hb address)
  rw [er]
  cases r with
  | false => rfl
  | true =>
    rcases hr.mp rfl with hmax | ⟨_, hmem⟩
    · exact absurd hmax hnotMax
    · exact absurd hmem hnotLive

/-- The native ARP exclusion recognizes IPv4 multicast, the limited
broadcast, and the active prefix of configured directed broadcasts. -/
theorem arp_group4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.arp_group4 mi s address ⦃ b => b = true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ⦄ := by
  unfold Link.arp_group4
  obtain ⟨high, read, value, _⟩ := ok_of_spec
    (U32.ShiftRight_IScalar_spec address 28#i32 (by decide) (by decide))
  rw [read, bind_ok]
  have highValue : high.val = address.val / 2 ^ 28 := by
    rw [value, Nat.shiftRight_eq_div_pow]
    rfl
  have group : high = 14#u32 ↔ address.val / 2 ^ 28 = 14 := by
    rw [← highValue]
    exact ⟨congrArg UScalar.val, fun equal =>
      UScalar.eq_of_val_eq (show high.val = (14#u32 : U32).val from equal)⟩
  by_cases multicast : high = 14#u32
  · rw [ite_eq_left multicast]
    simp only [WP.spec_ok, group.mp multicast, true_or]
  · rw [ite_eq_right multicast]
    have unicast : address.val / 2 ^ 28 ≠ 14 := fun h => multicast (group.mpr h)
    simpa only [unicast, false_or] using broadcast4_spec mi s bcast hb address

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
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok]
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
              exact .inl ⟨Or.inr ⟨a, rfl, hb'.mp rfl⟩, rfl⟩
            | false =>
              rw [ite_eq_right Bool.false_ne_true]
              simp
          · rw [ite_eq_right hlow]
            simp

/-- The IPv4 destination is broadcast, the group's Ethernet address,
or the live resolved neighbour in the cache. -/
theorem destination_v4_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (used_le : s.neighbours_used.val ≤ v.length)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (a : Std.Array U8 4#usize) :
    Link.destination mi s (.V4 a) ⦃ r => ∀ dst, r = some dst →
      (IsIpv4Broadcast bcast s.broadcasts_len (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
      ((a.val.getD 0 0#u8).val / 16 = 14 ∧
        dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
      (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
        s.now.val < n.until.val ∧ n.link = dst) ⦄ := by
  unfold Link.destination
  obtain ⟨⟨o, slot⟩, eslot, _, hd⟩ := ok_of_spec
    (destination_slot_v4_spec mi s v hv bcast hb used_le hint_ok a)
  rw [eslot, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, WP.spec_ok]
  exact hd

/-- `destination` sends a frame to 255.255.255.255 to broadcast when no
live cached hint overrides `U32.MAX`. -/
theorem destination_broadcast (s : Link M A N O N6 R6 D6 W OU) (a : Std.Array U8 4#usize)
    (hb : a.val = [255#u8, 255#u8, 255#u8, 255#u8])
    (hhint : s.neighbour_hint.until = 0#u64 ∨ s.neighbour_hint.address ≠ core.num.U32.MAX) :
    Link.destination mi s (.V4 a) = ok (some BROADCAST) := by
  have ha : a = Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8] := by
    apply Std.Array.ext
    simpa [Std.Array.make] using hb
  have hmax : core.num.U32.from_be_bytes a = core.num.U32.MAX := by
    rw [ha]; decide
  unfold Link.destination Link.destination_slot Link.cached_link
  simp only [lift, Std.bind_ok, hmax]
  rcases hhint with h0 | hne
  · have hnot : ¬ (s.now < s.neighbour_hint.until) := by
      rw [h0]; exact Nat.not_lt_zero _
    by_cases ha' : s.neighbour_hint.address = core.num.U32.MAX <;> simp [ha', hnot]
  · simp [hne]

end Memory

theorem ofWire_toNat (x : U8) : (Link.ofWire x).toNat = x.val := rfl

theorem ofWire_and127 (y : U8) : Link.ofWire (y &&& 127#u8) = Link.ofWire y % 128 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_mod, ofWire_toNat, ofWire_toNat, UScalar.val_and]
  have : (127#u8).val = 2 ^ 7 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Six octets of the translation as `rfc/link`'s MAC address. -/
def macOf (x : Std.Array U8 6#usize) : Link.Eth.Mac :=
  ⟨(x.val.map Link.ofWire).toArray, by simp [x.property]⟩

theorem macOf_toList (x : Std.Array U8 6#usize) : (macOf x).toList = x.val.map Link.ofWire := by
  simp [macOf]

/-- The header the link writes, as `rfc/link` reads it. -/
theorem header_bytes (dst src : Link.Eth.Mac) (d : Link.Bytes) :
    Link.Eth.header ⟨dst, src, none, .typed Link.Eth.etherTypeIPv4 d⟩ =
      dst.toList ++ src.toList ++ (core.num.U16.to_be_bytes IPV4).val.map Link.ofWire := by
  have e : (IPV4 : U16).val = Link.Eth.etherTypeIPv4 := by simp [LinkEffect.ipv4_eq, Link.Eth.etherTypeIPv4]
  simp only [Link.Eth.header, Link.Eth.Client.lengthType, List.append_nil, Link.u16, to_be16, e]

section Memory

variable {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)

theorem wrap_eth (s : Link M A N O N6 R6 D6 W OU) (now : U64) (rq : fictionet_interface_packets.Frame Std.U32)
    (out : Slice U8) (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
      (do
        let (o, s1) ← Link.destination_for_send mi s (.V4 a)
        match o with
        | none => ok (s1, out)
        | some dst =>
          Link.wrap_resolved mi s1 now rq dst out) := by
  cases s
  simp only at eth
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp [hop, Std.bind_ok]
  rfl

/-- `destination_for_send` updates at most `neighbour_hint`, keeping every
other field unchanged and preserving hint coherence. -/
theorem destination_for_send_v4_spec (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (used_le : s.neighbours_used.val ≤ v.length)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (a : Std.Array U8 4#usize) :
    ∃ o s', Link.destination_for_send mi s (.V4 a) = ok (o, s') ∧
      Link.destination mi s (.V4 a) = ok o ∧
      s' = { s with neighbour_hint := s'.neighbour_hint } ∧
      (s'.neighbour_hint.until ≠ 0#u64 →
        ∃ n, v.val[s'.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
          n.address = s'.neighbour_hint.address ∧ n.link = s'.neighbour_hint.link ∧
          n.until = s'.neighbour_hint.until) ∧
      (∀ dst, o = some dst →
        (IsIpv4Broadcast bcast s.broadcasts_len (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
        ((a.val.getD 0 0#u8).val / 16 = 14 ∧
          dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
        (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
          s.now.val < n.until.val ∧ n.link = dst)) := by
  obtain ⟨⟨o, slot⟩, eslot, hslot, hd⟩ := ok_of_spec
    (destination_slot_v4_spec mi s v hv bcast hb used_le hint_ok a)
  have hdest : Link.destination mi s (.V4 a) = ok o := by
    unfold Link.destination
    rw [eslot, Std.bind_ok]
    rfl
  unfold Link.destination_for_send
  rw [eslot, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  by_cases hmax : slot = core.num.Usize.MAX
  · simp only [hmax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨o, s, rfl, hdest, rfl, hint_ok, hd⟩
  · simp only [bne_iff_ne, ne_eq, hmax, not_false_eq_true, ↓reduceIte]
    obtain ⟨hlt, n, hget, hres, hna, hnt, _⟩ := hslot hmax
    obtain ⟨n', en', n'_post⟩ := ok_of_spec (Slice.index_usize_spec v slot (by scalar_tac))
    have e : n' = n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : slot.val < v.val.length)] at hget
      simpa [n'_post] using hget
    subst e
    unfold Link.remember_neighbour
    rw [hv, Std.bind_ok, en', Std.bind_ok, Std.bind_ok]
    refine ⟨o, { s with neighbour_hint := { «at» := slot, address := n'.address, link := n'.link, «until» := n'.until } },
      rfl, hdest, rfl, fun _ => ⟨n', hget, hres, rfl, rfl, rfl⟩, hd⟩

private theorem lookup_slot_of_ok (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (addr : U32) (now : U64) (r : Option (Usize × Std.Array U8 6#usize))
    (hr : Link.lookup_slot mi s addr now = ok r) :
    ∀ slot dst, r = some (slot, dst) →
      slot.val < v.length ∧ ∃ n, v.val[slot.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = addr ∧ now.val < n.until.val ∧ n.link = dst := by
  unfold Link.lookup_slot Link.place_of at hr
  simp only [hv, Std.bind_ok] at hr
  have hplace : ∀ k,
      (if (s.neighbour_hint.until != 0#u64) = true then
        if s.neighbour_hint.address = addr then ok s.neighbour_hint.at
        else Link.place_of_loop0 s.neighbours_used addr v 0#usize
      else Link.place_of_loop1 s.neighbours_used addr v 0#usize) = ok k →
      k.val < v.length → addrAt v k.val = some addr := by
    intro k ek hkv
    by_cases hnz : s.neighbour_hint.until ≠ 0#u64
    · have hne : (s.neighbour_hint.until != 0#u64) = true := by simp [hnz]
      rw [ite_eq_left hne] at ek
      by_cases ha : s.neighbour_hint.address = addr
      · rw [ite_eq_left ha, ok.injEq] at ek
        subst ek
        obtain ⟨n, hget, hres, hna, -, -⟩ := hint_ok hnz
        simp [addrAt, hget, hres, hna, ha]
      · rw [ite_eq_right ha] at ek
        exact place_of_loop0_of_ok s.neighbours_used v addr 0#usize k ek hkv
    · have hzero : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
      have heq0 : (s.neighbour_hint.until != 0#u64) = false := by simp [hzero]
      rw [ite_eq_right (by simp [heq0])] at ek
      exact place_of_loop1_of_ok s.neighbours_used v addr 0#usize k ek hkv
  obtain ⟨k, ek, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨b, eb, hb⟩ := ok_of_spec (held_spec mi s v hv k now)
  rw [eb, Std.bind_ok] at hr
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hr
    subst hr; intro _ _ h; cases h
  | true =>
    simp only [↓reduceIte] at hr
    obtain ⟨hkv, n, hget, hres, hlt⟩ := hb rfl
    obtain ⟨n', en', n'_post⟩ := ok_of_spec (Slice.index_usize_spec v k (by scalar_tac))
    rw [en', Std.bind_ok, ok.injEq] at hr
    subst hr
    rintro slot dst hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
    have e : n' = n := by
      rw [List.getElem?_eq_getElem (by scalar_tac : k.val < v.val.length)] at hget
      simpa [n'_post] using hget
    subst e
    have ha := hplace k ek hkv
    simp only [addrAt, hget, Option.bind_some, hres] at ha
    exact ⟨hkv, n', hget, hres, by simpa using ha, hlt, rfl⟩

private theorem destination_slot_v4_of_ok (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until)
    (a : Std.Array U8 4#usize) (o : Option (Std.Array U8 6#usize)) (slot : Usize)
    (eslot : Link.destination_slot mi s (.V4 a) = ok (o, slot)) :
    (slot ≠ core.num.Usize.MAX →
      slot.val < v.length ∧
      ∃ n, v.val[slot.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = core.num.U32.from_be_bytes a ∧ s.now.val < n.until.val ∧
        o = some n.link) ∧
    (∀ dst, o = some dst →
      (IsIpv4Broadcast bcast s.broadcasts_len (a.val.map Link.ofWire) ∧ dst = BROADCAST) ∨
      ((a.val.getD 0 0#u8).val / 16 = 14 ∧
        dst.val = [1#u8, 0#u8, 94#u8, a.val.getD 1 0#u8 &&& 127#u8, a.val.getD 2 0#u8, a.val.getD 3 0#u8]) ∨
      (∃ n ∈ v.val, n.address = core.num.U32.from_be_bytes a ∧ n.kept = .Resolved ∧
        s.now.val < n.until.val ∧ n.link = dst)) := by
  unfold Link.destination_slot at eslot
  simp only [lift, Std.bind_ok] at eslot
  obtain ⟨oc, eoc, hoc⟩ := ok_of_spec
    (cached_link_spec mi s v hint_ok (core.num.U32.from_be_bytes a) s.now)
  rw [eoc, Std.bind_ok] at eslot
  cases oc with
  | some d =>
    rw [ok.injEq, Prod.mk.injEq] at eslot
    obtain ⟨rfl, rfl⟩ := eslot
    refine ⟨fun h => absurd rfl h, ?_⟩
    rintro dst ⟨⟩
    obtain ⟨n, hn, hres, hna, hnt, hnl⟩ := hoc d rfl
    exact .inr (.inr ⟨n, hn, hna, hres, hnt, hnl⟩)
  | none =>
    by_cases hmax : core.num.U32.from_be_bytes a = core.num.U32.MAX
    · rw [ite_eq_left hmax, ok.injEq, Prod.mk.injEq] at eslot
      obtain ⟨rfl, rfl⟩ := eslot
      refine ⟨fun h => absurd rfl h, ?_⟩
      rintro dst ⟨⟩
      exact .inl ⟨Or.inr ⟨a, rfl, Or.inl hmax⟩, rfl⟩
    · rw [ite_eq_right hmax] at eslot
      have ha := a.property
      obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
        match h : a.val, ha with | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
      obtain ⟨i0, ei0, hi0⟩ := ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
      obtain ⟨i1, ei1, hi1⟩ := ok_of_spec (Array.index_usize_spec a 1#usize (by scalar_tac))
      obtain ⟨i2, ei2, hi2⟩ := ok_of_spec (Array.index_usize_spec a 2#usize (by scalar_tac))
      obtain ⟨i3, ei3, hi3⟩ := ok_of_spec (Array.index_usize_spec a 3#usize (by scalar_tac))
      obtain ⟨sh, esh, hsh, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec i0 4#i32 (by decide) (by decide))
      rw [ei0, Std.bind_ok, esh, Std.bind_ok] at eslot
      by_cases hm : sh = 14#u8
      · rw [ite_eq_left hm, ei1, Std.bind_ok, ei2, Std.bind_ok, ei3, Std.bind_ok] at eslot
        rw [ok.injEq, Prod.mk.injEq] at eslot
        obtain ⟨rfl, rfl⟩ := eslot
        refine ⟨fun h => absurd rfl h, ?_⟩
        rintro dst ⟨⟩
        have hlen4 : a.val.length = 4 := by simp [ha]
        have h0 : a.val.getD 0 0#u8 = i0 := by rw [getD_eq _ _ _ (by omega)]; exact hi0.symm
        have h1 : a.val.getD 1 0#u8 = i1 := by rw [getD_eq _ _ _ (by omega)]; exact hi1.symm
        have h2 : a.val.getD 2 0#u8 = i2 := by rw [getD_eq _ _ _ (by omega)]; exact hi2.symm
        have h3 : a.val.getD 3 0#u8 = i3 := by rw [getD_eq _ _ _ (by omega)]; exact hi3.symm
        have hd14 : i0.val / 16 = 14 := by
          have : sh.val = 14 := congrArg UScalar.val hm
          rw [hsh, Nat.shiftRight_eq_div_pow] at this
          exact this
        exact .inr (.inl ⟨by rw [h0]; exact hd14, by simp only [Array.make, Array.from_val, h1, h2, h3]⟩)
      · rw [ite_eq_right hm] at eslot
        obtain ⟨r, er, eslot⟩ := Library.bind_ok_inv eslot
        cases r with
          | some p =>
            obtain ⟨at_, d⟩ := p
            simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at eslot
            obtain ⟨rfl, rfl⟩ := eslot
            obtain ⟨hlt, n, hget, hres, hna, hnt, hnl⟩ :=
              lookup_slot_of_ok mi s v hv hint_ok _ _ _ er at_ d rfl
            refine ⟨fun _ => ⟨hlt, n, hget, hres, hna, hnt, by rw [hnl]⟩, ?_⟩
            rintro dst ⟨⟩
            exact .inr (.inr ⟨n, List.mem_of_getElem? hget, hna, hres, hnt, hnl⟩)
          | none =>
            rw [ei3, Std.bind_ok] at eslot
            by_cases hlow : (i3 &&& 3#u8) = 3#u8
            · rw [ite_eq_left hlow] at eslot
              obtain ⟨bval, ebcast, hbcast⟩ := ok_of_spec
                (broadcast4_spec mi s bcast hb (core.num.U32.from_be_bytes a))
              rw [ebcast, Std.bind_ok] at eslot
              cases bval with
              | true =>
                rw [ite_eq_left rfl, ok.injEq, Prod.mk.injEq] at eslot
                obtain ⟨rfl, rfl⟩ := eslot
                refine ⟨fun h => absurd rfl h, ?_⟩
                rintro dst ⟨⟩
                exact .inl ⟨Or.inr ⟨a, rfl, hbcast.mp rfl⟩, rfl⟩
              | false =>
                rw [ite_eq_right Bool.false_ne_true, ok.injEq, Prod.mk.injEq] at eslot
                obtain ⟨rfl, rfl⟩ := eslot
                exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩
            · rw [ite_eq_right hlow, ok.injEq, Prod.mk.injEq] at eslot
              obtain ⟨rfl, rfl⟩ := eslot
              exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩

/-- On the Ethernet medium, `wrap` at any time `now` for a unit to an IPv4
next hop that `header` answered for writes the Ethernet header in front of
the unit and updates at most the cached IPv4 neighbour hint; `header` asks for
at least 60 octets, and the frame, padded with zero octets to that least length
as core's join pads it, is one `Eth.SendsIpv4` allows for the datagram over
every RFC 826 table holding the cache entries live at the link's own time: the
cache `v` that its neighbour arena holds, in any memory `mi`. The broadcast
reading includes the link's configured directed broadcasts. -/
theorem wrap_sends (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (now : U64) (rq : fictionet_interface_packets.Frame Std.U32)
    (a : Std.Array U8 4#usize) (out : Slice U8) (st : Link.Arp.Station) (tbl : Link.Arp.Table)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (prepared : Link M A N O N6 R6 D6 W OU)
    (answered : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mi s rq =
      ok (.Now hd, prepared))
    (room : hd.len.val ≤ out.length) (fits : out.length ≤ 1514)
    (hrd : st.hrd = Link.Arp.hrdEthernet) (hw : st.hw = s.address.val.map Link.ofWire)
    (individual : (s.address.val.getD 0 0#u8).val % 2 = 0)
    (cache : ∀ n ∈ v.val, n.kept = .Resolved → s.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈ tbl)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until) :
    ∃ s' out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
        ok (s', out') ∧ s' = { s with neighbour_hint := s'.neighbour_hint } ∧
      hd.len.val = 14 ∧ hd.least.val = 60 ∧ out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Link.Eth.SendsIpv4 st tbl ⟨a.val.map Link.ofWire, (out.val.drop 14).map Link.ofWire, rq.tos.val⟩
        (.frame (out'.val.map Link.ofWire ++ List.replicate (hd.least.val - out.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val) := by
  have answer := LinkEffect.header_answer_of_ok mi s prepared rq (.Now hd) answered
  have resolved : ∃ x, Link.destination mi s (.V4 a) = ok (some x) ∧ hd = LinkEffect.resolvedHeader := by
    cases (LinkEffect.header_effect mi s rq _).mp answer with
    | bare _ _ ip => rw [eth] at ip; cases ip
    | v4 _ _ hop' send =>
      rw [hop] at hop'
      cases hop'
      cases send with
      | resolved dest _ => exact ⟨_, dest, rfl⟩
    | v6 _ _ _ hop' _ => rw [hop] at hop'; cases hop'
  obtain ⟨x, er, rfl⟩ := resolved
  unfold Link.destination at er
  obtain ⟨⟨o, slot⟩, eslot, er⟩ := Library.bind_ok_inv er
  simp only [Std.uncurry_apply_pair, ok.injEq] at er
  subst er
  obtain ⟨hslot, hr⟩ := destination_slot_v4_of_ok mi s v hv bcast hb hint_ok a (some x) slot eslot
  obtain ⟨s', edfs, hframe⟩ : ∃ s', Link.destination_for_send mi s (.V4 a) = ok (some x, s') ∧
      s' = { s with neighbour_hint := s'.neighbour_hint } := by
    unfold Link.destination_for_send
    rw [eslot, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    by_cases hmax : slot = core.num.Usize.MAX
    · simp only [hmax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, rfl⟩
    · simp only [bne_iff_ne, ne_eq, hmax, not_false_eq_true, ↓reduceIte]
      obtain ⟨hlt, n, hget, -, -, -, -⟩ := hslot hmax
      obtain ⟨n', en', -⟩ := ok_of_spec (Slice.index_usize_spec v slot (by scalar_tac))
      unfold Link.remember_neighbour
      rw [hv, Std.bind_ok, en', Std.bind_ok, Std.bind_ok]
      exact ⟨{ s with neighbour_hint := { «at» := slot, address := n'.address, link := n'.link, «until» := n'.until } },
        rfl, rfl⟩
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
  simp only [LinkEffect.resolvedHeader, h14, h60] at room ⊢
  obtain ⟨out', ew, hw'⟩ := ok_of_spec (write_header_spec out x s.address IPV4 room)
  have hx6 : x.val.length = 6 := x.property
  have ha6 : s.address.val.length = 6 := s.address.property
  have hb2 : (core.num.U16.to_be_bytes IPV4).val.length = 2 := (core.num.U16.to_be_bytes IPV4).property
  have hol : 14 ≤ out.val.length := room
  have hlen : out'.val.length = out.val.length := by
    rw [hw']; simp only [List.length_append, List.length_drop, hx6, ha6, hb2]; omega
  have hdrop : out'.val.drop 14 = out.val.drop 14 := by
    rw [hw', List.drop_append, List.drop_append, List.drop_append]
    simp [hx6, ha6, hb2]
  refine ⟨s', out', ?_, hframe, by simp, by simp, hlen, hdrop, ?_⟩
  · rw [wrap_eth mi s now rq out a eth hop, edfs, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    have hmed' : s'.medium = .Ethernet := by rw [hframe]; exact eth
    have haddr' : s'.address = s.address := by rw [hframe]
    unfold Link.wrap_resolved
    cases s' with
    | mk m rl dm addr addrs al bc bcap blen nb nbu nbh km um resolutionSerial nd ow os ol ou ous oul un nw du ad _ =>
      simp only at hmed' haddr'
      subst hmed' haddr'
      simp [hop, ether_type, Std.bind_ok, ew]
  · refine ⟨hrd, macOf x, macOf s.address, by rw [macOf_toList, hw], ?_, ?_⟩
    · obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
        have ha := a.property
        match h : a.val, ha with
        | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
      rcases hr x rfl with ⟨hb, rfl⟩ | ⟨hm, hxv⟩ | ⟨n, hn, hna, h0, hnt, rfl⟩
      · right; left
        refine ⟨hb, ?_⟩
        apply Vector.toList_inj.mp
        rw [macOf_toList]
        simp [LinkEffect.broadcast_eq, Array.repeat, Link.Eth.broadcast]
        rfl
      · right; right
        refine ⟨Link.ofWire x0, Link.ofWire x1, Link.ofWire x2, Link.ofWire x3, by simp [hx], ?_, ?_⟩
        · rw [ofWire_toNat]; simpa [hx] using hm
        · apply Vector.toList_inj.mp
          rw [macOf_toList, hxv]
          simp [hx, ofWire_and127]
          and_intros <;> rfl
      · left
        exact ⟨_, cache n hn h0 hnt a hna.symm, rfl, rfl, by rw [macOf_toList]⟩
    · have hd : ((out.val.drop 14).map Link.ofWire).length = out.length - 14 := by
        simp [Slice.length]
      have hframe : out'.val.map Link.ofWire ++ List.replicate (60 - out.length) 0 =
          Link.Eth.header ⟨macOf x, macOf s.address, none,
            .typed Link.Eth.etherTypeIPv4 ((out.val.drop 14).map Link.ofWire)⟩ ++
            (out.val.drop 14).map Link.ofWire ++ List.replicate (60 - out.length) 0 := by
        rw [header_bytes, macOf_toList, macOf_toList, hw']
        simp
      refine ⟨by rw [hd]; simp only [Link.Eth.maxClientData]; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨List.replicate (60 - out.length) 0, ?_, hframe⟩⟩,
        ⟨List.replicate (60 - out.length) 0, by simp, hframe⟩⟩
      · have e0 : (macOf s.address)[0] = Link.ofWire (s.address.val.getD 0 0#u8) := by
          simp [macOf]
        simp only [Link.Eth.isGroup, beq_eq_false_iff_ne, e0, ofWire_toNat]
        omega
      · rw [header_bytes, macOf_toList, macOf_toList]
        simp only [List.length_append, List.length_map, hx6, ha6, hb2, hd,
          Link.Eth.FrameLimit.withoutFcs, Link.Eth.Client.data]
        omega
      · intro d h; cases h
      · intro et d h
        simp only [Link.Eth.Client.typed.injEq] at h
        obtain ⟨rfl, -⟩ := h
        decide
      · intro _ d h
        simp only [Link.Eth.Client.typed.injEq] at h
        exact absurd h.1 (by decide)
      · intro t h; cases h
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hd, List.length_replicate,
          Link.Eth.padLengthOk, Link.Eth.minFrameNoFcs, Link.Eth.Client.data]
        omega

/-- The device-MTU sibling of `wrap_sends`: when the output slice fits within
`s.device_mtu + 14` octets, the padded Ethernet frame satisfies
`Eth.SendsIpv4UpTo s.device_mtu.val`. -/
theorem wrap_sends_up_to (s : Link M A N O N6 R6 D6 W OU) (v : Slice Neighbour)
    (hv : mi.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok v)
    (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (now : U64) (rq : fictionet_interface_packets.Frame Std.U32)
    (a : Std.Array U8 4#usize) (out : Slice U8) (st : Link.Arp.Station) (tbl : Link.Arp.Table)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (answered : LinkEffect.headerAnswer mi s rq =
      ok (.Now hd))
    (room : hd.len.val ≤ out.length) (fits : out.length ≤ s.device_mtu.val + 14)
    (hrd : st.hrd = Link.Arp.hrdEthernet) (hw : st.hw = s.address.val.map Link.ofWire)
    (individual : (s.address.val.getD 0 0#u8).val % 2 = 0)
    (cache : ∀ n ∈ v.val, n.kept = .Resolved → s.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈ tbl)
    (hint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, v.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until) :
    ∃ s' out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mi s now rq out =
        ok (s', out') ∧ s' = { s with neighbour_hint := s'.neighbour_hint } ∧
      hd.len.val = 14 ∧ hd.least.val = 60 ∧ out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Link.Eth.SendsIpv4UpTo s.device_mtu.val st tbl
        ⟨a.val.map Link.ofWire, (out.val.drop 14).map Link.ofWire, rq.tos.val⟩
        (.frame (out'.val.map Link.ofWire ++ List.replicate (hd.least.val - out.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val) := by
  have resolved : ∃ x, Link.destination mi s (.V4 a) = ok (some x) ∧ hd = LinkEffect.resolvedHeader := by
    cases (LinkEffect.header_effect mi s rq _).mp answered with
    | bare _ _ ip => rw [eth] at ip; cases ip
    | v4 _ _ hop' send =>
      rw [hop] at hop'
      cases hop'
      cases send with
      | resolved dest _ => exact ⟨_, dest, rfl⟩
    | v6 _ _ _ hop' _ => rw [hop] at hop'; cases hop'
  obtain ⟨x, er, rfl⟩ := resolved
  unfold Link.destination at er
  obtain ⟨⟨o, slot⟩, eslot, er⟩ := Library.bind_ok_inv er
  simp only [Std.uncurry_apply_pair, ok.injEq] at er
  subst er
  obtain ⟨hslot, hr⟩ := destination_slot_v4_of_ok mi s v hv bcast hb hint_ok a (some x) slot eslot
  obtain ⟨s', edfs, hframe⟩ : ∃ s', Link.destination_for_send mi s (.V4 a) = ok (some x, s') ∧
      s' = { s with neighbour_hint := s'.neighbour_hint } := by
    unfold Link.destination_for_send
    rw [eslot, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    by_cases hmax : slot = core.num.Usize.MAX
    · simp only [hmax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, rfl⟩
    · simp only [bne_iff_ne, ne_eq, hmax, not_false_eq_true, ↓reduceIte]
      obtain ⟨hlt, n, hget, -, -, -, -⟩ := hslot hmax
      obtain ⟨n', en', -⟩ := ok_of_spec (Slice.index_usize_spec v slot (by scalar_tac))
      unfold Link.remember_neighbour
      rw [hv, Std.bind_ok, en', Std.bind_ok, Std.bind_ok]
      exact ⟨{ s with neighbour_hint := { «at» := slot, address := n'.address, link := n'.link, «until» := n'.until } },
        rfl, rfl⟩
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
  simp only [LinkEffect.resolvedHeader, h14, h60] at room ⊢
  obtain ⟨out', ew, hw'⟩ := ok_of_spec (write_header_spec out x s.address IPV4 room)
  have hx6 : x.val.length = 6 := x.property
  have ha6 : s.address.val.length = 6 := s.address.property
  have hb2 : (core.num.U16.to_be_bytes IPV4).val.length = 2 := (core.num.U16.to_be_bytes IPV4).property
  have hol : 14 ≤ out.val.length := room
  have hlen : out'.val.length = out.val.length := by
    rw [hw']; simp only [List.length_append, List.length_drop, hx6, ha6, hb2]; omega
  have hdrop : out'.val.drop 14 = out.val.drop 14 := by
    rw [hw', List.drop_append, List.drop_append, List.drop_append]
    simp [hx6, ha6, hb2]
  refine ⟨s', out', ?_, hframe, by simp, by simp, hlen, hdrop, ?_⟩
  · rw [wrap_eth mi s now rq out a eth hop, edfs, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    have hmed' : s'.medium = .Ethernet := by rw [hframe]; exact eth
    have haddr' : s'.address = s.address := by rw [hframe]
    unfold Link.wrap_resolved
    cases s' with
    | mk m rl dm addr addrs al bc bcap blen nb nbu nbh km um resolutionSerial nd ow os ol ou ous oul un nw du ad _ =>
      simp only at hmed' haddr'
      subst hmed' haddr'
      simp [hop, ether_type, Std.bind_ok, ew]
  · refine ⟨hrd, macOf x, macOf s.address, by rw [macOf_toList, hw], ?_, ?_⟩
    · obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
        have ha := a.property
        match h : a.val, ha with
        | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
      rcases hr x rfl with ⟨hb, rfl⟩ | ⟨hm, hxv⟩ | ⟨n, hn, hna, h0, hnt, rfl⟩
      · right; left
        refine ⟨hb, ?_⟩
        apply Vector.toList_inj.mp
        rw [macOf_toList]
        simp [LinkEffect.broadcast_eq, Array.repeat, Link.Eth.broadcast]
        rfl
      · right; right
        refine ⟨Link.ofWire x0, Link.ofWire x1, Link.ofWire x2, Link.ofWire x3, by simp [hx], ?_, ?_⟩
        · rw [ofWire_toNat]; simpa [hx] using hm
        · apply Vector.toList_inj.mp
          rw [macOf_toList, hxv]
          simp [hx, ofWire_and127]
          and_intros <;> rfl
      · left
        exact ⟨_, cache n hn h0 hnt a hna.symm, rfl, rfl, by rw [macOf_toList]⟩
    · have hd : ((out.val.drop 14).map Link.ofWire).length = out.length - 14 := by
        simp [Slice.length]
      have hframe : out'.val.map Link.ofWire ++ List.replicate (60 - out.length) 0 =
          Link.Eth.header ⟨macOf x, macOf s.address, none,
            .typed Link.Eth.etherTypeIPv4 ((out.val.drop 14).map Link.ofWire)⟩ ++
            (out.val.drop 14).map Link.ofWire ++ List.replicate (60 - out.length) 0 := by
        rw [header_bytes, macOf_toList, macOf_toList, hw']
        simp
      refine ⟨by rw [hd]; omega, ⟨?_, ?_, ?_, ?_, ?_, ⟨List.replicate (60 - out.length) 0, ?_, hframe⟩⟩,
        ⟨List.replicate (60 - out.length) 0, by simp, hframe⟩⟩
      · have e0 : (macOf s.address)[0] = Link.ofWire (s.address.val.getD 0 0#u8) := by
          simp [macOf]
        simp only [Link.Eth.isGroup, beq_eq_false_iff_ne, e0, ofWire_toNat]
        omega
      · intro d h; cases h
      · intro et d h
        simp only [Link.Eth.Client.typed.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by decide, by decide, by rw [hd]; omega⟩
      · intro _ d h
        simp only [Link.Eth.Client.typed.injEq] at h
        exact absurd h.1 (by decide)
      · intro t h; cases h
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hd, List.length_replicate,
          Link.Eth.padLengthOk, Link.Eth.minFrameNoFcs, Link.Eth.Client.data]
        omega

end Memory

end LinkStationSend

