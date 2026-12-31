import FictionetRouter.Groups.table_next_stop
import FictionetRouter.Groups.table_Table_write_options
import FictionetRouter.Groups.router_Router_go_a_hop
import CodecMeaning.Checksum.Folding
import RouterAcceptance.Packets
import RouterAcceptance.Ways
import RouterProofs.Contained.Packets.OptionsWrite
import RouterProofs.Contained.Packets.Header
import RouterProofs.Contained.Packets.OptionsFault
import RouterProofs.Effect.Header.Header4
import RouterProofs.Effect.Header.Ipv4HeaderLen
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Memory.Slot
import RouterProofs.Effect.Queue.Slot
import RouterProofs.Inv.Room
import Library

/-! # Next-hop destination, option writing, and forwarding a hop

Semantic specifications for:
- `table.next_stop` against `RouterAccept.View.Next`,
- `table.Table.write_options` against `RouterAccept.Options (some (v.writer k)) false`,
- `router.Router.go_a_hop` against `RouterAccept.HopLess` and `RouterAccept.View.Leaves`. -/

open Aeneas Aeneas.Std Result
open fictionet_router FictionetSpec.Ip

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## Shared helpers for arrays, slices, clocks, and writers -/

/-- Octets of a core `Address`. -/
abbrev coreAddrOctets : fictionet_core.addresses.Address → RouterAccept.Octets := RouterAccept.octetsOf

/-- Every 4-octet address owned by `v.writer k` is a valid 4-octet `me` address,
since `AnycastOf` only applies to 16-octet IPv6 addresses. -/
theorem writer_self_me {R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept) :
    ∀ d, (v.writer k).mine d → d.length = 4 → (v.writer k).me d := by
  intro d hmine hd4
  obtain ⟨p, own, n, hhas, hown | hany, _⟩ := hmine
  · subst hown; exact ⟨hd4, p, n, hhas⟩
  · exact absurd hd4 (by have := hany.1; omega)

private theorem array_index_mut_range_to' {T : Type} {N : Usize} (a : Std.Array T N) (len : Usize)
    (h : len.val ≤ N.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := len } = ok (s, back) ∧
      s.val = a.val.take len.val ∧ s.length = len.val ∧
      ∀ s' : Slice T, s'.length = len.val → (back s').val.take len.val = s'.val := by
  have hN : a.val.length = N.val := a.property
  have hl : len.val ≤ a.to_slice.length := by simp [Slice.length, Array.val_to_slice, hN]; omega
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    hl, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, (by simp [Array.val_to_slice, List.slice]),
    (by simp [Slice.length, Array.val_to_slice, List.slice, hN, Nat.min_eq_left h]), ?_⟩
  intro s' hs'
  have hs'v : s'.val.length = len.val := hs'
  rw [Array.from_slice_val]
  · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
      Nat.sub_zero, Nat.zero_add, hN]
    have hmin : min s'.val.length N.val = len.val := by omega
    rw [hmin, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_self, List.take_of_length_le (by omega)]
  · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
      List.length_append, List.length_take, List.length_drop, Nat.sub_zero, Nat.zero_add, hN]
    omega

private theorem slice_index_mut_range_to_spec {T : Type} (a : Slice T) (len : Usize)
    (h : len.val ≤ a.length) :
    ∃ s back, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := len } a = ok (s, back) ∧
      s.val = a.val.take len.val ∧ s.length = len.val ∧
      ∀ s' : Slice T, s'.length = len.val →
        (back s').length = a.length ∧ (back s').val = s'.val ++ a.val.drop len.val := by
  have hl : len.val ≤ a.length := h
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, hl, ↓reduceIte]
  refine ⟨_, _, rfl, (by simp [List.slice]),
    (by simp [Slice.length, List.slice]; omega), ?_⟩
  intro s' hs'
  have hs'v : s'.val.length = len.val := hs'
  have hal : a.val.length = a.length := rfl
  have hval : (a.setSlice! 0 s').val = s'.val ++ a.val.drop len.val := by
    rw [Slice.setSlice!_val, List.setSlice!]
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add, hs'v]
    rw [Nat.min_eq_left (by omega : len.val ≤ a.val.length),
      List.take_of_length_le (by omega : s'.val.length ≤ len.val)]
  refine ⟨?_, hval⟩
  show (a.setSlice! 0 s').val.length = a.val.length
  rw [hval, List.length_append, List.length_drop, hs'v]; omega

private theorem u8_sat_sub_one (b : U8) :
    core.num.U8.saturating_sub b 1#u8 = Wire.byte (b.val - 1) := by
  have hb : b.val < 256 := by have := b.hBounds; simp only [UScalarTy.numBits] at this; exact this
  have hval : (core.num.U8.saturating_sub b 1#u8).val = b.val - 1 := by
    simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, UScalarTy.numBits]
    change max 0 (b.val - 1) % 256 = b.val - 1
    rw [Nat.max_eq_right (Nat.zero_le _), Nat.mod_eq_of_lt (by omega)]
  exact u8_eq_wire_byte _ _ hval (by omega)

private theorem or_hi31_val (a : Nat) (ha : a < 2 ^ 32) :
    a ||| 2 ^ 31 = 2 ^ 31 + a % 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi31 : i < 31
  · have hne : decide (31 = i) = false := decide_eq_false (by omega)
    rw [hne, Bool.or_false]
    have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hpow : 2 ^ 31 = 2 ^ i * (2 * 2 ^ (30 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hdiv : (2 ^ 31 + a % 2 ^ 31) / 2 ^ i = 2 * 2 ^ (30 - i) + (a % 2 ^ 31) / 2 ^ i := by
      rw [hpow, Nat.mul_add_div hp]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.mul_add_mod]
    have hmod : (a % 2 ^ 31).testBit i = a.testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi31, Bool.true_and]
    simpa [Nat.testBit_eq_decide_div_mod_eq] using hmod.symm
  · by_cases heq : i = 31
    · subst heq
      have hlt : a % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
      have hdiv : (2 ^ 31 + a % 2 ^ 31) / 2 ^ 31 = 1 := by omega
      rw [decide_eq_true rfl, Bool.or_true, Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    · have hge32 : 32 ≤ i := by omega
      have hne : decide (31 = i) = false := decide_eq_false (by omega)
      have hpow_ge : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge32
      have hlt1 : a < 2 ^ i := by omega
      have hlt2 : 2 ^ 31 + a % 2 ^ 31 < 2 ^ i := by
        have : a % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide); omega
      rw [hne, Bool.or_false, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Casting millisecond `ms : U64` to `U32` and setting bit 31 produces
`v.clock` in big-endian bytes. -/
theorem u32_clock_eq_view_clock {R : Type} (v : RouterAccept.View R) (ms : U64)
    (hms : ms.val = v.ms) :
    (core.num.U32.to_be_bytes ((UScalar.cast .U32 ms : U32) ||| 2147483648#u32)).val = v.clock := by
  rw [CodecMeaning.u32_to_be_bytes]; unfold RouterAccept.View.clock
  congr 1
  have hcast : (UScalar.cast .U32 ms : U32).val = ms.val % 2 ^ 32 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  have hmod_lt : ms.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hor : ((UScalar.cast .U32 ms : U32) ||| 2147483648#u32).val =
      (UScalar.cast .U32 ms : U32).val ||| (2147483648#u32 : U32).val := UScalar.val_or ..
  rw [hor, hcast, show (2147483648#u32 : U32).val = 2 ^ 31 by decide, or_hi31_val _ hmod_lt]
  have hmod2 : (ms.val % 2 ^ 32) % 2 ^ 31 = ms.val % 2 ^ 31 :=
    Nat.mod_mod_of_dvd ms.val (by decide : 2 ^ 31 ∣ 2 ^ 32)
  rw [hmod2, hms]; rfl

/-! ## Part 1: `View.Next` and `table.next_stop` -/

theorem view_next_of_not_v4 {R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (hn4 : ¬ RouterAccept.IsV4 k.octets) : v.Next k (RouterAccept.destination k.octets) := by
  unfold RouterAccept.View.Next; simp [hn4]

theorem view_next_of_no_route {R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (hfr : OptionsFramed (RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20)))
    (hnsr : ∀ q op, (q, op) ∈ (RouterAccept.framing k.octets).items → (decodeIpv4Option op).isSourceRoute = false) :
    v.Next k (RouterAccept.destination k.octets) := by
  unfold RouterAccept.View.Next
  by_cases hc : k.Passes ∧ RouterAccept.IsV4 k.octets
  · rw [ite_eq_left hc]
    exact ⟨_, options_refl_of_no_route (v.writer k) (RouterAccept.destination k.octets) _ hfr hnsr⟩
  · rw [ite_eq_right hc]

theorem view_next_unique {R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept)
    {a1 a2 : RouterAccept.Octets} (h1 : v.Next k a1) (h2 : v.Next k a2)
    (h60 : RouterAccept.IsV4 k.octets → RouterAccept.headerLength k.octets ≤ 60) :
    a1 = a2 := by
  unfold RouterAccept.View.Next at h1 h2
  by_cases hc : k.Passes ∧ RouterAccept.IsV4 k.octets
  · rw [ite_eq_left hc] at h1 h2
    obtain ⟨_, ho1⟩ := h1; obtain ⟨_, ho2⟩ := h2
    have h40 : (RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20)).length ≤ 40 := by
      simp only [RouterAccept.part, List.length_take]; have := h60 hc.2; omega
    exact options_last_unique (w := v.writer k) (fun _ hm => hm.1) ho1 h40 ho2
  · rw [ite_eq_right hc] at h1 h2; exact h1.trans h2.symm

/-- Semantic specification for `table.next_stop` proving `v.Next k (coreAddrOctets addr)`. -/
theorem next_stop_view_next {D R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (ports : Slice (interface.Port D)) (p : Slice U8)
    (hOwns : OwnsV4Spec ports k.source (v.Mine k.source))
    (hp : p.val = k.octets) (hpass : k.Passes) (hv4 : RouterAccept.IsV4 k.octets)
    (hwhole : RouterAccept.Whole k.octets)
    (hsr : ∀ hdr : Slice U8, hdr.val = p.val.take (RouterAccept.headerLength k.octets) →
      RouterProofs.Effect.Options.SourceRoutesOk hdr)
    (hnd : NoDupOnce (RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20))) :
    table.next_stop ports k.source p ⦃ addr =>
      ∃ a : Array U8 4#usize, addr = .V4 a ∧ v.Next k (coreAddrOctets addr) ⦄ := by
  have hwhole4 : 20 ≤ RouterAccept.headerLength k.octets ∧
      RouterAccept.headerLength k.octets ≤ k.octets.length := by
    unfold RouterAccept.Whole at hwhole; simp only [hv4, ↓reduceIte] at hwhole; exact ⟨hwhole.1, hwhole.2.1⟩
  have h0lt : 0 < p.length := by show 0 < p.val.length; rw [hp]; omega
  have hhl_eq : RouterAccept.headerLength k.octets = (p.val[0]!.val % 16) * 4 := by
    unfold RouterAccept.headerLength; simp only [hv4, ↓reduceIte]
    rw [← hp, optByte_eq_getElem! p.val 0 h0lt]
  have hle_p : (p.val[0]!.val % 16) * 4 ≤ p.length := by
    show (p.val[0]!.val % 16) * 4 ≤ p.val.length; rw [← hhl_eq, hp]; exact hwhole4.2
  unfold table.next_stop
  step with RouterProofs.Effect.Header.header4_spec p h0lt hle_p as ⟨hdr, hhdr_len, hhdr_60, hhdr_val⟩
  have hhdr_hl : hdr.length = RouterAccept.headerLength k.octets := hhdr_len.trans hhl_eq.symm
  have hhdr_take : hdr.val = p.val.take (RouterAccept.headerLength k.octets) := by rw [← hhdr_hl]; exact hhdr_val
  obtain ⟨s, back, hidx1, _, hsl1, hback1⟩ :=
    array_index_mut_range_to' (Array.repeat 60#usize 0#u8) (Slice.len hdr)
      (by rw [Slice.len_val]; exact hhdr_60)
  rw [hidx1, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s hdr (by rw [hsl1, Slice.len_val]) as ⟨s1, hs1⟩
  have hs1_len : s1.length = hdr.length := by rw [Slice.length, hs1]
  have hcopy1 : (back s1).val.take hdr.length = hdr.val := by
    have h1 := hback1 s1 (hs1_len.trans (Slice.len_val hdr).symm)
    rw [Slice.len_val] at h1; rw [h1, hs1]
  obtain ⟨s2, back1, hidx2, hs2_val, hs2_len, hback2⟩ :=
    array_index_mut_range_to' (back s1) (Slice.len hdr)
      (by rw [Slice.len_val]; exact hhdr_60)
  rw [hidx2, bind_ok]
  have hs2_eq : s2.val = hdr.val := by rw [hs2_val, Slice.len_val, hcopy1]
  have hs2_sr : RouterProofs.Effect.Options.SourceRoutesOk s2 := hsr s2 (hs2_eq.trans hhdr_take)
  have hs2_drop20 : s2.val.drop 20 = RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20) := by
    rw [hs2_eq, hhdr_take, hp]; unfold RouterAccept.part; rw [List.drop_take]
  have hs2_part16 : RouterAccept.part s2.val 16 4 = RouterAccept.destination k.octets := by
    unfold RouterAccept.destination; simp only [hv4, ↓reduceIte]
    unfold RouterAccept.part
    rw [hs2_eq, hhdr_take, hp, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  set w := v.writer k
  set wD : RouterAccept.Writer := ⟨w.mine, fun me => me.length = 4, w.clock⟩
  have hfr2 : OptionsFramed (s2.val.drop 20) := sourceRoutesOkFrom_to_optionsFramed s2 20 hs2_sr.2.2
  have hrel_refl : RecordRel wD (s2.val.drop 20) (s2.val.drop 20) := recordRel_refl wD _ hfr2
  have ha4 : (Array.repeat 4#usize 0#u8).val.length = 4 := by simp
  step with follow_route_after_record_spec (w := wD) hOwns s2 (Array.repeat 4#usize 0#u8) (s2.val.drop 20)
    ha4 hs2_sr hrel_refl (by rw [hs2_drop20]; exact hnd) as ⟨s3, hs3_len, _, hs3_opts⟩
  have hcopy2 : (back1 s3).val.take hdr.length = s3.val := hback2 s3 (hs3_len.trans hs2_len)
  have h20_hdr : 20 ≤ hdr.length := by omega
  have hget_c2 : ∀ idx, idx < 20 → (back1 s3).val[idx]! = s3.val[idx]! := fun idx hidx => by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, ← hcopy2,
      List.getElem?_take_of_lt (by omega)]
  step as ⟨b16, hb16⟩; step as ⟨b17, hb17⟩; step as ⟨b18, hb18⟩; step as ⟨b19, hb19⟩
  have hs3_hl : s3.length = hdr.length := by rw [hs3_len, hs2_len, Slice.len_val]
  have hmake_val : (Array.make 4#usize [b16, b17, b18, b19]).val = RouterAccept.part s3.val 16 4 := by
    rw [part_eq_quad s3.val 16 (by show 16 + 4 ≤ s3.length; omega)]
    have hc2_len : (back1 s3).val.length = 60 := by simp
    simp only [Array.make, Array.from_val, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hb16, ← getElem!_pos (back1 s3).val 16 (by omega), hget_c2 16 (by decide)]
    · rw [hb17, ← getElem!_pos (back1 s3).val 17 (by omega), hget_c2 17 (by decide)]
    · rw [hb18, ← getElem!_pos (back1 s3).val 18 (by omega), hget_c2 18 (by decide)]
    · rw [hb19, ← getElem!_pos (back1 s3).val 19 (by omega), hget_c2 19 (by decide)]
  refine ⟨Array.make 4#usize [b16, b17, b18, b19], rfl, ?_⟩
  unfold RouterAccept.View.Next; rw [ite_eq_left ⟨hpass, hv4⟩]
  dsimp only [coreAddrOctets, RouterAccept.octetsOf]; rw [hmake_val]
  rw [hs2_part16, hs2_drop20] at hs3_opts
  have hd4 : (RouterAccept.destination k.octets).length = 4 := by
    unfold RouterAccept.destination; simp only [hv4, ↓reduceIte, RouterAccept.part, List.length_take, List.length_drop]; omega
  have h40 : (RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20)).length ≤ 40 := by
    simp only [RouterAccept.part, List.length_take]; omega
  exact options_retarget_me hs3_opts (writer_self_me v k) hd4 h40

/-! ## Part 2: `table.Table.write_options` -> `RouterAccept.Options` -/

/-- Contract on `table.Table.source_towards` for IPv4 targets: returns a 4-octet
address belonging to some active port, or `none` only when no port has any IPv4
address. -/
def SourceTowardsV4Spec {Ports Routes D R : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (v : RouterAccept.View R) : Prop :=
  ∀ (hop : rules.Hop) (a : Array U8 4#usize),
    table.Table.source_towards portRoom routeRoom t hop (.V4 a) ⦃ o =>
      match o with
      | some (.V4 me) => ∃ p n, v.Has p me.val n
      | some (.V6 _) => False
      | none => ∀ p addr n, v.Has p addr n → addr.length ≠ 4 ⦄

/-- Semantic specification for `table.Table.write_options` on a `.Port` IPv4 hop,
producing `RouterAccept.Options (some (v.writer k)) false`. -/
theorem write_options_spec {Ports Routes D R : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : RouterAccept.Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (header : Slice U8) (port : Usize) (addr : Array U8 4#usize)
    (hNow : t.now = v.now) (hNonneg : 0 ≤ v.now.micros.val)
    (hSrc : SourceTowardsV4Spec portRoom routeRoom t v)
    (hOwns : ∀ ports : Slice (interface.Port D), ports.val = portsIn t.ports →
      OwnsV4Spec ports k.source (v.Mine k.source))
    (hok : RouterProofs.Effect.Options.OptionsOk header)
    (hnd : NoDupOnce (header.val.drop 20)) :
    table.Table.write_options portRoom routeRoom t header k.source (.Port port (.V4 addr)) ⦃ header' =>
      header'.length = header.length ∧ header'.val.take 16 = header.val.take 16 ∧
      RouterAccept.Options (some (v.writer k)) false
        (RouterAccept.part header.val 16 4) (header.val.drop 20)
        (RouterAccept.part header'.val 16 4) (header'.val.drop 20) ⦄ := by
  unfold table.Table.write_options
  have hlen_val : header.val.length = header.length := rfl
  step with hSrc (.Port port (.V4 addr)) addr as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨trivial, trivial, options_refl_of_not_mine ?_ ?_ (optionsOkFrom_to_optionsFramed header 20 hok.2.2)⟩
    · rintro d hd4 ⟨p, own, n, hhas, hown | hany, _⟩
      · subst hown; exact ho p d n hhas hd4
      · exact absurd hd4 (by have := hany.1; omega)
    · unfold RouterAccept.part; rw [List.length_take, List.length_drop, hlen_val]; have := hok.1; omega
  | some a1 =>
    cases a1 with
    | V6 _ => exact False.elim ho
    | V4 me =>
      dsimp only at ho ⊢
      obtain ⟨ports, hall, hports_eq⟩ := hPorts.all t.ports
      rw [hall, bind_ok]
      obtain ⟨ms, hms_eq, hms_val⟩ := RouterProofs.Table.now_ms_spec portRoom routeRoom t
      rw [hms_eq, bind_ok]; simp only [lift, bind_ok]
      have hms_view : ms.val = v.ms := by
        rw [hms_val, hNow]; unfold RouterAccept.View.ms RouterAccept.msOf
        cases hmic : v.now.micros.val with
        | ofNat _ => omega
        | negSucc _ => exact absurd hNonneg (by omega)
      have hme_ok : (v.writer k).me me.val := ⟨by simp, ho⟩
      have hclk_ok : (v.writer k).clock =
          (core.num.U32.to_be_bytes ((UScalar.cast .U32 ms : U32) ||| 2147483648#u32)).val :=
        (u32_clock_eq_view_clock v ms hms_view).symm
      exact record_follow_route_spec (hOwns ports hports_eq) header me _ hme_ok hclk_ok hok hnd

/-! ## Part 3: `router.Router.go_a_hop` -> `HopLess` and `View.Leaves` -/

private theorem optionsOk_set8 (s1 s2 : Slice U8) (hlen : s1.length = s2.length)
    (h20 : 20 ≤ s1.length) (hdrop : s1.val.drop 20 = s2.val.drop 20)
    (hok : RouterProofs.Effect.Options.OptionsOk s1) :
    RouterProofs.Effect.Options.OptionsOk s2 := by
  have heq : ∀ idx, 20 ≤ idx → idx < s1.length → s1.val[idx]! = s2.val[idx]! := fun idx hge _ => by
    have : ∀ (l : List U8), l[idx]! = (l.drop 20)[idx - 20]! := fun l => by
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hge]
    rw [this s1.val, hdrop, ← this s2.val]
  refine ⟨by omega, by have := hok.2.1; omega, ?_⟩
  have haux : ∀ j, 20 ≤ j → RouterProofs.Effect.Options.OptionsOkFrom s1 j →
      RouterProofs.Effect.Options.OptionsOkFrom s2 j := by
    intro j hj hokj
    generalize hk : s1.length - j = n
    induction n using Nat.strong_induction_on generalizing j with
    | _ n ih =>
      subst hk; unfold RouterProofs.Effect.Options.OptionsOkFrom at hokj ⊢
      by_cases hjlt : j < s1.length
      · simp only [hjlt, ↓reduceDIte] at hokj; simp only [show j < s2.length by omega, ↓reduceDIte]
        rw [← heq j hj hjlt]
        split at hokj <;> rename_i hk0
        · simp only [hk0, ↓reduceIte]
        · simp only [hk0, ↓reduceIte]
          split at hokj <;> rename_i hk1
          · simp only [hk1, ↓reduceIte]; exact ih (s1.length - (j + 1)) (by omega) (j + 1) (by omega) hokj rfl
          · simp only [hk1, ↓reduceIte]
            obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hokj
            rw [← heq (j + 1) (by omega) h1lt]
            refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
            · have hrt' := hrt hrk; rw [← heq (j + 2) (by omega) (by have := hrt'.1; omega)]; exact hrt'
            · have hts' := hts htk; rw [← heq (j + 2) (by omega) (by have := hts'.1; omega),
                ← heq (j + 3) (by omega) (by have := hts'.1; omega)]; exact hts'
            · exact ih (s1.length - (j + s1.val[j + 1]!.val)) (by omega) _ (by omega) (hrest h2sz) rfl
      · simp only [show ¬ j < s2.length by omega, ↓reduceDIte]
  exact haux 20 (Nat.le_refl _) hok.2.2

private theorem usize_gt_20_iff (x : Usize) : (x > 20#usize) ↔ 20 < x.val := by scalar_tac

/-- Semantic specification for `router.Router.go_a_hop` establishing
`RouterAccept.HopLess (v.writer k) k.octets last out` on the `at_hand` slot while
preserving all other slots, metadata, and queue cursors. -/
theorem go_a_hop_hopLess_spec {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {ruleInst : rules.Rule R} {devInst : fictionet_stack.device.Device D}
    {portsIn : Ports → List (interface.Port D)}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hPorts : RouterAccept.Keeps portRoom portsIn)
    (hSlots : RouterAccept.Keeps slotRoom slotsIn)
    (self : router.Router Ports Routes Slots R) (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (hop : rules.Hop)
    (hat : self.queue.at_hand.val < (slotsIn self.queue.slots).length)
    (hslot_le : ((slotsIn self.queue.slots)[self.queue.at_hand.val]).len.val ≤ MTU.val)
    (hoct : ((slotsIn self.queue.slots)[self.queue.at_hand.val]).octets.val.take
      ((slotsIn self.queue.slots)[self.queue.at_hand.val]).len.val = k.octets)
    (hwhole : RouterAccept.Whole k.octets)
    (hhops : if RouterAccept.IsV4 k.octets then 2 ≤ RouterAccept.byte k.octets 8 else 2 ≤ RouterAccept.byte k.octets 7)
    (hNow : self.table.now = v.now) (hNonneg : 0 ≤ v.now.micros.val)
    (hSrc : SourceTowardsV4Spec portRoom routeRoom self.table v)
    (hOwns : ∀ ports : Slice (interface.Port D), ports.val = portsIn self.table.ports →
      OwnsV4Spec ports k.source (v.Mine k.source))
    (hhop4 : RouterAccept.IsV4 k.octets → ∃ (port : Usize) (addr : Array U8 4#usize), hop = .Port port (.V4 addr))
    (hok : RouterAccept.IsV4 k.octets → ∀ hdr : Slice U8, hdr.val = k.octets.take (RouterAccept.headerLength k.octets) →
      RouterProofs.Effect.Options.OptionsOk hdr)
    (hnd : RouterAccept.IsV4 k.octets →
      NoDupOnce (RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20))) :
    router.Router.go_a_hop portRoom routeRoom slotRoom ruleInst devInst self k.source hop ⦃ after =>
      ∃ slot' last out,
        after.table = self.table ∧ after.rule = self.rule ∧
        slotsIn after.queue.slots = (slotsIn self.queue.slots).set self.queue.at_hand.val slot' ∧
        after.queue.first = self.queue.first ∧ after.queue.last = self.queue.last ∧
        after.queue.free = self.queue.free ∧ after.queue.at_hand = self.queue.at_hand ∧
        slot'.len = ((slotsIn self.queue.slots)[self.queue.at_hand.val]).len ∧
        slot'.origin = ((slotsIn self.queue.slots)[self.queue.at_hand.val]).origin ∧
        slot'.time = ((slotsIn self.queue.slots)[self.queue.at_hand.val]).time ∧
        slot'.is_silent = ((slotsIn self.queue.slots)[self.queue.at_hand.val]).is_silent ∧
        slot'.held = ((slotsIn self.queue.slots)[self.queue.at_hand.val]).held ∧
        slot'.next = ((slotsIn self.queue.slots)[self.queue.at_hand.val]).next ∧
        slot'.octets.val.take slot'.len.val = out ∧
        RouterAccept.HopLess (v.writer k) k.octets last out ⦄ := by
  set sl := (slotsIn self.queue.slots)[self.queue.at_hand.val]
  obtain ⟨qback, hqmut, hqwrite⟩ := RouterProofs.Queue.at_hand_mut_spec hSlots self.queue hat
  obtain ⟨octets, oback, homut, hoct_val, hoct_len, hoback⟩ :=
    RouterProofs.Effect.Memory.slot_octets_mut_ok sl hslot_le
  have hoct_k : octets.val = k.octets := hoct_val.trans hoct
  have hoct_vlen : octets.val.length = octets.length := rfl
  have hlen20 : 20 ≤ octets.length := by
    show 20 ≤ octets.val.length; rw [hoct_k]
    unfold RouterAccept.Whole at hwhole
    by_cases hv4 : RouterAccept.IsV4 k.octets <;> simp only [hv4, ↓reduceIte] at hwhole <;> omega
  unfold router.Router.go_a_hop
  dsimp only [sl] at homut
  rw [hqmut, bind_ok, Std.uncurry_apply_pair, homut, bind_ok, Std.uncurry_apply_pair]
  step as ⟨b0, hb0⟩
  step as ⟨ver, hver, _⟩
  have hver_div : ver.val = RouterAccept.byte k.octets 0 / 16 := by
    rw [hver, Nat.shiftRight_eq_div_pow, hb0, ← getElem!_pos octets.val 0 (by omega), hoct_k,
      optByte_eq_getElem! k.octets 0 (by rw [← hoct_k]; omega)]
  by_cases hne4 : (ver != 4#u8) = true
  · simp only [hne4, ↓reduceIte]
    have hnot4 : ¬ RouterAccept.IsV4 k.octets := by
      unfold RouterAccept.IsV4; intro h4
      have hveq : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hver_div, h4]; rfl)
      simp [hveq] at hne4
    simp only [hnot4, ↓reduceIte] at hhops
    step as ⟨b7, hb7⟩
    have hb7_eq : b7 = k.octets[7]! := by rw [hb7, ← getElem!_pos octets.val 7 (by omega), hoct_k]
    have hb7_val : b7.val = RouterAccept.byte k.octets 7 := by
      rw [hb7_eq, optByte_eq_getElem! k.octets 7 (by rw [← hoct_k]; omega)]
    simp only [lift, bind_ok]
    step as ⟨octets1, hoct1⟩
    have ho1_len : octets1.length = sl.len.val := by
      show octets1.val.length = sl.len.val; rw [hoct1, Slice.set_val_eq, List.length_set]; exact hoct_len
    have ho1_val : octets1.val = k.octets.set 7 (Wire.byte (RouterAccept.byte k.octets 7 - 1)) := by
      rw [hoct1, Slice.set_val_eq, hoct_k, u8_sat_sub_one b7, hb7_val, show (7#usize).val = 7 from rfl]
    have hob := hoback octets1 ho1_len
    have hqw := hqwrite (oback octets1)
    refine ⟨oback octets1, RouterAccept.destination k.octets, octets1.val, ?_⟩
    repeat' (apply And.intro)
    all_goals first
      | exact hqw.1 | exact hqw.2.1 | exact hqw.2.2.1 | exact hqw.2.2.2.1 | exact hqw.2.2.2.2
      | exact hob.2.1 | exact hob.2.2.1 | exact hob.2.2.2.1 | exact hob.2.2.2.2.1
      | exact hob.2.2.2.2.2.1 | exact hob.2.2.2.2.2.2
      | (rw [hob.2.1]; exact hob.1)
      | (rw [ho1_val]; exact .v6 hnot4 hhops rfl)
  · rw [ite_eq_right hne4]
    have hv4 : RouterAccept.IsV4 k.octets := by
      unfold RouterAccept.IsV4; rw [← hver_div]
      have : ver = 4#u8 := by
        by_contra hne; exact hne4 (by simp [hne])
      rw [this]; rfl
    simp only [hv4, ↓reduceIte] at hhops
    have hwhole4 : 20 ≤ RouterAccept.headerLength k.octets ∧
        RouterAccept.headerLength k.octets ≤ k.octets.length := by
      unfold RouterAccept.Whole at hwhole; simp only [hv4, ↓reduceIte] at hwhole; exact ⟨hwhole.1, hwhole.2.1⟩
    step as ⟨b8, hb8⟩
    have hb8_eq : b8 = k.octets[8]! := by rw [hb8, ← getElem!_pos octets.val 8 (by omega), hoct_k]
    have hb8_val : b8.val = RouterAccept.byte k.octets 8 := by
      rw [hb8_eq, optByte_eq_getElem! k.octets 8 (by rw [← hoct_k]; omega)]
    simp only [lift, bind_ok]
    step as ⟨octets1, hoct1⟩
    have ho1_len : octets1.length = octets.length := by
      show octets1.val.length = octets.val.length; rw [hoct1, Slice.set_val_eq, List.length_set]
    have ho1_val : octets1.val = k.octets.set 8 (Wire.byte (RouterAccept.byte k.octets 8 - 1)) := by
      rw [hoct1, Slice.set_val_eq, hoct_k, u8_sat_sub_one b8, hb8_val, show (8#usize).val = 8 from rfl]
    step with RouterProofs.Effect.Header.ipv4_header_len_spec octets1 (by omega) as ⟨len, hlen_eq, hlen_60⟩
    have hlen_hl : len.val = RouterAccept.headerLength k.octets := by
      rw [hlen_eq, ho1_val]; unfold RouterAccept.headerLength; simp only [hv4, ↓reduceIte]
      rw [optByte_eq_getElem! k.octets 0 (by rw [← hoct_k]; omega),
        List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by decide : 8 ≠ 0)]
    have hlen_le : len.val ≤ octets1.length := by rw [hlen_hl, ho1_len]; show _ ≤ octets.val.length; rw [hoct_k]; exact hwhole4.2
    have hlen_20 : 20 ≤ len.val := by rw [hlen_hl]; exact hwhole4.1
    have ho1_drop_len : octets1.val.drop len.val = RouterAccept.body k.octets := by
      unfold RouterAccept.body; rw [hlen_hl, ho1_val]
      apply List.ext_getElem
      · rw [List.length_drop, List.length_drop, List.length_set]
      · intro i _ hi2; simp only [List.length_drop] at hi2
        rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
    have hmid : ∃ octets2 : Slice U8,
        (if len > 20#usize then do
          let (s1, idxBack) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := len } octets1
          let s2 ← table.Table.write_options portRoom routeRoom self.table s1 k.source hop
          ok (idxBack s2)
        else ok octets1) = ok octets2 ∧
        octets2.length = octets.length ∧
        octets2.val.drop len.val = RouterAccept.body k.octets ∧
        (octets2.val.take len.val).take 16 = octets1.val.take 16 ∧
        RouterAccept.Options (some (v.writer k)) false
          (RouterAccept.destination k.octets)
          (RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20))
          (RouterAccept.part (octets2.val.take len.val) 16 4)
          ((octets2.val.take len.val).drop 20) := by
      by_cases hgt20 : len > 20#usize
      · rw [ite_eq_left hgt20]
        obtain ⟨s1, idxBack, hidx, hs1_val, hs1_len, hidxBack⟩ := slice_index_mut_range_to_spec octets1 len hlen_le
        rw [hidx, bind_ok, Std.uncurry_apply_pair]
        obtain ⟨port, addr, hhop_eq⟩ := hhop4 hv4
        subst hhop_eq
        have hs1_drop20 : s1.val.drop 20 = RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20) := by
          rw [hs1_val, ho1_val, hlen_hl]; unfold RouterAccept.part; rw [List.drop_take]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_set]
          · intro i hi1 hi2; simp only [List.length_take, List.length_drop, List.length_set] at hi1 hi2
            rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
        have hs1_part16 : RouterAccept.part s1.val 16 4 = RouterAccept.destination k.octets := by
          unfold RouterAccept.destination; simp only [hv4, ↓reduceIte]
          rw [hs1_val, ho1_val, hlen_hl]; unfold RouterAccept.part; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_set]
          · intro i hi1 hi2; simp only [List.length_take, List.length_drop, List.length_set] at hi1 hi2
            rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
        let hdr0 : Slice U8 := Slice.from (k.octets.take (RouterAccept.headerLength k.octets)) (by
          simp only [List.length_take]; have := octets.property; rw [hoct_k] at this; omega)
        have hhdr0_val : hdr0.val = k.octets.take (RouterAccept.headerLength k.octets) := Slice.from_val _ _
        have hok_s1 : RouterProofs.Effect.Options.OptionsOk s1 := by
          refine optionsOk_set8 hdr0 s1 ?_ ?_ ?_ (hok hv4 hdr0 hhdr0_val)
          · show hdr0.val.length = s1.length; rw [hhdr0_val, hs1_len, hlen_hl, List.length_take, Nat.min_eq_left hwhole4.2]
          · show 20 ≤ hdr0.val.length; rw [hhdr0_val, List.length_take]; omega
          · rw [hhdr0_val, hs1_drop20]; unfold RouterAccept.part; rw [List.drop_take]
        obtain ⟨s2, hs2_eq, hs2_len, hs2_t16, hs2_opts⟩ := Library.ok_of_spec
          (write_options_spec hPorts self.table v k s1 port addr hNow hNonneg hSrc hOwns hok_s1 (by rw [hs1_drop20]; exact hnd hv4))
        rw [hs2_eq, bind_ok]
        obtain ⟨hb_len, hb_val⟩ := hidxBack s2 (hs2_len.trans hs1_len)
        have htake_b : (idxBack s2).val.take len.val = s2.val := by
          rw [hb_val, List.take_append_of_le_length (by show len.val ≤ s2.length; omega),
            List.take_of_length_le (by show s2.length ≤ len.val; omega)]
        have hdrop_b : (idxBack s2).val.drop len.val = RouterAccept.body k.octets := by
          rw [hb_val, List.drop_append_of_le_length (by show len.val ≤ s2.length; omega),
            List.drop_eq_nil_iff.mpr (by show s2.length ≤ len.val; omega), List.nil_append, ho1_drop_len]
        refine ⟨idxBack s2, rfl, hb_len.trans ho1_len, hdrop_b, ?_, ?_⟩
        · rw [htake_b, hs2_t16, hs1_val, List.take_take, Nat.min_eq_left (by omega)]
        · rw [htake_b]; rwa [hs1_part16, hs1_drop20] at hs2_opts
      · rw [ite_eq_right hgt20]
        have hlen20_eq : len.val = 20 := by have := mt (usize_gt_20_iff len).mpr hgt20; omega
        refine ⟨octets1, rfl, ho1_len, ho1_drop_len, (by rw [List.take_take, Nat.min_eq_left (by omega)]), ?_⟩
        have hpart0 : RouterAccept.part k.octets 20 (RouterAccept.headerLength k.octets - 20) = [] := by
          rw [← hlen_hl, hlen20_eq]; simp [RouterAccept.part]
        have hdrop0 : (octets1.val.take len.val).drop 20 = [] := by rw [List.drop_take, hlen20_eq]; simp
        have hp16_eq : RouterAccept.part (octets1.val.take len.val) 16 4 = RouterAccept.destination k.octets := by
          unfold RouterAccept.destination; simp only [hv4, ↓reduceIte]
          rw [ho1_val, hlen20_eq]; unfold RouterAccept.part; rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide)]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_set]
          · intro i hi1 hi2; simp only [List.length_take, List.length_drop, List.length_set] at hi1 hi2
            rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
        rw [hpart0, hdrop0, hp16_eq]; exact .none _
    obtain ⟨octets2, hoct2_eq, ho2_len, ho2_drop, ho2_t16, ho2_opts⟩ := hmid
    rw [hoct2_eq, bind_ok]
    obtain ⟨s1, idxBack, hidx, hs1_val, hs1_len, hidxBack⟩ := slice_index_mut_range_to_spec octets2 len (by omega)
    rw [hidx, bind_ok, Std.uncurry_apply_pair]
    step with seal_holds_spec s1 (by omega) as ⟨s2, hs2_len, hs2_same, hs2_holds⟩
    obtain ⟨hb_len, hb_val⟩ := hidxBack s2 (hs2_len.trans hs1_len)
    have hob := hoback (idxBack s2) (hb_len.trans (ho2_len.trans hoct_len))
    have hqw := hqwrite (oback (idxBack s2))
    have hs2_drop20 : s2.val.drop 20 = s1.val.drop 20 := seal_preserves_drop20 s1 s2 hs2_len hs2_same
    have hs2_part16 : RouterAccept.part s2.val 16 4 = RouterAccept.part s1.val 16 4 := by
      rw [part_eq_quad s2.val 16 (by show 16 + 4 ≤ s2.length; omega),
        part_eq_quad s1.val 16 (by show 16 + 4 ≤ s1.length; omega)]
      simp only [List.cons.injEq, and_true]
      exact ⟨hs2_same 16 (by omega) (by decide) (by decide), hs2_same 17 (by omega) (by decide) (by decide),
        hs2_same 18 (by omega) (by decide) (by decide), hs2_same 19 (by omega) (by decide) (by decide)⟩
    have hs2_byte_lt16 : ∀ i < 16, i ≠ 10 → i ≠ 11 → RouterAccept.byte s2.val i = RouterAccept.byte octets1.val i := by
      intro i hi h10 h11
      rw [optByte_eq_getElem! s2.val i (by show i < s2.length; omega), hs2_same i (by omega) h10 h11,
        optByte_eq_getElem! octets1.val i (by show i < octets1.length; omega),
        List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
      have : s1.val[i]? = (s1.val.take 16)[i]? := (List.getElem?_take_of_lt hi).symm
      rw [this, hs1_val, ho2_t16, List.getElem?_take_of_lt hi]
    refine ⟨oback (idxBack s2), RouterAccept.part s2.val 16 4, (idxBack s2).val, ?_⟩
    repeat' (apply And.intro)
    all_goals try first
      | exact hqw.1 | exact hqw.2.1 | exact hqw.2.2.1 | exact hqw.2.2.2.1 | exact hqw.2.2.2.2
      | exact hob.2.1 | exact hob.2.2.1 | exact hob.2.2.2.1 | exact hob.2.2.2.2.1
      | exact hob.2.2.2.2.2.1 | exact hob.2.2.2.2.2.2
      | (rw [hob.2.1]; exact hob.1)
    rw [hb_val, ho2_drop]
    refine RouterAccept.HopLess.v4 hv4 hhops (by show s2.length = _; rw [hs2_len, hs1_len, hlen_hl]) ?_ ?_ hs2_holds rfl ?_
    · intro i hi h8 h10 h11
      rw [hs2_byte_lt16 i hi h10 h11, optByte_eq_getElem! octets1.val i (by show i < octets1.length; omega),
        optByte_eq_getElem! k.octets i (by rw [← hoct_k]; omega), ho1_val,
        List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega : 8 ≠ i)]
    · rw [hs2_byte_lt16 8 (by decide) (by decide) (by decide),
        optByte_eq_getElem! octets1.val 8 (by show 8 < octets1.length; omega), ho1_val,
        List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by rw [← hoct_k]; omega)]
      have hb8_lt : b8.val < 256 := by have := b8.hBounds; simp only [UScalarTy.numBits] at this; exact this
      simp only [Option.getD_some, Wire.byte_val, Nat.mod_eq_of_lt (by omega : RouterAccept.byte k.octets 8 - 1 < 256)]
    · rw [hs2_drop20, hs2_part16, hs1_val]; exact ho2_opts

/-! ## `View.Leaves` wrappers -/

theorem view_leaves_of_hopLess {R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (hop : rules.Hop) (last out : RouterAccept.Octets)
    (hpass : k.Passes) (hne : hop ≠ .Host) (hstay : RouterAccept.StaysOnLink k hop)
    (hhl : RouterAccept.HopLess (v.writer k) k.octets last out) :
    v.Leaves k hop out := by
  unfold RouterAccept.View.Leaves; rw [ite_eq_left ⟨hpass, hne⟩]
  exact ⟨hstay, last, hhl⟩

theorem view_leaves_of_unchanged {R : Type} (v : RouterAccept.View R) (k : RouterAccept.Kept)
    (hop : rules.Hop) (h : ¬ (k.Passes ∧ hop ≠ .Host)) :
    v.Leaves k hop k.octets := by
  unfold RouterAccept.View.Leaves; rw [ite_eq_right h]

end RouterProofs.Contained.Packets
