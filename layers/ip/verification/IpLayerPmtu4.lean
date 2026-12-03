import IpLayerPmtuLemmas

/-! # The IPv4 path MTU entries of `layers/ip`

`layers/ip` keeps its IPv4 path MTU entries in a caller arena (`Host.pmtu4`,
read through `memory::Memory`); `path_mtu_entries.0` of them are in use, and
the entry for a destination is the one `destination % path_mtu_entries.0`
picks. An entry holds for its destination until it expires. This file:

* specifies `Host::payload_max4` (`payload_max4_native`, the limit `payload4`)
  and `Host::lower_pmtu4` (`lower_pmtu4_spec`: kept as it is, `lowerKeeps4`,
  or the entry `rowOf4` written, as Linux `__ip_rt_update_pmtu` does);
* reads 61 entries as `Whole.Pmtu4Cache` (`ipv4CacheOf`) and shows what
  lowering does there (`lower_pmtu4_observed`);
* specifies the legacy plateau search of `v4::lower_path`
  (`lower_path_plateau`) and the IPv4 size query (`max_sizes4_native`,
  `max_sizes4_observed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

/-- The entry an IPv4 destination picks among `n` entries
(`Host::payload_max4`: `destination as usize % path_mtu_entries.0`). -/
theorem slot4_spec (dst : U32) (n : Usize) (hn : 0 < n.val) :
    ∃ i : Usize, UScalar.cast .Usize dst % n = ok i ∧ i.val = dst.val % n.val := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.rem_spec (UScalar.cast .Usize dst) (y := n) (by omega))
  exact ⟨i, hi, by rw [hiv, U32.cast_Usize_val_eq]⟩

section Native4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}

/-- The IPv4 cache entry the destination picks among the first `n` entries. -/
def pathSlot4 (s : Slice PathMtu4) (n : Nat) (dst : U32) : PathMtu4 :=
  s.val.getD (dst.val % n) NO_PMTU4

theorem pathSlot4_eq (s : Slice PathMtu4) (n : Nat) (dst : U32) (h : dst.val % n < s.val.length) :
    pathSlot4 s n dst = s.val[dst.val % n] := by
  unfold pathSlot4
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- Whether the IPv4 entry `e` holds a path MTU for `dst` at the host's clock:
an IPv4 path MTU was learned, `e` holds one for `dst`, and it has not expired
(`Host::payload_max4`). -/
def holds4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e : PathMtu4) (dst : U32) : Bool :=
  h.learned_pmtu.1 && (((e.mtu != 0#u16) && decide (e.destination = dst)) && decide (h.now < e.expires))

/-- The longest IPv4 payload to `dst` when the host's IPv4 path MTU entries
are `s`: the link's, or less when an entry holding for `dst` says less. -/
def payload4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s : Slice PathMtu4) (dst : U32) :
    Nat :=
  if holds4 h (pathSlot4 s h.path_mtu_entries.1.val dst) dst = true then
    min h.payload_max.1.val ((pathSlot4 s h.path_mtu_entries.1.val dst).mtu.val - 20)
  else h.payload_max.1.val

theorem payload4_le (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s : Slice PathMtu4)
    (dst : U32) : payload4 h s dst ≤ h.payload_max.1.val := by
  unfold payload4
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

/-- `Host::payload_max4`. -/
theorem payload_max4_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) {s : Slice PathMtu4}
    (hs : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref h.pmtu4 = ok s)
    (hcount : h.learned_pmtu.1 = true →
      0 < h.path_mtu_entries.1.val ∧ h.path_mtu_entries.1.val ≤ s.length)
    (dst : U32) :
    ∃ r, Host.payload_max4 mem h dst = ok r ∧ r.val = payload4 h s dst := by
  unfold Host.payload_max4 payload4 holds4
  rcases hpl : h.payload_max with ⟨link, l6⟩
  rcases hl : h.learned_pmtu with ⟨b, b6⟩
  rcases hc : h.path_mtu_entries with ⟨n, n6⟩
  rw [hl, hc] at hcount
  dsimp only at hcount ⊢
  cases b
  · exact ⟨link, by simp, by simp⟩
  · obtain ⟨hpos, hle⟩ := hcount rfl
    obtain ⟨i, hi, hiv⟩ := slot4_spec dst n hpos
    have hlt : i.val < s.length := by rw [hiv]; exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hle
    obtain ⟨e, he, hev⟩ := ok_of_spec (Slice.index_usize_spec s i hlt)
    have hslot : pathSlot4 s n.val dst = e := by
      rw [pathSlot4_eq s n.val dst (by rw [← hiv]; exact hlt), hev]
      simp only [hiv]
    have hconv : core.convert.num.FromU32U16.from e.mtu = UScalar.cast .U32 e.mtu := rfl
    simp only [hslot, hs, lift, hi, he, uncurry_apply_pair, bind_ok, ↓reduceIte, Bool.true_and]
    by_cases hh : ((e.mtu != 0#u16 && decide (e.destination = dst)) && decide (h.now < e.expires)) = true
    · simp only [hh, hconv, ↓reduceIte]
      let payload := core.num.U32.saturating_sub (UScalar.cast .U32 e.mtu) (UScalar.cast .U32 v4.HEADER)
      have hval : payload.val = e.mtu.val - 20 := by
        unfold payload
        rw [u32_sat_sub_val, UScalar.cast_val_eq, UScalar.cast_val_eq]
        have h1 : e.mtu.val < 2 ^ UScalarTy.U32.numBits := by
          have := e.mtu.hmax
          scalar_tac
        rw [Nat.mod_eq_of_lt h1, v4_header_val]
        rfl
      change ∃ r, (if payload < link then ok payload else ok link) = ok r ∧
        r.val = min link.val (e.mtu.val - 20)
      by_cases hb : payload < link
      · exact ⟨payload, by simp [hb], by rw [← hval, min_eq_right (Nat.le_of_lt hb)]⟩
      · exact ⟨link, by simp [hb], by rw [← hval, min_eq_left (Nat.le_of_not_gt hb)]⟩
    · simp only [hh, ↓reduceIte, Bool.false_eq_true]
      exact ⟨link, rfl, rfl⟩

/-- The configured IPv4 path MTU floor, at least 68 (`Host::lower_pmtu4`). -/
def floorU4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : U16 :=
  core.cmp.impls.OrdU16.max h.config.ipv4_path_mtu_floor fictionet_proto_ip.ipv4.MIN_FORWARD_MTU

theorem floorU4_val (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) :
    (floorU4 h).val = max h.config.ipv4_path_mtu_floor.val 68 := by
  rw [floorU4, ordU16_max_val, min_forward_val]

/-- The entry `Host::lower_pmtu4` writes for `dst` and a reported `mtu`: the
MTU raised to the floor, held for the expiry, marked held when the report was
below the floor. -/
def rowOf4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (mtu : U16) :
    PathMtu4 :=
  { destination := dst, mtu := core.cmp.impls.OrdU16.max mtu (floorU4 h),
    expires := core.num.U64.saturating_add h.now h.config.path_mtu_expiry_ms.1,
    floor := if mtu < floorU4 h then PathFloor.Held else PathFloor.Above }

theorem rowOf4_mtu (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (mtu : U16) :
    (rowOf4 h dst mtu).mtu.val = max mtu.val (floorU4 h).val := ordU16_max_val _ _

/-- When `Host::lower_pmtu4` leaves the host as it is: no entries; a report
above the path's current MTU; or the current MTU again, at or above the floor,
for a path whose entry is not this destination's or is less than half way to
its expiry (Linux `__ip_rt_update_pmtu`). -/
def lowerKeeps4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s : Slice PathMtu4)
    (dst : U32) (mtu : U16) : Prop :=
  h.path_mtu_entries.1.val = 0 ∨
    payload4 h s dst + 20 < max mtu.val (floorU4 h).val ∨
    (max mtu.val (floorU4 h).val = payload4 h s dst + 20 ∧ (floorU4 h).val ≤ mtu.val ∧
      (¬ ((pathSlot4 s h.path_mtu_entries.1.val dst).mtu ≠ 0#u16 ∧
          (pathSlot4 s h.path_mtu_entries.1.val dst).destination = dst) ∨
        h.now.val < (pathSlot4 s h.path_mtu_entries.1.val dst).expires.val -
          h.config.path_mtu_expiry_ms.1.val / 2))

/-- `Host::lower_pmtu4`: the host is kept as it is (`lowerKeeps4`), or the
destination's entry becomes `rowOf4` and an IPv4 path MTU is learned; nothing
else changes. -/
theorem lower_pmtu4_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) {s : Slice PathMtu4}
    (hs : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref h.pmtu4 = ok s)
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hcount : h.path_mtu_entries.1.val ≤ s.length)
    (hwidth : h.payload_max.1.val + 20 < 2 ^ 32) (dst : U32) (mtu : U16) :
    ∃ h', Host.lower_pmtu4 mem h dst mtu = ok h' ∧
      (lowerKeeps4 h s dst mtu → h' = h) ∧
      (¬ lowerKeeps4 h s dst mtu →
        h' = { h with learned_pmtu := (true, h.learned_pmtu.2), pmtu4 := h'.pmtu4 } ∧
        ∃ s', mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref h'.pmtu4 = ok s' ∧
          s'.val = s.val.set (dst.val % h.path_mtu_entries.1.val) (rowOf4 h dst mtu)) := by
  obtain ⟨back, hmut, hwb⟩ := lawful_mut law hs
  have hm1v : (core.cmp.impls.OrdU16.max mtu (floorU4 h)).val = max mtu.val (floorU4 h).val :=
    ordU16_max_val _ _
  have hcastm : (UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h))).val =
      max mtu.val (floorU4 h).val := by
    rw [U16.cast_U32_val_eq, hm1v]
  have hconv : ∀ x : U16, core.convert.num.FromU32U16.from x = UScalar.cast .U32 x := fun _ => rfl
  have hhdr : (UScalar.cast .U32 v4.HEADER).val = 20 := by
    rw [UScalar.cast_val_eq, v4_header_val]; rfl
  have hFdef : core.cmp.impls.OrdU16.max h.config.ipv4_path_mtu_floor
      fictionet_proto_ip.ipv4.MIN_FORWARD_MTU = floorU4 h := rfl
  unfold Host.lower_pmtu4 lowerKeeps4
  simp only [lift, bind_ok, hconv, hFdef]
  rcases hc : h.path_mtu_entries with ⟨n, n6⟩
  rcases hl : h.learned_pmtu with ⟨b, b6⟩
  rcases hx : h.config.path_mtu_expiry_ms with ⟨ex, ex6⟩
  rw [hc] at hcount
  have hrow : rowOf4 h dst mtu =
      { destination := dst, mtu := core.cmp.impls.OrdU16.max mtu (floorU4 h),
        expires := core.num.U64.saturating_add h.now ex,
        floor := if mtu < floorU4 h then PathFloor.Held else PathFloor.Above } := by
    simp only [rowOf4, hx]
  by_cases hn0 : n = 0#usize
  · have hn0v : n.val = 0 := by rw [hn0]; rfl
    refine ⟨h, by simp only [hn0, uncurry_apply_pair, ↓reduceIte, decide_not, gt_iff_lt],
        fun _ => rfl, fun hk => absurd (Or.inl (by simpa using hn0v)) hk⟩
  have hpos : 0 < n.val := by
    rcases Nat.eq_zero_or_pos n.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hn0
    · exact h0
  simp only at hcount
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h hs (fun _ => by rw [hc]; exact ⟨hpos,
      hcount⟩) dst
  have hrle : r.val ≤ h.payload_max.1.val := hrv ▸ payload4_le h s dst
  obtain ⟨cur, hcur, hcurv⟩ := ok_of_spec
    (UScalar.add_spec (x := r) (y := UScalar.cast .U32 v4.HEADER) (by
      rw [hhdr]
      have hmax : UScalar.max UScalarTy.U32 = 4294967295 := by
        rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
      omega))
  have hcurN : cur.val = payload4 h s dst + 20 := by rw [hcurv, hhdr, hrv]
  obtain ⟨i, hi, hiv⟩ := slot4_spec dst n hpos
  have hlt : i.val < s.length := by rw [hiv]; exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hcount
  obtain ⟨e, he, hev⟩ := ok_of_spec (Slice.index_usize_spec s i hlt)
  have hslot : pathSlot4 s n.val dst = e := by
    rw [pathSlot4_eq s n.val dst (by rw [← hiv]; exact hlt), hev]
    simp only [hiv]
  obtain ⟨s2, hupd, hs2⟩ := ok_of_spec (Slice.update_spec s i (rowOf4 h dst mtu) hlt)
  have hlen2 : s2.length = s.length := by rw [hs2]; simp
  have hwrite : ∃ s', mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref (back s2) = ok s' ∧
      s'.val = s.val.set (dst.val % n.val) (rowOf4 h dst mtu) :=
    ⟨s2, hwb s2 hlen2, by rw [hs2, Slice.set_val_eq, hiv]⟩
  rw [hrow] at hupd
  simp only [hslot]
  rcases Nat.lt_trichotomy cur.val (max mtu.val (floorU4 h).val) with hA | hC | hB
  · have hgt : UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h)) > cur := by
      show cur.val < (UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h))).val
      rw [hcastm]; exact hA
    refine ⟨h, by simp only [hn0, hr, hcur, hgt, uncurry_apply_pair, bind_ok, ↓reduceIte,
        decide_not, gt_iff_lt], fun _ => rfl,
      fun hk => absurd (Or.inr (Or.inl (by omega))) hk⟩
  · have hgt : ¬ UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h)) > cur := by
      show ¬ cur.val < (UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h))).val
      rw [hcastm]; omega
    have heqc : UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h)) = cur :=
      UScalar.eq_of_val_eq (by rw [hcastm]; exact hC.symm)
    by_cases hheld : mtu < floorU4 h
    · simp only [hheld, ↓reduceIte] at hupd
      have hheldN : mtu.val < (floorU4 h).val := hheld
      refine ⟨{ h with learned_pmtu := (true, b6), pmtu4 := back s2 }, ?_, fun hk => ?_,
        fun _ => ⟨by rw [hc], hwrite⟩⟩
      · simp only [hn0, hr, hcur, heqc, hheld, hi, hmut, hupd, uncurry_apply_pair, bind_ok,
          ↓reduceIte, decide_false, not_true_eq_false, Bool.and_false, Bool.false_eq_true,
          gt_iff_lt, lt_self_iff_false]
        rw [hc]
      · exfalso
        rcases hk with h0 | h1 | ⟨_, h2, _⟩ <;> omega
    · have hheldN : ¬ mtu.val < (floorU4 h).val := hheld
      obtain ⟨half, hhalf, hhalfv⟩ := UScalar.div_spec ex (y := 2#u64) (by decide)
      have hhalfN : half.val = ex.val / 2 := hhalfv
      have hsub : (h.now < core.num.U64.saturating_sub e.expires half) ↔
          h.now.val < e.expires.val - ex.val / 2 := by
        show h.now.val < (core.num.U64.saturating_sub e.expires half).val ↔ _
        rw [u64_sat_sub_val, hhalfN]
      by_cases hkeep : ¬ (e.mtu ≠ 0#u16 ∧ e.destination = dst) ∨
          h.now.val < e.expires.val - ex.val / 2
      · refine ⟨h, ?_, fun _ => rfl, fun hk => absurd (Or.inr (Or.inr ⟨by omega, by omega, hkeep⟩)) hk⟩
        rcases hkeep with hsame | hnow
        · by_cases hz : e.mtu = 0#u16
          · have hbz : (e.mtu != 0#u16) = false := by simp [hz]
            simp only [hn0, hr, hcur, heqc, hheld, hi, hs, he, hhalf, hbz, uncurry_apply_pair,
                bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_false_eq_true,
                Bool.and_true, Bool.false_and, Bool.true_or, Bool.not_false, Bool.false_eq_true,
                gt_iff_lt, lt_self_iff_false]
          · have hd : ¬ e.destination = dst := fun hd => hsame ⟨hz, hd⟩
            simp only [hn0, hr, hcur, heqc, hheld, hi, hs, he, hhalf, hd, uncurry_apply_pair,
                bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_false_eq_true,
                Bool.and_true, Bool.and_false, Bool.true_or, Bool.not_false, Bool.false_eq_true,
                gt_iff_lt, lt_self_iff_false]
        · have ht : h.now < core.num.U64.saturating_sub e.expires half := hsub.mpr hnow
          simp only [hn0, hr, hcur, heqc, hheld, hi, hs, he, hhalf, ht, uncurry_apply_pair,
              bind_ok, ↓reduceIte, decide_true, decide_not, not_false_eq_true, Bool.and_true,
              Bool.or_true, gt_iff_lt, lt_self_iff_false]
      · simp only [hheld, ↓reduceIte] at hupd
        have hz : e.mtu ≠ 0#u16 := fun hz => hkeep (Or.inl (fun hh => hh.1 hz))
        have hd : e.destination = dst := Classical.byContradiction fun hd =>
          hkeep (Or.inl (fun hh => hd hh.2))
        have ht : ¬ h.now < core.num.U64.saturating_sub e.expires half := fun ht =>
          hkeep (Or.inr (hsub.mp ht))
        have hbz : (e.mtu != 0#u16) = true := by simp [hz]
        refine ⟨{ h with learned_pmtu := (true, b6), pmtu4 := back s2 }, ?_, fun hk => ?_,
          fun _ => ⟨by rw [hc], hwrite⟩⟩
        · simp only [hn0, hr, hcur, heqc, hheld, hi, hs, he, hhalf, hbz, hd, ht, hmut, hupd,
            uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not,
            not_false_eq_true, Bool.and_true, Bool.or_false, Bool.not_true, Bool.false_eq_true,
            Bool.and_self, gt_iff_lt, lt_self_iff_false]
          rw [hc]
        · exfalso
          rcases hk with h0 | h1 | ⟨_, _, h3⟩
          · omega
          · omega
          · exact hkeep (Or.inr (by
              rcases h3 with h3 | h3
              · exact absurd ⟨hz, hd⟩ h3
              · exact h3))
  · have hgt : ¬ UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h)) > cur := by
      show ¬ cur.val < (UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h))).val
      rw [hcastm]; omega
    have hne : ¬ UScalar.cast .U32 (core.cmp.impls.OrdU16.max mtu (floorU4 h)) = cur := fun h' => by
      have := congrArg UScalar.val h'
      rw [hcastm] at this; omega
    refine ⟨{ h with learned_pmtu := (true, b6), pmtu4 := back s2 }, ?_, fun hk => ?_,
      fun _ => ⟨by rw [hc], hwrite⟩⟩
    · by_cases hheld : mtu < floorU4 h
      · simp only [hheld, ↓reduceIte] at hupd
        simp only [hn0, hr, hcur, hgt, hheld, hi, hmut, hupd, uncurry_apply_pair, bind_ok,
            ↓reduceIte, decide_false, not_true_eq_false, Bool.and_false, Bool.false_eq_true,
            gt_iff_lt]
        rw [hc]
      · simp only [hheld, ↓reduceIte] at hupd
        simp only [hn0, hr, hcur, hgt, hne, hheld, hi, hmut, hupd, uncurry_apply_pair, bind_ok,
            ↓reduceIte, decide_true, decide_false, decide_not, not_false_eq_true, Bool.and_true,
            Bool.false_eq_true, gt_iff_lt]
        rw [hc]
    · exfalso
      rcases hk with h0 | h1 | ⟨h2, _, _⟩ <;> omega

end Native4

/-! ## The IPv4 path MTU entries read as `Whole.Pmtu4Cache` -/

section Cache4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}

/-- The IPv4 entries `s` of host `h` read as a cache of occupied,
destination-tagged slots: an entry is there while it holds at the host's
clock (`Host::payload_max4`). -/
def ipv4CacheOf (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s : Slice PathMtu4) :
    Whole.Pmtu4Cache :=
  fun i =>
    let row := s.val.getD i.val NO_PMTU4
    if h.learned_pmtu.1 = true ∧ row.mtu ≠ 0#u16 ∧ h.now < row.expires then
      some (row.destination.bv, row.mtu.val)
    else none

theorem ipv4CacheOf_limit (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Slice PathMtu4) (hn : h.path_mtu_entries.1.val = 61) (link : Nat) (dst : U32) :
    (ipv4CacheOf h s).limit link dst.bv =
      if holds4 h (pathSlot4 s h.path_mtu_entries.1.val dst) dst = true then
        min link (pathSlot4 s h.path_mtu_entries.1.val dst).mtu.val else link := by
  rw [hn]
  unfold Whole.Pmtu4Cache.limit ipv4CacheOf Whole.Pmtu4Cache.slot holds4
  change (match (if h.learned_pmtu.1 = true ∧ (pathSlot4 s 61 dst).mtu ≠ 0#u16 ∧
        h.now < (pathSlot4 s 61 dst).expires then
      some ((pathSlot4 s 61 dst).destination.bv, (pathSlot4 s 61 dst).mtu.val) else none) with
    | some (tag, mtu) => if tag = dst.bv then min link mtu else link
    | none => link) = _
  have htag : (pathSlot4 s 61 dst).destination.bv = dst.bv ↔
      (pathSlot4 s 61 dst).destination = dst :=
    ⟨fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h), fun h => congrArg UScalar.bv h⟩
  by_cases hb : h.learned_pmtu.1 = true <;>
  by_cases hz : (pathSlot4 s 61 dst).mtu = 0#u16 <;>
  by_cases ht : h.now < (pathSlot4 s 61 dst).expires <;>
  by_cases hd : (pathSlot4 s 61 dst).destination = dst <;>
  simp [hb, hz, ht, hd, htag]

end Cache4

/-! ## Lowering an IPv4 path MTU, read on the cache -/

section Observed4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}

/-- With 61 entries, the limit the cache reading gives `dst` is the native
payload limit plus the 20-octet header. -/
theorem limit_payload4 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s : Slice PathMtu4)
    (hn : h.path_mtu_entries.1.val = 61) (link : Nat) (hpayload : h.payload_max.1.val + 20 = link)
    (dst : U32) (hfloor : (pathSlot4 s 61 dst).mtu ≠ 0#u16 → 20 ≤ (pathSlot4 s 61 dst).mtu.val) :
    (ipv4CacheOf h s).limit link dst.bv = payload4 h s dst + 20 := by
  rw [ipv4CacheOf_limit h s hn]
  unfold payload4
  rw [hn] at *
  by_cases hh : holds4 h (pathSlot4 s 61 dst) dst = true
  · rw [ite_eq_left hh, ite_eq_left hh]
    have hz : (pathSlot4 s 61 dst).mtu ≠ 0#u16 := by
      intro hz
      simp [holds4, hz] at hh
    have := hfloor hz
    omega
  · rw [ite_eq_right hh, ite_eq_right hh]
    omega

/-- Lowering an IPv4 path MTU (`Host::lower_pmtu4`), read on the cache of
61 entries (`ipv4CacheOf`): a report whose MTU, raised to the floor, is below
the path's current MTU replaces the destination's slot (`Pmtu4Cache.lower`);
one above it changes nothing; one equal to it keeps the path's MTU and every
other slot (the entry may be refreshed). Occupied entries stay at or above 68. -/
theorem lower_pmtu4_observed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) {s : Slice PathMtu4}
    (hs : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref h.pmtu4 = ok s)
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hn : h.path_mtu_entries.1.val = 61) (hlen : 61 ≤ s.length) (dst : U32) (mtu : U16)
    (link : Nat) (hpayload : h.payload_max.1.val + 20 = link) (hwidth : link < 2 ^ 32)
    (hclean : h.learned_pmtu.1 = false → ∀ row ∈ s.val, row.mtu = 0#u16)
    (hfresh : h.now < core.num.U64.saturating_add h.now h.config.path_mtu_expiry_ms.1)
    (hfloor : (pathSlot4 s 61 dst).mtu ≠ 0#u16 → 20 ≤ (pathSlot4 s 61 dst).mtu.val) :
    ∃ h' s', Host.lower_pmtu4 mem h dst mtu = ok h' ∧
      mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref h'.pmtu4 = ok s' ∧
      (max mtu.val (floorU4 h).val < (ipv4CacheOf h s).limit link dst.bv →
        ipv4CacheOf h' s' = (ipv4CacheOf h s).lower link dst.bv (max mtu.val (floorU4 h).val)) ∧
      ((ipv4CacheOf h s).limit link dst.bv < max mtu.val (floorU4 h).val → h' = h ∧ s' = s) ∧
      ((∀ row ∈ s.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) →
        ∀ row ∈ s'.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) ∧
      (max mtu.val (floorU4 h).val = (ipv4CacheOf h s).limit link dst.bv →
        (ipv4CacheOf h' s').limit link dst.bv = (ipv4CacheOf h s).limit link dst.bv ∧
        ∀ j, j ≠ Whole.Pmtu4Cache.slot dst.bv → ipv4CacheOf h' s' j = ipv4CacheOf h s j) := by
  obtain ⟨h', hrun, hkeep, hwrite⟩ :=
    lower_pmtu4_spec mem h hs law (by omega) (by omega) dst mtu
  have hlim := limit_payload4 h s hn link hpayload dst hfloor
  have hfl : 68 ≤ (floorU4 h).val := by rw [floorU4_val]; omega
  by_cases hk : lowerKeeps4 h s dst mtu
  · have h'h := hkeep hk
    subst h'h
    refine ⟨h', s, hrun, hs, fun hlt => ?_, fun _ => ⟨rfl, rfl⟩, id, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    exfalso
    unfold lowerKeeps4 at hk
    rcases hk with h0 | h1 | ⟨h2, _⟩ <;> omega
  · obtain ⟨hh', s', hs', hsv⟩ := hwrite hk
    have hlearned : h'.learned_pmtu.1 = true := by rw [hh']
    have hnow : h'.now = h.now := by rw [hh']
    have hrowm : (rowOf4 h dst mtu).mtu.val = max mtu.val (floorU4 h).val := rowOf4_mtu h dst mtu
    have hslotv : dst.val % h.path_mtu_entries.1.val < s.val.length := by
      rw [hn]; have := Nat.mod_lt dst.val (show 0 < 61 by decide); simp only [Slice.length] at hlen; omega
    have hself : ipv4CacheOf h' s' (Whole.Pmtu4Cache.slot dst.bv) =
        some (dst.bv, max mtu.val (floorU4 h).val) := by
      have hjv : (Whole.Pmtu4Cache.slot dst.bv).val = dst.val % h.path_mtu_entries.1.val := by
        rw [hn]; rfl
      unfold ipv4CacheOf
      simp only [hsv, hjv, getD_set_self' _ hslotv]
      have hz : (rowOf4 h dst mtu).mtu ≠ 0#u16 := by
        intro hz
        have := congrArg UScalar.val hz
        rw [hrowm] at this
        simp at this
        omega
      have ht : h'.now < (rowOf4 h dst mtu).expires := by rw [hnow]; exact hfresh
      rw [ite_eq_left ⟨hlearned, hz, ht⟩, hrowm]
      rfl
    have hother : ∀ j, j ≠ Whole.Pmtu4Cache.slot dst.bv → ipv4CacheOf h' s' j = ipv4CacheOf h s j := by
      intro j hj
      have hjv : dst.val % h.path_mtu_entries.1.val ≠ j.val := by
        intro he
        apply hj
        apply Fin.ext
        rw [← he, hn]
        rfl
      unfold ipv4CacheOf
      simp only [hsv, getD_set_ne' _ hjv]
      cases hb : h.learned_pmtu.1
      · have hrow : (s.val.getD j.val NO_PMTU4).mtu = 0#u16 := by
          rcases getD_mem_or s.val j.val NO_PMTU4 with hm | hm
          · exact hclean hb _ hm
          · rw [hm]; unfold NO_PMTU4; rfl
        simp only [hrow, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
      · simp only [hlearned, hnow]
    have hlimit' : (ipv4CacheOf h' s').limit link dst.bv = min link (max mtu.val (floorU4 h).val) := by
      unfold Whole.Pmtu4Cache.limit
      rw [hself]
      simp
    have hle : payload4 h s dst ≤ h.payload_max.1.val := payload4_le h s dst
    refine ⟨h', s', hrun, hs', fun hlt => ?_, fun hgt => ?_, fun old row inside occupied => ?_,
      fun heq => ⟨by rw [hlimit']; omega, hother⟩⟩
    · funext j
      unfold Whole.Pmtu4Cache.lower
      rw [ite_eq_left hlt]
      by_cases hj : j = Whole.Pmtu4Cache.slot dst.bv
      · rw [ite_eq_left hj, hj, hself]
      · rw [ite_eq_right hj, hother j hj]
    · exfalso
      exact hk (Or.inr (Or.inl (by omega)))
    · rw [hsv] at inside
      rcases List.mem_or_eq_of_mem_set inside with previous | rfl
      · exact old row previous occupied
      · rw [hrowm]; omega

end Observed4

/-! ## The legacy plateau search (`v4::lower_path`) and the IPv4 size query -/

section Plateau4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}

private theorem lower_path_plateau_from (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (corrected : U16)
    (plateaus : Std.Array U16 9#usize) (floor : ∀ x ∈ plateaus.val, 68 ≤ (x : U16).val) :
    ∀ (fuel : Nat) (index : Usize), 9 - index.val ≤ fuel →
      ∃ mtu : U16,
        v4.lower_path_loop mem h dst corrected plateaus index = Host.lower_pmtu4 mem h dst mtu ∧
        mtu.val = ((plateaus.val.drop index.val |>.map UScalar.val).find?
          (fun p => p < corrected.val)).getD 68 ∧ 68 ≤ mtu.val := by
  have hlen : plateaus.val.length = 9 := by simp
  have hin : ∀ index : Usize, (index < Slice.len (Array.to_slice plateaus)) ↔ index.val < 9 := by
    intro index
    show index.val < (Slice.len (Array.to_slice plateaus)).val ↔ _
    rw [Slice.len_val]
    simp [Array.to_slice]
  have hend : ∀ index : Usize, ¬ index.val < 9 →
      v4.lower_path_loop mem h dst corrected plateaus index =
        Host.lower_pmtu4 mem h dst fictionet_proto_ip.ipv4.MIN_FORWARD_MTU := by
    intro index past
    rw [v4.lower_path_loop]
    simp only [lift, bind_ok]
    rw [ite_eq_right (fun hh => past ((hin index).mp hh))]
  intro fuel
  induction fuel with
  | zero =>
    intro index remain
    refine ⟨fictionet_proto_ip.ipv4.MIN_FORWARD_MTU, hend index (by omega), ?_,
        by rw [min_forward_val]⟩
    rw [min_forward_val, List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ fuel ih =>
    intro index remain
    by_cases below : index.val < 9
    · obtain ⟨p, hp, hval⟩ := ok_of_spec (Array.index_usize_spec plateaus index
        (by simpa [Array.length] using below))
      have hidx : index.val < plateaus.val.length := by omega
      have drop : plateaus.val.drop index.val = p :: plateaus.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons hidx, hval]
      have hstep : v4.lower_path_loop mem h dst corrected plateaus index =
          if p < corrected then Host.lower_pmtu4 mem h dst p
          else (do
            let index1 ← index + 1#usize
            v4.lower_path_loop mem h dst corrected plateaus index1) := by
        rw [v4.lower_path_loop]
        simp only [lift, bind_ok]
        rw [ite_eq_left ((hin index).mpr below), hp, bind_ok]
      by_cases take : p < corrected
      · refine ⟨p, by rw [hstep, ite_eq_left take], ?_, ?_⟩
        · have lt : p.val < corrected.val := take
          simp [drop, lt]
        · rw [hval]
          exact floor _ (List.getElem_mem hidx)
      · obtain ⟨next, hn, hnv⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hnext : next.val = index.val + 1 := hnv
        obtain ⟨mtu, run, value, bound⟩ := ih next (by omega)
        refine ⟨mtu, ?_, ?_, bound⟩
        · rw [hstep, ite_eq_right take, hn, bind_ok, run]
        · have nlt : ¬ p.val < corrected.val := take
          simpa [drop, List.find?_cons, nlt, hnext] using value
    · refine ⟨fictionet_proto_ip.ipv4.MIN_FORWARD_MTU, hend index below, ?_,
        by rw [min_forward_val]⟩
      rw [min_forward_val, List.drop_eq_nil_of_le (by omega)]
      rfl

/-- `v4::lower_path` with no MTU reported: the first legacy plateau below the
corrected quoted length (RFC 1191 section 7), else 68. -/
theorem lower_path_plateau (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (corrected : U16) :
    ∃ mtu : U16,
      v4.lower_path_loop mem h dst corrected
        (Array.make 9#usize [32000#u16, 17914#u16, 8166#u16, 4352#u16, 2002#u16,
          1492#u16, 1006#u16, 508#u16, 296#u16]) 0#usize =
        Host.lower_pmtu4 mem h dst mtu ∧
      mtu.val = ([32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296].find?
        (fun p => p < corrected.val)).getD 68 ∧ 68 ≤ mtu.val := by
  let plateaus : Std.Array U16 9#usize :=
    Array.make 9#usize [32000#u16, 17914#u16, 8166#u16, 4352#u16, 2002#u16,
      1492#u16, 1006#u16, 508#u16, 296#u16]
  have floor : ∀ x ∈ plateaus.val, 68 ≤ (x : U16).val := by
    intro x hx
    simp [plateaus, Array.make_val] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hvalues : plateaus.val.map UScalar.val =
      [32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296] := by
    simp only [plateaus, Array.make_val, List.map_cons, List.map_nil]
    rfl
  obtain ⟨mtu, run, value, bound⟩ :=
    lower_path_plateau_from mem h dst corrected plateaus floor 9 0#usize (by decide)
  exact ⟨mtu, run, by simpa only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hvalues] using value,
    bound⟩

/-- The IPv4 receive limit is based on the link, and the send limit is the
native payload limit to the remote address (`payload4`). -/
theorem max_sizes4_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (query : U32 × U32 × U8)
    {sl : Slice PathMtu4}
    (hsl : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref s.host.pmtu4 = ok sl)
    (hcount : s.host.learned_pmtu.1 = true →
      0 < s.host.path_mtu_entries.1.val ∧ s.host.path_mtu_entries.1.val ≤ sl.length)
    (hlo : 576 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧ ans.1.val = s.host.config.mtu.val - 20 ∧
      ans.2.val = payload4 s.host sl query.2.1 := by
  apply ok_of_spec
  have hlenMax : LENGTH_MAX = 65535#usize := by unfold LENGTH_MAX; rfl
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  unfold Ip.max_sizes4
  rw [hlenMax, hhdr4]
  have hgt : s.host.config.mtu > 576#usize ∨ s.host.config.mtu.val = 576 := by
    by_cases h : s.host.config.mtu > 576#usize
    · exact Or.inl h
    · exact Or.inr (by scalar_tac)
  have hem : (if s.host.config.mtu > 576#usize then ok s.host.config.mtu else ok 576#usize) ⦃ em => em.val = s.host.config.mtu.val ⦄ := by
    rcases hgt with h | h
    · simp [h, WP.spec_ok]
    · have hng : ¬ (s.host.config.mtu > 576#usize) := by scalar_tac
      simp [hng, WP.spec_ok, h]
  obtain ⟨em, hem', hemv⟩ := ok_of_spec hem
  rw [hem', bind_ok]
  have hnotgt : ¬ (em > 65535#usize) := by scalar_tac
  simp only [hnotgt, ↓reduceIte]
  obtain ⟨diff, hdiff', hdiff⟩ := ok_of_spec (UScalar.sub_spec (x := em) (y := 20#usize) (by scalar_tac))
  rw [hdiff', bind_ok, bind_ok]
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem s.host hsl hcount query.2.1
  rcases query with ⟨src, dst, tos⟩
  dsimp only at hr hrv
  change (do
    let payload ← Host.payload_max4 mem s.host dst
    ok (UScalar.cast .U32 diff, payload)) ⦃ _ ⦄
  rw [hr, bind_ok, WP.spec_ok]
  refine ⟨?_, hrv⟩
  have diffVal : diff.val = em.val - 20 := hdiff.1
  have hlt : s.host.config.mtu.val - 20 < 2 ^ UScalarTy.U32.numBits := by
    have : 65535 < 2 ^ UScalarTy.U32.numBits := by decide
    omega
  rw [UScalar.cast_val_eq, diffVal, hemv, Nat.mod_eq_of_lt hlt]

/-- The native query answers the IPv4 maximum-size rule under the cache
reading of 61 entries. The caller establishes the floor of the queried slot. -/
theorem max_sizes4_observed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (query : U32 × U32 × U8)
    (cfg : HostConfig) (paths : HostPaths) {sl : Slice PathMtu4}
    (hsl : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref s.host.pmtu4 = ok sl)
    (hn : s.host.path_mtu_entries.1.val = 61) (hlen : 61 ≤ sl.length)
    (hlo : 576 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (hrcv : cfg.emtu4 = s.host.config.mtu.val)
    (hsnd : paths.sendLimit cfg
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
      s.host.config.mtu.val)
    (hfloor : (pathSlot4 sl 61 query.2.1).mtu ≠ 0#u16 →
      68 ≤ (pathSlot4 sl 61 query.2.1).mtu.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.MaxSizesWithPmtu4 cfg paths (ipv4CacheOf s.host sl)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ ans.1.val ans.2.val := by
  obtain ⟨ans, hquery, hr, hs⟩ := max_sizes4_native mem s now query hsl
    (fun _ => ⟨by omega, by omega⟩) hlo hhi
  refine ⟨ans, hquery, rfl, ?_, ?_⟩
  · change ans.1.val + 20 = cfg.emtu4
    omega
  · change ans.2.val + 20 =
      (ipv4CacheOf s.host sl).limit (paths.sendLimit cfg
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩)
        (addr4 (natBytes 4 query.2.1.val))
    rw [hsnd, addr4_natBytes, limit_payload4 s.host sl hn _ (by omega) query.2.1
      (fun hz => by have := hfloor hz; omega), hs]

end Plateau4

end IpLayerPmtu
