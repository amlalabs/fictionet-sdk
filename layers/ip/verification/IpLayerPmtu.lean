import IpLayerPmtuLemmas
import RfcFormIpReading

/-! # The IPv6 Path MTU entries (RFC 8201) in `rfc/ip`'s terms

`layers/ip` keeps its IPv6 Path MTU entries in a caller arena (`Host.pmtu6`);
`path_mtu_entries.1` of them are in use, 61 by default, and the path to a
destination is the entry `destination % path_mtu_entries.1` picks
(`pmtu6_slot` for the default). The reading (`RfcFormIpReading.ipPmtuPath6`)
takes that entry as the local representation of the path (RFC 8201 5.2), the
key `slotKey i`. This file:

* reads 61 entries as `rfc/ip`'s PMTU records (`pmtuPaths`) and finds each
  slot's record (`pathOf_slot`, `pathOf_unslotted`);
* gives the estimate of every IPv6 path from the entry its destination picks
  (`estimate_entry`) and bounds it (`PmtuShape`, `estimate_bounds`);
* shows the entry update `TooBigReceived6` allows (`too_big6_received`);
* specifies `pmtu6_slot`, `path_payload6` (an entry holds until it expires,
  `held6`) and `Host.too_big6` (`too_big6_spec`: a report below the estimate
  `est6` replaces the destination's entry; any other changes nothing). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

/-! ## Slot keys and the records the entries stand for -/

/-- The key slot `i`'s record is kept under (`RfcFormIpReading.ipPmtuPath6`). -/
def slotKey (i : Nat) : PathKey := ⟨true, [], [UInt8.ofNat i], 0⟩

theorem slotKey_inj {i j : Nat} (hi : i < 256) (hj : j < 256) (h : slotKey i = slotKey j) :
    i = j := by
  simp only [slotKey, PathKey.mk.injEq, List.cons.injEq, and_true, true_and] at h
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 8), Nat.mod_eq_of_lt (by omega : j < 2 ^ 8)] at this
  exact this

/-- An entry with nothing learned. -/
def none6 : Pmtu6 := ⟨0#u32, 0#u64⟩

/-- Slot `i` of the entries `t`. -/
def slot (t : List Pmtu6) (i : Nat) : Pmtu6 := t.getD i none6

/-- The record slot `i` holding `e` stands for: none while nothing is learned. -/
def entryOf (i : Nat) (e : Pmtu6) : Option PathEntry :=
  if e.mtu.val = 0 then none else some ⟨slotKey i, e.mtu.val, some e.too_big_at.val, none⟩

/-- The records of the entries `t` from slot `j` on. -/
def pmtuPathsFrom : Nat → List Pmtu6 → List PathEntry
  | _, [] => []
  | j, e :: t => (entryOf j e).toList ++ pmtuPathsFrom (j + 1) t

/-- The records of the entries `t`. -/
def pmtuPaths (t : List Pmtu6) : List PathEntry := pmtuPathsFrom 0 t

theorem mem_pmtuPathsFrom {x : PathEntry} :
    ∀ (t : List Pmtu6) (j : Nat), x ∈ pmtuPathsFrom j t →
      ∃ i, j ≤ i ∧ i < j + t.length ∧ entryOf i (slot t (i - j)) = some x
  | [], _, h => by simp [pmtuPathsFrom] at h
  | e :: t, j, h => by
    simp only [pmtuPathsFrom, List.mem_append, Option.mem_toList] at h
    rcases h with h | h
    · exact ⟨j, Nat.le_refl _, by simp, by simpa [slot] using h⟩
    · obtain ⟨i, hji, hit, hx⟩ := mem_pmtuPathsFrom t (j + 1) h
      refine ⟨i, by omega, by simp; omega, ?_⟩
      have : i - j = (i - (j + 1)) + 1 := by omega
      rw [this]; simpa [slot] using hx

theorem entryOf_key {i : Nat} {e : Pmtu6} {x : PathEntry} (h : entryOf i e = some x) :
    x.key = slotKey i := by
  unfold entryOf at h
  split at h
  · cases h
  · cases h; rfl

theorem find_pmtuPathsFrom :
    ∀ (t : List Pmtu6) (j m : Nat), j + t.length ≤ 256 → m < 256 →
      (pmtuPathsFrom j t).find? (fun e => decide (e.key = slotKey m)) =
        if j ≤ m ∧ m < j + t.length then entryOf m (slot t (m - j)) else none
  | [], j, m, _, _ => by simp [pmtuPathsFrom]
  | e :: t, j, m, hlen, hm => by
    simp only [List.length_cons] at hlen
    have ih := find_pmtuPathsFrom t (j + 1) m (by omega) hm
    simp only [pmtuPathsFrom, List.find?_append, ih, List.length_cons]
    by_cases hjm : j = m
    · subst hjm
      have hfirst : (entryOf j e).toList.find? (fun x => decide (x.key = slotKey j)) = entryOf j e := by
        cases h : entryOf j e with
        | none => rfl
        | some x => simp [entryOf_key h]
      have hc1 : (j + 1 ≤ j ∧ j < j + 1 + t.length) = False := eq_false (by omega)
      have hc2 : (j ≤ j ∧ j < j + (t.length + 1)) = True := eq_true ⟨Nat.le_refl _, by omega⟩
      rw [hfirst, ite_eq_right_of_eq_false _ _ hc1, ite_eq_left_of_eq_true _ _ hc2, Nat.sub_self]
      have hs : slot (e :: t) 0 = e := rfl
      rw [hs]
      cases entryOf j e <;> rfl
    · have hfirst : (entryOf j e).toList.find? (fun x => decide (x.key = slotKey m)) = none := by
        cases h : entryOf j e with
        | none => rfl
        | some x =>
          simp only [Option.toList_some, List.find?_cons, List.find?_nil]
          rw [entryOf_key h]
          have : slotKey j ≠ slotKey m := fun hk => hjm (slotKey_inj (by omega) hm hk)
          simp [this]
      rw [hfirst, Option.none_or]
      by_cases hin : j + 1 ≤ m ∧ m < j + 1 + t.length
      · have hin' : (j ≤ m ∧ m < j + (t.length + 1)) = True := eq_true ⟨by omega, by omega⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hin), ite_eq_left_of_eq_true _ _ hin']
        have : m - j = (m - (j + 1)) + 1 := by omega
        rw [this]; rfl
      · have hout : (j ≤ m ∧ m < j + (t.length + 1)) = False := eq_false (by omega)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_eq_right_of_eq_false _ _ hout]
theorem find_unslotted (t : List Pmtu6) (k : PathKey) (hk : ∀ i, i < t.length → k ≠ slotKey i) :
    (pmtuPaths t).find? (fun e => decide (e.key = k)) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, -, hit, hx⟩ := mem_pmtuPathsFrom t 0 hx
  have := entryOf_key hx
  simp only [decide_eq_true_eq]
  rw [this]
  exact fun h => hk i (by omega) h.symm

/-- The record of slot `i` (`i < 61`) in a state whose records are those of `t`. -/
theorem pathOf_slot {st : HostPaths} {t : List Pmtu6} (ht : t.length = 61)
    (hst : st.paths = pmtuPaths t) {i : Nat} (hi : i < 61) :
    st.pathOf (slotKey i) = entryOf i (slot t i) := by
  unfold HostPaths.pathOf
  rw [hst, pmtuPaths, find_pmtuPathsFrom t 0 i (by omega) (by omega)]
  simp [ht, hi]

/-- A key of no slot has no record. -/
theorem pathOf_unslotted {st : HostPaths} {t : List Pmtu6} (ht : t.length = 61)
    (hst : st.paths = pmtuPaths t) {k : PathKey} (hk : ∀ i, i < 61 → k ≠ slotKey i) :
    st.pathOf k = none := by
  unfold HostPaths.pathOf
  rw [hst]
  exact find_unslotted t k (fun i hi => hk i (by omega))

/-! ## The reading's representation and the estimate of an IPv6 path -/

/-- The slot of the IPv6 path to `destination`. -/
def slotOf (destination : List UInt8) : Nat := beNat destination 0 16 % 61

theorem slotOf_lt (d : List UInt8) : slotOf d < 61 := Nat.mod_lt _ (by decide)

theorem slotOf_natBytes (x : Nat) (hx : x < 2 ^ 128) : slotOf (natBytes 16 x) = x % 61 := by
  unfold slotOf
  rw [beNat_natBytes, Nat.mod_eq_of_lt (show x < 256 ^ 16 by simpa using hx)]

/-- The reading keeps an IPv6 path's record under its slot's key. -/
theorem pmtuKey_ip (cfg : HostConfig) (hcfg : cfg.pmtuPath6 = RfcFormIpReading.ipPmtuPath6)
    {k : PathKey} (hk : k.ipv6 = true) : pmtuKey cfg k = slotKey (slotOf k.destination) := by
  simp [pmtuKey, hk, hcfg, RfcFormIpReading.ipPmtuPath6, slotKey, slotOf]

/-- The estimate of an IPv6 path whose state's records are those of `t`: the
entry its destination picks, else the first-hop MTU. -/
theorem estimate_entry (cfg : HostConfig) (hcfg : cfg.pmtuPath6 = RfcFormIpReading.ipPmtuPath6)
    (hdisc : cfg.discover6 = true) {st : HostPaths} {t : List Pmtu6} (ht : t.length = 61)
    (hst : st.paths = pmtuPaths t) {k : PathKey} (hk : k.ipv6 = true) :
    st.estimate cfg k =
      (if (slot t (slotOf k.destination)).mtu.val = 0 then cfg.mtu6
       else (slot t (slotOf k.destination)).mtu.val) ∧
    st.sendLimit cfg k = st.estimate cfg k := by
  refine ⟨?_, by simp [HostPaths.sendLimit, discovers, hk, hdisc]⟩
  unfold HostPaths.estimate HostPaths.pmtuOf
  rw [pmtuKey_ip cfg hcfg hk, pathOf_slot ht hst (slotOf_lt _)]
  unfold entryOf
  by_cases h0 : (slot t (slotOf k.destination)).mtu.val = 0
  · simp [h0, firstHopMtu, hk]
  · simp [h0]

/-! ## Bounds on the records -/

/-- Every entry with something learned lies between the least of the link MTU
and 1280 and the link MTU (RFC 8201 4: "A node must not reduce its estimate of
the Path MTU below the IPv6 minimum link MTU"). -/
def TableOk (mtu : Nat) (t : List Pmtu6) : Prop :=
  ∀ e ∈ t, e.mtu.val ≠ 0 → min mtu 1280 ≤ e.mtu.val ∧ e.mtu.val ≤ mtu

/-- Every PMTU record is an IPv6 one, never raised, between the least of the
link MTU and 1280 and the link MTU. -/
def PmtuShape (mtu : Nat) (ps : List PathEntry) : Prop :=
  ∀ e ∈ ps, e.key.ipv6 = true ∧ min mtu 1280 ≤ e.pmtu ∧ e.pmtu ≤ mtu ∧ e.increasedAt = none

theorem shape_nil (mtu : Nat) : PmtuShape mtu [] := fun _ h => by cases h

theorem slot_mem {t : List Pmtu6} {i : Nat} (hi : i < t.length) : slot t i ∈ t := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem shape_of_table {mtu : Nat} {t : List Pmtu6} (ok : TableOk mtu t) :
    PmtuShape mtu (pmtuPaths t) := by
  intro x hx
  obtain ⟨i, -, hit, hx⟩ := mem_pmtuPathsFrom t 0 hx
  unfold entryOf at hx
  split at hx
  · cases hx
  · rename_i hne
    cases hx
    obtain ⟨lo, hi⟩ := ok _ (slot_mem (by omega)) hne
    exact ⟨rfl, lo, hi, rfl⟩

/-- Under `PmtuShape`, every IPv6 path's estimate lies between the least of the
link MTU and 1280 and the link MTU. -/
theorem estimate_bounds_effective (cfg : HostConfig) {mtu : Nat}
    (floor : min mtu 1280 ≤ cfg.mtu6) (bounded : cfg.mtu6 ≤ mtu) {st : HostPaths}
    (hp : PmtuShape mtu st.paths) {k : PathKey} (hk : k.ipv6 = true) :
    min mtu 1280 ≤ st.estimate cfg k ∧ st.estimate cfg k ≤ mtu := by
  unfold HostPaths.estimate
  cases h : st.pmtuOf cfg k with
  | none => simpa only [firstHopMtu, hk, ↓reduceIte] using ⟨floor, bounded⟩
  | some e =>
    have hm : e ∈ st.paths := by
      unfold HostPaths.pmtuOf HostPaths.pathOf at h
      exact List.mem_of_find?_eq_some h
    obtain ⟨-, lo, hi, -⟩ := hp e hm
    exact ⟨lo, hi⟩

theorem estimate_bounds (cfg : HostConfig) (mtu : Nat) (hmtu : cfg.mtu6 = mtu) {st : HostPaths}
    (hp : PmtuShape mtu st.paths) {k : PathKey} (hk : k.ipv6 = true) :
    min mtu 1280 ≤ st.estimate cfg k ∧ st.estimate cfg k ≤ mtu := by
  subst mtu
  exact estimate_bounds_effective cfg (Nat.min_le_left _ _) le_rfl hp hk

/-- Under `PmtuShape`, no record was raised. -/
theorem increasedAt_none {mtu : Nat} {st : HostPaths} (hp : PmtuShape mtu st.paths)
    (cfg : HostConfig) (k : PathKey) : (st.pmtuOf cfg k).bind PathEntry.increasedAt = none := by
  cases h : st.pmtuOf cfg k with
  | none => rfl
  | some e =>
    have hm : e ∈ st.paths := by
      unfold HostPaths.pmtuOf HostPaths.pathOf at h
      exact List.mem_of_find?_eq_some h
    simp [(hp e hm).2.2.2]

/-! ## A Packet Too Big, read: `TooBigReceived6` -/

theorem slot_set_self (t : List Pmtu6) {i : Nat} (hi : i < t.length) (x : Pmtu6) :
    slot (t.set i x) i = x := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hi)]
  rfl

theorem slot_set_ne (t : List Pmtu6) {i j : Nat} (hij : i ≠ j) (x : Pmtu6) :
    slot (t.set i x) j = slot t j := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

/-- The entry update `Host.too_big6` makes, read as `rfc/ip`'s PMTU records, is
the one `TooBigReceived6` allows for a Packet Too Big reporting `reported`
(at least 1280) about IPv6 path `k`: the path's estimate becomes the least of
`reported` and the estimate before (RFC 8201 4, 5.2), and the entries stay
within their bounds. -/
theorem too_big6_received_effective (cfg : HostConfig)
    (hcfg : cfg.pmtuPath6 = RfcFormIpReading.ipPmtuPath6) (hdisc : cfg.discover6 = true)
    {ceiling : Nat} (floor : min ceiling 1280 ≤ cfg.mtu6)
    (bounded : cfg.mtu6 ≤ ceiling) (hpos : 0 < cfg.mtu6)
    {st : HostPaths} {t : List Pmtu6} (ht : t.length = 61) (hst : st.paths = pmtuPaths t)
    (ok : TableOk ceiling t) {k : PathKey} (hk : k.ipv6 = true) (nowU : U64)
    (reported : U32) (h1280 : 1280 ≤ reported.val) (a : U32)
    (ha : a.val = min reported.val (if (slot t (slotOf k.destination)).mtu.val = 0 then cfg.mtu6
      else (slot t (slotOf k.destination)).mtu.val))
    (sent : Bool) :
    TooBigReceived6 cfg st nowU.val k reported.val sent
        { st with paths := pmtuPaths (t.set (slotOf k.destination) ⟨a, nowU⟩) } ∧
      TableOk ceiling (t.set (slotOf k.destination) ⟨a, nowU⟩) := by
  set s := slotOf k.destination with hs
  have hslt : s < 61 := slotOf_lt _
  set E := (if (slot t s).mtu.val = 0 then cfg.mtu6 else (slot t s).mtu.val) with hE
  have hEbounds : min ceiling 1280 ≤ E ∧ E ≤ ceiling := by
    rw [hE]; split
    · omega
    · rename_i hne
      exact ok _ (slot_mem (by omega)) hne
  have hest : st.estimate cfg k = E := by
    rw [(estimate_entry cfg hcfg hdisc ht hst hk).1]
  have ha_ne : a.val ≠ 0 := by omega
  have hlen' : (t.set s ⟨a, nowU⟩).length = 61 := by simp [ht]
  refine ⟨?_, ?_⟩
  · unfold TooBigReceived6
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hdisc, h1280⟩)]
    right
    refine ⟨a.val, ?_, ?_⟩
    · unfold Ipv6PmtuAfterTooBig
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hest]
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · rw [pmtuKey_ip cfg hcfg hk, increasedAt_none (hst ▸ shape_of_table ok) cfg k]
      refine ⟨?_, ?_, rfl, rfl, rfl⟩
      · rw [pathOf_slot hlen' rfl hslt, slot_set_self t (by omega)]
        simp only [entryOf, ha_ne, ↓reduceIte, hs]
      · intro k' hne
        by_cases hslot : ∃ m, m < 61 ∧ k' = slotKey m
        · obtain ⟨m, hm, rfl⟩ := hslot
          have hms : s ≠ m := fun h => hne (by rw [← h, hs])
          rw [pathOf_slot hlen' rfl hm, pathOf_slot ht hst hm, slot_set_ne t hms]
        · have hk' : ∀ i, i < 61 → k' ≠ slotKey i := fun i hi h => hslot ⟨i, hi, h⟩
          rw [pathOf_unslotted hlen' rfl hk', pathOf_unslotted ht hst hk']
  · intro e he hne
    rcases List.mem_or_eq_of_mem_set he with hm | rfl
    · exact ok e hm hne
    · exact ⟨by simp; omega, by simp; omega⟩

/-- A link using its configured MTU is the fixed-link case. -/
theorem too_big6_received (cfg : HostConfig)
    (hcfg : cfg.pmtuPath6 = RfcFormIpReading.ipPmtuPath6) (hdisc : cfg.discover6 = true)
    {mtuL : Nat} (hmtu6 : cfg.mtu6 = mtuL) (hpos : 0 < mtuL)
    {st : HostPaths} {t : List Pmtu6} (ht : t.length = 61) (hst : st.paths = pmtuPaths t)
    (ok : TableOk mtuL t) {k : PathKey} (hk : k.ipv6 = true) (nowU : U64)
    (reported : U32) (h1280 : 1280 ≤ reported.val) (a : U32)
    (ha : a.val = min reported.val (if (slot t (slotOf k.destination)).mtu.val = 0 then mtuL
      else (slot t (slotOf k.destination)).mtu.val))
    (sent : Bool) :
    TooBigReceived6 cfg st nowU.val k reported.val sent
        { st with paths := pmtuPaths (t.set (slotOf k.destination) ⟨a, nowU⟩) } ∧
      TableOk mtuL (t.set (slotOf k.destination) ⟨a, nowU⟩) := by
  subst mtuL
  exact too_big6_received_effective cfg hcfg hdisc (Nat.min_le_left _ _) le_rfl hpos
    ht hst ok hk nowU reported h1280 a ha sent

/-! ## `pmtu6_slot`, `path_payload6` and `Host.too_big6` -/

theorem pmtu6_slot_spec (d : U128) :
    ∃ s : Usize, pmtu6_slot d = ok s ∧ s.val = d.val % 61 := by
  have h61 : PMTU6_SLOTS = 61#usize := by simp [PMTU6_SLOTS]
  have hc : (UScalar.cast .U128 (61#usize : Usize)).val = 61 := by
    rw [usize_cast_u128]; rfl
  unfold pmtu6_slot
  rw [h61]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.rem_spec d (y := UScalar.cast .U128 (61#usize : Usize))
    (by rw [hc]; decide))
  refine ⟨UScalar.cast .Usize i, by simp only [lift, bind_ok, hi], ?_⟩
  rw [UScalar.cast_val_eq, hiv, hc]
  apply Nat.mod_eq_of_lt
  have : d.val % 61 < 61 := Nat.mod_lt _ (by decide)
  have : (61 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 32 ≤ UScalarTy.Usize.numBits by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
    omega
  omega

theorem index_slot (t : Std.Array Pmtu6 61#usize) (s : Usize) (hs : s.val < 61) :
    Array.index_usize t s = ok (slot t.val s.val) := by
  have hlen : s.val < t.length := by have := t.property; simp [Array.length] at *; omega
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec t s hlen)
  rw [hx, hxv]
  have : s.val < t.val.length := by have := t.property; simp at this; omega
  unfold slot; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl

theorem index_slot6 (t : Slice Pmtu6) (i : Usize) (hi : i.val < t.length) :
    Slice.index_usize t i = ok (slot t.val i.val) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec t i hi)
  rw [hx, hxv]
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Whether an IPv6 entry holds a PMTU at `now`: one was learned, less than
`expiry` before (`holds6`). -/
def held6 (e : Pmtu6) (now expiry : U64) : Bool :=
  (e.mtu != 0#u32) && decide (now < core.num.U64.saturating_add e.too_big_at expiry)

theorem holds6_eq (e : Pmtu6) (now expiry : U64) : holds6 e now expiry = ok (held6 e now expiry) := by
  simp only [holds6, held6, lift, bind_ok]

/-- `path_payload6`: the link's longest payload, or the entry's PMTU less the
40-octet header when the entry the destination picks holds and that is less. -/
theorem path_payload6_spec (t : Slice Pmtu6) (link : U32) (d : U128) (now expiry : U64) :
    ∃ r : U32, path_payload6 t link d now expiry = ok r ∧
      r.val = (if t.length = 0 then link.val
        else if held6 (slot t.val (d.val % t.length)) now expiry = true then
          min ((slot t.val (d.val % t.length)).mtu.val - 40) link.val
        else link.val) := by
  unfold path_payload6
  by_cases h0 : t.length = 0
  · refine ⟨link, ?_, by simp [h0]⟩
    simp [core.slice.Slice.is_empty, h0]
  · have hpos : 0 < t.length := Nat.pos_of_ne_zero h0
    have hlenc : (UScalar.cast .U128 (Slice.len t)).val = t.length := by
      rw [usize_cast_u128, Slice.len_val]
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.rem_spec d (y := UScalar.cast .U128 (Slice.len t)) (by rw [hlenc]; omega))
    have hi2N : i2.val = d.val % t.length := by rw [hi2v, hlenc]
    have hlt : i2.val < t.length := by rw [hi2N]; exact Nat.mod_lt _ hpos
    have hidx : (UScalar.cast .Usize i2).val = d.val % t.length := by
      rw [u128_cast_usize_of_lt t i2 hlt, hi2N]
    have hix : Slice.index_usize t (UScalar.cast .Usize i2) = ok (slot t.val (d.val % t.length)) := by
      rw [index_slot6 t _ (by rw [hidx]; exact Nat.mod_lt _ hpos), hidx]
    have hempty : core.slice.Slice.is_empty t = ok false := by
      simp [core.slice.Slice.is_empty, h0]
    simp only [hempty, bind_ok, lift, hi2, hix, holds6_eq, h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : held6 (slot t.val (d.val % t.length)) now expiry = true
    · simp only [hb, ↓reduceIte]
      have hsub : (core.num.U32.saturating_sub (slot t.val (d.val % t.length)).mtu
          (UScalar.cast .U32 v6.HEADER)).val = (slot t.val (d.val % t.length)).mtu.val - 40 := by
        rw [u32_sat_sub_val, UScalar.cast_val_eq, v6_header_val]
        rfl
      by_cases hlt' : core.num.U32.saturating_sub (slot t.val (d.val % t.length)).mtu
          (UScalar.cast .U32 v6.HEADER) < link
      · refine ⟨core.num.U32.saturating_sub (slot t.val (d.val % t.length)).mtu
          (UScalar.cast .U32 v6.HEADER), by simp only [hlt', ↓reduceIte], ?_⟩
        have : (core.num.U32.saturating_sub (slot t.val (d.val % t.length)).mtu
          (UScalar.cast .U32 v6.HEADER)).val < link.val := hlt'
        rw [hsub] at this ⊢
        omega
      · refine ⟨link, by simp only [hlt', ↓reduceIte], ?_⟩
        have : ¬ (core.num.U32.saturating_sub (slot t.val (d.val % t.length)).mtu
          (UScalar.cast .U32 v6.HEADER)).val < link.val := hlt'
        rw [hsub] at this
        omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨link, rfl, rfl⟩

section Native6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}

/-- The IPv6 MTU uses the last accepted link value, or the configured initial value. -/
def hostMtu6 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Nat :=
  if h.link_mtu6 = 0#u32 then h.config.mtu.val else h.link_mtu6.val

theorem host_mtu6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) :
    ∃ m, Host.mtu6 mem h = ok m ∧ m.val = hostMtu6 h := by
  by_cases hv : h.link_mtu6 = 0#u32
  · exact ⟨h.config.mtu, by simp [Host.mtu6, hv], by simp [hostMtu6, hv]⟩
  · exact ⟨UScalar.cast .Usize h.link_mtu6, by simp [Host.mtu6, hv],
      by simpa only [hostMtu6, hv, ↓reduceIte] using U32.cast_Usize_val_eq h.link_mtu6⟩

/-- The estimate `Host::too_big6` compares a report with: the PMTU of the entry
the destination picks among the first `path_mtu_entries.1` entries when it
holds at `t`, else the link MTU. -/
def est6 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s : Slice Pmtu6) (t : U64)
    (d : U128) : Nat :=
  if held6 (slot s.val (d.val % h.path_mtu_entries.2.val)) t h.config.path_mtu_expiry_ms.2 = true
  then (slot s.val (d.val % h.path_mtu_entries.2.val)).mtu.val else hostMtu6 h

/-- `Host::too_big6` at call time `t`: with no entries, or a report not below
the estimate (`est6`), nothing changes; otherwise the destination's entry
becomes the report at `t`, an IPv6 path MTU is learned, and nothing else
changes (RFC 8201 section 4, 5.2; Linux `__ip6_rt_update_pmtu`). -/
theorem too_big6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (d : U128) (mtu : U32)
    {s : Slice Pmtu6}
    (hs : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6 = ok s)
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (hcount : h.path_mtu_entries.2.val ≤ s.length) (hmtu : h.config.mtu.val < 2 ^ 32)
    {t : U64} (ht : fictionet_core.layer.call_time now = ok t) :
    ∃ h', Host.too_big6 mem h now d mtu = ok h' ∧
      (h.path_mtu_entries.2.val = 0 ∨ est6 h s t d ≤ mtu.val → h' = h) ∧
      (h.path_mtu_entries.2.val ≠ 0 → mtu.val < est6 h s t d →
        h' = { h with pmtu6 := h'.pmtu6, learned_pmtu := (h.learned_pmtu.1, true) } ∧
        ∃ s', mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h'.pmtu6 = ok s' ∧
          s'.val = s.val.set (d.val % h.path_mtu_entries.2.val) ⟨mtu, t⟩) := by
  obtain ⟨back, hmut, hwb⟩ := lawful_mut law hs
  obtain ⟨m, hm, hmv⟩ := host_mtu6_spec mem h
  have hlinkv : (UScalar.cast .U32 m).val = hostMtu6 h := by
    rw [UScalar.cast_val_eq, hmv, Nat.mod_eq_of_lt]
    unfold hostMtu6
    split
    · exact hmtu
    · exact h.link_mtu6.hBounds
  unfold Host.too_big6 est6
  simp only [ht, hm, lift, bind_ok]
  rcases hc : h.path_mtu_entries with ⟨n4, n⟩
  rcases hl : h.learned_pmtu with ⟨b4, b⟩
  rcases hx : h.config.path_mtu_expiry_ms with ⟨ex4, ex⟩
  rw [hc] at hcount
  simp only at hcount
  by_cases hn0 : n = 0#usize
  · have hn0v : n.val = 0 := by rw [hn0]; rfl
    refine ⟨h, by simp only [hn0, uncurry_apply_pair, ↓reduceIte], fun _ => rfl, fun hne => ?_⟩
    exact absurd (by simpa using hn0v) hne
  have hpos : 0 < n.val := by
    rcases Nat.eq_zero_or_pos n.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hn0
    · exact h0
  have hnc : (UScalar.cast .U128 n).val = n.val := usize_cast_u128 n
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.rem_spec d (y := UScalar.cast .U128 n)
    (by rw [hnc]; omega))
  have hi2N : i2.val = d.val % n.val := by rw [hi2v, hnc]
  have hlt : i2.val < s.length := by
    rw [hi2N]; exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hcount
  have hidx : (UScalar.cast .Usize i2).val = d.val % n.val := by
    rw [u128_cast_usize_of_lt s i2 hlt, hi2N]
  have hlt' : (UScalar.cast .Usize i2).val < s.length := by rw [hidx, ← hi2N]; exact hlt
  have hix : Slice.index_usize s (UScalar.cast .Usize i2) = ok (slot s.val (d.val % n.val)) := by
    rw [index_slot6 s _ hlt', hidx]
  obtain ⟨s2, hupd, hs2⟩ := ok_of_spec (Slice.update_spec s (UScalar.cast .Usize i2) ⟨mtu, t⟩ hlt')
  have hlen2 : s2.length = s.length := by rw [hs2]; simp
  have hwrite : ∃ s', mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref (back s2) = ok s' ∧
      s'.val = s.val.set (d.val % n.val) ⟨mtu, t⟩ :=
    ⟨s2, hwb s2 hlen2, by rw [hs2, Slice.set_val_eq, hidx]⟩
  simp only [uncurry_apply_pair, hn0, ↓reduceIte, hi2, hs, hix, holds6_eq, bind_ok]
  by_cases hb : held6 (slot s.val (d.val % n.val)) t ex = true
  · simp only [hb, ↓reduceIte]
    by_cases hge : mtu >= (slot s.val (d.val % n.val)).mtu
    · have hgeN : (slot s.val (d.val % n.val)).mtu.val ≤ mtu.val := hge
      refine ⟨h, by simp only [bind_ok, hge, ↓reduceIte], fun _ => rfl,
          fun _ hlt2 => absurd hlt2 (by omega)⟩
    · have hgeN : ¬ (slot s.val (d.val % n.val)).mtu.val ≤ mtu.val := hge
      refine ⟨{ h with pmtu6 := back s2, learned_pmtu := (b4, true) }, ?_, fun hk => ?_,
        fun _ _ => ⟨by rw [hc], hwrite⟩⟩
      · simp only [hge, ↓reduceIte, hmut, bind_ok, uncurry_apply_pair, hupd]
        rw [hc]
      · exfalso
        rcases hk with h0 | h1
        · omega
        · omega
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : mtu >= UScalar.cast .U32 m
    · have hgeN : (UScalar.cast .U32 m).val ≤ mtu.val := hge
      refine ⟨h, by simp only [bind_ok, hge, ↓reduceIte], fun _ => rfl,
          fun _ hlt2 => absurd hlt2 (by omega)⟩
    · have hgeN : ¬ (UScalar.cast .U32 m).val ≤ mtu.val := hge
      refine ⟨{ h with pmtu6 := back s2, learned_pmtu := (b4, true) }, ?_, fun hk => ?_,
        fun _ _ => ⟨by rw [hc], hwrite⟩⟩
      · simp only [hge, ↓reduceIte, hmut, bind_ok, uncurry_apply_pair, hupd]
        rw [hc]
      · exfalso
        rcases hk with h0 | h1
        · omega
        · omega

end Native6

end IpLayerPmtu
