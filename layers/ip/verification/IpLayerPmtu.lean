import IpLayerWire
import RfcFormIpReading

/-! # The IPv6 Path MTU entries (RFC 8201) in `rfc/ip`'s terms

`layers/ip` keeps 61 IPv6 Path MTU entries (`Host.pmtu6`); the path to a
destination is the entry `destination % 61` picks (`pmtu6_slot`). The reading
(`RfcFormIpReading.ipPmtuPath6`) takes that entry as the local representation
of the path (RFC 8201 5.2), the key `slotKey i`. This file:

* reads the entries as `rfc/ip`'s PMTU records (`pmtuPaths`) and finds each
  slot's record (`pathOf_slot`, `pathOf_unslotted`);
* gives the estimate of every IPv6 path from the entry its destination picks
  (`estimate_entry`) and bounds it (`PmtuShape`, `estimate_bounds`);
* specifies `pmtu6_slot`, `path_payload6` and `Host.too_big6` and proves that
  `Host.too_big6` makes exactly the change `TooBigReceived6` allows
  (`too_big6_received`). -/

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

theorem u32_sat_sub_val (a b : U32) :
    (core.num.U32.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U32.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U32.numBits
  scalar_tac

/-- The cache entry selected by the IPv4 destination. -/
def pathSlot4 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) : PathMtu4 :=
  h.pmtu4.val[dst.val % 61]'(by simpa using Nat.mod_lt dst.val (by decide : 0 < 61))

/-- Read the native array as a cache of occupied, destination-tagged slots. -/
def ipv4CacheOf (slots : Std.Array PathMtu4 61#usize) : Whole.Pmtu4Cache :=
  fun i =>
    let row := slots.val[i.val]'(by simp)
    if row.mtu = 0#u16 then none else some (row.destination.bv, row.mtu.val)

theorem ipv4CacheOf_limit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (link : Nat) (dst : U32) :
    (ipv4CacheOf h.pmtu4).limit link dst.bv =
      if (pathSlot4 h dst).mtu ≠ 0#u16 ∧ (pathSlot4 h dst).destination = dst then
        min link (pathSlot4 h dst).mtu.val else link := by
  unfold Whole.Pmtu4Cache.limit ipv4CacheOf Whole.Pmtu4Cache.slot
  change (match (if (pathSlot4 h dst).mtu = 0#u16 then none
      else some ((pathSlot4 h dst).destination.bv, (pathSlot4 h dst).mtu.val)) with
    | some (tag, mtu) => if tag = dst.bv then min link mtu else link
    | none => link) = _
  have htag : (pathSlot4 h dst).destination.bv = dst.bv ↔
      (pathSlot4 h dst).destination = dst :=
    ⟨fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h), fun h => congrArg UScalar.bv h⟩
  by_cases hz : (pathSlot4 h dst).mtu = 0#u16 <;> simp [hz, htag]

private theorem pmtu4_slot_spec (dst : U32) :
    ∃ i : Usize, UScalar.cast .Usize dst % PMTU4_SLOTS = ok i ∧ i.val = dst.val % 61 := by
  have hw : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hd : (UScalar.cast .Usize dst).val = dst.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact (by simpa [UScalarTy.numBits] using dst.hmax : dst.val < 2 ^ 32).trans_le
      (Nat.pow_le_pow_right (by decide) hw)
  have h61 : PMTU4_SLOTS = 61#usize := by simp [PMTU4_SLOTS]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.rem_spec (UScalar.cast .Usize dst) (y := PMTU4_SLOTS)
    (by rw [h61]; decide))
  exact ⟨i, hi, by simpa [hd, h61] using hiv⟩

/-- The send payload limit at a destination, using the matching learned MTU when present. -/
theorem payload_max4_native {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) :
    ∃ r, Host.payload_max4 mem h dst = ok r ∧
      r.val = if (pathSlot4 h dst).mtu ≠ 0#u16 ∧ (pathSlot4 h dst).destination = dst
        then min h.payload_max.1.val ((pathSlot4 h dst).mtu.val - 20) else h.payload_max.1.val := by
  obtain ⟨i, hi, hi'⟩ := pmtu4_slot_spec dst
  obtain ⟨e, he, hev⟩ := ok_of_spec (Array.index_usize_spec h.pmtu4 i
    (by rw [hi']; simpa [Array.length] using Nat.mod_lt dst.val (by decide : 0 < 61)))
  have hslot : e = pathSlot4 h dst := by
    rw [hev]
    unfold pathSlot4
    congr
  unfold Host.payload_max4
  rw [lift, bind_ok, hi, bind_ok, he, bind_ok, ← hslot]
  rcases hpl : h.payload_max with ⟨link, other⟩
  by_cases hh : e.mtu ≠ 0#u16 ∧ e.destination = dst
  · simp [hh, lift]
    let payload := core.num.U32.saturating_sub (UScalar.cast .U32 e.mtu) (UScalar.cast .U32 v4.HEADER)
    have hval : payload.val = e.mtu.val - 20 := by
      unfold payload
      rw [u32_sat_sub_val, UScalar.cast_val_eq, UScalar.cast_val_eq]
      have h1 : e.mtu.val < 2 ^ UScalarTy.U32.numBits := by
        have := e.mtu.hmax
        scalar_tac
      have h2 : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      rw [Nat.mod_eq_of_lt h1, h2]
      rfl
    change ∃ r, (if payload < link then ok payload else ok link) = ok r ∧
      r.val = min link.val (e.mtu.val - 20)
    by_cases hb : payload < link
    · exact ⟨payload, by simp [hb], by rw [← hval, min_eq_right (Nat.le_of_lt hb)]⟩
    · exact ⟨link, by simp [hb], by rw [← hval, min_eq_left (Nat.le_of_not_gt hb)]⟩
  · push Not at hh
    by_cases hm : e.mtu = 0#u16
    · simp [hm]
    · simp [hm, hh hm]

/-- Reducing an IPv4 path MTU changes exactly the tagged slot selected by the
destination. The 68-byte floor is checked by the report reader. -/
theorem lower_pmtu4_observed {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (mtu : U16) (link : Nat)
    (hlink : 68 ≤ link) (hwidth : link ≤ 65535)
    (hpayload : h.payload_max.1.val = link - 20) (hmtu : 68 ≤ mtu.val)
    (hfloor : (pathSlot4 h dst).mtu ≠ 0#u16 → 68 ≤ (pathSlot4 h dst).mtu.val) :
    ∃ p : Std.Array PathMtu4 61#usize,
      Host.lower_pmtu4 mem h dst mtu = ok { h with pmtu4 := p } ∧
      ipv4CacheOf p = (ipv4CacheOf h.pmtu4).lower link dst.bv mtu.val ∧
      ((∀ row ∈ h.pmtu4.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) →
        ∀ row ∈ p.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) := by
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h dst
  have hlimit : r.val + 20 = (ipv4CacheOf h.pmtu4).limit link dst.bv := by
    rw [ipv4CacheOf_limit, hrv, hpayload]
    split
    · rename_i hh
      have := hfloor hh.1
      omega
    · omega
  have hrbound : r.val ≤ link - 20 := by
    rw [hrv, hpayload]
    split
    · exact min_le_left _ _
    · exact Nat.le_refl _
  have h20 : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hwidth32 : 65535 < 2 ^ UScalarTy.U32.numBits := by decide
  have hcast : (UScalar.cast .U32 v4.HEADER).val = 20 := by
    rw [UScalar.cast_val_eq, h20, Nat.mod_eq_of_lt (by omega)]
  have hmtuCast : (UScalar.cast .U32 mtu).val = mtu.val := by
    have := mtu.hmax
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨threshold, hthreshold, htval⟩ :=
    ok_of_spec (UScalar.add_spec (x := r) (y := UScalar.cast .U32 v4.HEADER) (by scalar_tac))
  have htotal : threshold.val = (ipv4CacheOf h.pmtu4).limit link dst.bv := by
    rw [htval, hcast, hlimit]
  have hcmp : (UScalar.cast .U32 mtu < threshold) ↔
      mtu.val < (ipv4CacheOf h.pmtu4).limit link dst.bv := by
    change (UScalar.cast .U32 mtu).val < threshold.val ↔ _
    rw [hmtuCast, htotal]
  unfold Host.lower_pmtu4 Whole.Pmtu4Cache.lower
  simp only [lift, bind_ok]
  have hconvert : core.convert.num.FromU32U16.from mtu = UScalar.cast .U32 mtu := rfl
  rw [hconvert, hr, bind_ok, hthreshold, bind_ok]
  by_cases hh : mtu.val < (ipv4CacheOf h.pmtu4).limit link dst.bv
  · obtain ⟨i, hi, hiv⟩ := pmtu4_slot_spec dst
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (Array.update_spec h.pmtu4 i ⟨dst, mtu⟩
      (by rw [hiv]; simpa [Array.length] using Nat.mod_lt dst.val (by decide : 0 < 61)))
    refine ⟨p, by simp [hcmp.mpr hh, hi, hp], ?_, ?_⟩
    · simp only [hh, ↓reduceIte]
      funext j
      have hi' : i.val = (Whole.Pmtu4Cache.slot dst.bv).val := hiv
      by_cases he : j = Whole.Pmtu4Cache.slot dst.bv
      · have hj : j.val = i.val := by rw [he, hi']
        have hm : mtu ≠ 0#u16 := fun e => by rw [e] at hmtu; contradiction
        simp only [ipv4CacheOf, hpv, Array.set_val_eq, hj, List.getElem_set_self]
        rw [ite_eq_right hm, ite_eq_left he]
      · have hj : i.val ≠ j.val := fun e => he (Fin.ext (e.symm.trans hi'))
        simp [ipv4CacheOf, hpv, Array.set_val_eq, he, List.getElem_set_ne hj]
    · intro old row inside occupied
      rw [hpv, Array.set_val_eq] at inside
      rcases List.mem_or_eq_of_mem_set inside with previous | rfl
      · exact old row previous occupied
      · exact hmtu
  · have hn : ¬ UScalar.cast .U32 mtu < threshold := fun e => hh (hcmp.mp e)
    exact ⟨h.pmtu4, by rw [ite_eq_right hn], by rw [ite_eq_right hh], id⟩

private theorem fragmentation_needed_plateau_from {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (corrected : U16)
    (plateaus : Std.Array U16 9#usize) (floor : ∀ x ∈ plateaus.val, 68 ≤ (x : U16).val) :
    ∀ (fuel : Nat) (index : Usize), 9 - index.val ≤ fuel →
      ∃ mtu : U16,
        v4.fragmentation_needed_loop mem h dst corrected plateaus index =
          Host.lower_pmtu4 mem h dst mtu ∧
        mtu.val = ((plateaus.val.drop index.val |>.map UScalar.val).find?
          (fun p => p < corrected.val)).getD 68 ∧ 68 ≤ mtu.val := by
  have hlen : plateaus.val.length = 9 := by simp
  intro fuel
  induction fuel with
  | zero =>
    intro index remain
    have past : ¬ index < 9#usize := by
      change ¬ index.val < 9
      omega
    refine ⟨68#u16, ?_, ?_, by decide⟩
    · unfold v4.fragmentation_needed_loop
      simp [lift, show ¬ index.val < 9 from past]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ fuel ih =>
    intro index remain
    by_cases live : index < 9#usize
    · have below : index.val < 9 := live
      obtain ⟨p, hp, hval⟩ := ok_of_spec (Array.index_usize_spec plateaus index
        (by simpa [Array.length] using below))
      have hidx : index.val < plateaus.val.length := by omega
      have drop : plateaus.val.drop index.val = p :: plateaus.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons hidx, hval]
      by_cases take : p < corrected
      · refine ⟨p, ?_, ?_, ?_⟩
        · unfold v4.fragmentation_needed_loop
          simp [lift, below, hp, show p.val < corrected.val from take]
        · have lt : p.val < corrected.val := take
          simp [drop, lt]
        · rw [hval]
          exact floor _ (List.getElem_mem hidx)
      · obtain ⟨next, hn, hnv⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hnext : next.val = index.val + 1 := hnv
        obtain ⟨mtu, run, value, bound⟩ := ih next (by omega)
        refine ⟨mtu, ?_, ?_, bound⟩
        · unfold v4.fragmentation_needed_loop
          simp [lift, below, hp, show ¬ p.val < corrected.val from take, hn, run]
        · have nlt : ¬ p.val < corrected.val := take
          simpa [drop, List.find?_cons, nlt, hnext] using value
    · refine ⟨68#u16, ?_, ?_, by decide⟩
      · unfold v4.fragmentation_needed_loop
        simp [lift, show ¬ index.val < 9 from live]
      · have nlt : ¬ index.val < 9 := live
        rw [List.drop_eq_nil_of_le (by omega)]
        rfl

/-- Search the configured legacy MTU plateaus down to the IPv4 minimum. -/
theorem fragmentation_needed_plateau {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (dst : U32) (corrected : U16) :
    ∃ mtu : U16,
      v4.fragmentation_needed_loop mem h dst corrected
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
    fragmentation_needed_plateau_from mem h dst corrected plateaus floor 9 0#usize (by decide)
  exact ⟨mtu, run, by simpa only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hvalues] using value, bound⟩

/-- The IPv4 receive limit is based on the link, and the send limit uses the
cache entry for the remote address when the entry matches. -/
theorem max_sizes4_native {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (query : U32 × U32 × U8)
    (hlo : 576 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧ ans.1.val = s.host.config.mtu.val - 20 ∧
      ans.2.val =
        if (pathSlot4 s.host query.2.1).mtu ≠ 0#u16 ∧
            (pathSlot4 s.host query.2.1).destination = query.2.1 then
          min (s.host.config.mtu.val - 20) ((pathSlot4 s.host query.2.1).mtu.val - 20)
        else s.host.config.mtu.val - 20 := by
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
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem s.host query.2.1
  rcases query with ⟨src, dst, tos⟩
  dsimp only at hr hrv
  change (do
    let payload ← Host.payload_max4 mem s.host dst
    ok (UScalar.cast .U32 diff, payload)) ⦃ _ ⦄
  rw [hr, bind_ok, WP.spec_ok]
  refine ⟨?_, by rw [hrv, hpayload]⟩
  have diffVal : diff.val = em.val - 20 := hdiff.1
  have hlt : s.host.config.mtu.val - 20 < 2 ^ UScalarTy.U32.numBits := by
    have : 65535 < 2 ^ UScalarTy.U32.numBits := by decide
    omega
  rw [UScalar.cast_val_eq, diffVal, hemv, Nat.mod_eq_of_lt hlt]

/-- The native query answers the IPv4 maximum-size rule under the cache
reading. The caller establishes the floor of each occupied slot. -/
theorem max_sizes4_observed {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (query : U32 × U32 × U8)
    (cfg : HostConfig) (paths : HostPaths)
    (hlo : 576 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (hrcv : cfg.emtu4 = s.host.config.mtu.val)
    (hsnd : paths.sendLimit cfg
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
      s.host.config.mtu.val)
    (hfloor : (pathSlot4 s.host query.2.1).mtu ≠ 0#u16 →
      68 ≤ (pathSlot4 s.host query.2.1).mtu.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.MaxSizesWithPmtu4 cfg paths (ipv4CacheOf s.host.pmtu4)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ ans.1.val ans.2.val := by
  obtain ⟨ans, hquery, hr, hs⟩ := max_sizes4_native mem s now query hlo hhi hpayload
  refine ⟨ans, hquery, rfl, ?_, ?_⟩
  · change ans.1.val + 20 = cfg.emtu4
    omega
  · change ans.2.val + 20 =
      (ipv4CacheOf s.host.pmtu4).limit (paths.sendLimit cfg
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩)
        (addr4 (natBytes 4 query.2.1.val))
    rw [hsnd, addr4_natBytes, ipv4CacheOf_limit, hs]
    split
    · rename_i h
      have := hfloor h.1
      omega
    · omega

theorem pmtu6_slot_spec (d : U128) :
    ∃ s : Usize, pmtu6_slot d = ok s ∧ s.val = d.val % 61 := by
  unfold pmtu6_slot
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.rem_spec d (y := 61#u128) (by decide))
  refine ⟨UScalar.cast .Usize i, by rw [hi, bind_ok], ?_⟩
  have h61 : (61#u128 : U128).val = 61 := rfl
  rw [UScalar.cast_val_eq, hiv, h61]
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

/-- `path_payload6`: the link's longest payload, or the entry's PMTU less the
40-octet header when that is less. -/
theorem path_payload6_spec (t : Std.Array Pmtu6 61#usize) (link : U32) (d : U128) :
    ∃ r : U32, path_payload6 t link d = ok r ∧
      r.val = (if (slot t.val (d.val % 61)).mtu.val = 0 then link.val
        else min ((slot t.val (d.val % 61)).mtu.val - 40) link.val) := by
  obtain ⟨s, hs, hsv⟩ := pmtu6_slot_spec d
  have hslt : s.val < 61 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  unfold path_payload6
  rw [hs, bind_ok, index_slot t s hslt, bind_ok, ← hsv]
  set e := slot t.val s.val
  by_cases h0 : e.mtu = 0#u32
  · have : e.mtu.val = 0 := by rw [h0]; rfl
    simp [h0]
  · have hne : e.mtu.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    simp only [h0, ↓reduceIte, lift, bind_ok, hne]
    have hsub : (core.num.U32.saturating_sub e.mtu 40#u32).val = e.mtu.val - 40 :=
      u32_sat_sub_val e.mtu 40#u32
    by_cases hlt : core.num.U32.saturating_sub e.mtu 40#u32 < link
    · refine ⟨core.num.U32.saturating_sub e.mtu 40#u32, by simp [hlt], ?_⟩
      have : (core.num.U32.saturating_sub e.mtu 40#u32).val < link.val := hlt
      rw [hsub] at this ⊢; simp; omega
    · refine ⟨link, by simp [hlt], ?_⟩
      have : ¬ (core.num.U32.saturating_sub e.mtu 40#u32).val < link.val := hlt
      rw [hsub] at this; simp; omega

/-- The IPv6 MTU uses the last accepted link value, or the configured initial value. -/
def hostMtu6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Nat :=
  if h.link_mtu6 = 0#u32 then h.config.mtu.val else h.link_mtu6.val

theorem host_mtu6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) :
    ∃ m, Host.mtu6 mem h = ok m ∧ m.val = hostMtu6 h := by
  by_cases hv : h.link_mtu6 = 0#u32
  · exact ⟨h.config.mtu, by simp [Host.mtu6, hv], by simp [hostMtu6, hv]⟩
  · exact ⟨UScalar.cast .Usize h.link_mtu6, by simp [Host.mtu6, hv],
      by simpa only [hostMtu6, hv, ↓reduceIte] using U32.cast_Usize_val_eq h.link_mtu6⟩

/-- `Host.too_big6`: the entry of the destination's slot becomes the least of
the reported MTU and its estimate (the entry, or the link MTU while nothing is
learned), at time `now`; nothing else changes. -/
theorem too_big6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (d : U128) (mtu : U32)
    (hmtu : h.config.mtu.val < 2 ^ 32) :
    ∃ (p : Std.Array Pmtu6 61#usize) (a : U32),
      Host.too_big6 mem h now d mtu = ok { h with pmtu6 := p } ∧
      p.val = h.pmtu6.val.set (d.val % 61) ⟨a, now⟩ ∧
      a.val = min mtu.val (if (slot h.pmtu6.val (d.val % 61)).mtu.val = 0 then
        (if h.link_mtu6 = 0#u32 then h.config.mtu.val else h.link_mtu6.val)
        else (slot h.pmtu6.val (d.val % 61)).mtu.val) := by
  let linkMtu : Usize := if h.link_mtu6 = 0#u32 then h.config.mtu else UScalar.cast .Usize h.link_mtu6
  have hlink : Host.mtu6 mem h = ok linkMtu := by
    unfold Host.mtu6 linkMtu
    split <;> rfl
  have hlinkVal : linkMtu.val = if h.link_mtu6 = 0#u32 then h.config.mtu.val else h.link_mtu6.val := by
    by_cases noLink : h.link_mtu6 = 0#u32
    · simp [linkMtu, noLink]
    · simp only [linkMtu, noLink, ↓reduceIte, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have bound : h.link_mtu6.val < 2 ^ 32 := h.link_mtu6.hBounds
      change h.link_mtu6.val < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have hlinkBound : linkMtu.val < 2 ^ 32 := by
    rw [hlinkVal]
    split
    · exact hmtu
    · exact h.link_mtu6.hBounds
  obtain ⟨s, hs, hsv⟩ := pmtu6_slot_spec d
  have hslt : s.val < 61 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  set e := slot h.pmtu6.val s.val with he
  let est : U32 := if e.mtu = 0#u32 then UScalar.cast .U32 linkMtu else e.mtu
  have hest : est.val = (if e.mtu.val = 0 then linkMtu.val else e.mtu.val) := by
    by_cases h0 : e.mtu = 0#u32
    · have : e.mtu.val = 0 := by rw [h0]; rfl
      simp only [est, h0, ↓reduceIte, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa using hlinkBound)
    · have hne : e.mtu.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
      simp [est, h0, hne]
  let a : U32 := if mtu < est then mtu else est
  have ha : a.val = min mtu.val est.val := by
    by_cases hlt : mtu < est
    · have : mtu.val < est.val := hlt
      simp only [a, hlt, ↓reduceIte]; omega
    · have : ¬ mtu.val < est.val := hlt
      simp only [a, hlt, ↓reduceIte]; omega
  have hlen : s.val < h.pmtu6.length := by
    have := h.pmtu6.property; simp [Array.length] at *; omega
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (Array.update_spec h.pmtu6 s ⟨a, now⟩ hlen)
  refine ⟨p, a, ?_, by rw [hpv, Array.set_val_eq, ← hsv], by rw [ha, hest, hlinkVal, ← hsv]⟩
  have hest_ok : (if e.mtu = 0#u32 then ok (UScalar.cast .U32 linkMtu) else ok e.mtu)
      = (ok est : Result U32) := by by_cases h0 : e.mtu = 0#u32 <;> simp [est, h0]
  have ha_ok : (if mtu < est then ok mtu else ok est) = (ok a : Result U32) := by
    by_cases hlt : mtu < est <;> simp [a, hlt]
  unfold Host.too_big6
  simp only [lift, bind_ok]
  rw [hlink, bind_ok, hs, bind_ok, index_slot h.pmtu6 s hslt, bind_ok, ← he, hest_ok, bind_ok, ha_ok, bind_ok,
    hp, bind_ok]

end IpLayerPmtu
