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


theorem u64_sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U64.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U64.numBits
  scalar_tac

/-- A caller arena that is `SliceLawful`: `as_mut` shows what `as_ref` shows,
and a slice of the same length written back is what `as_ref` then shows. -/
theorem lawful_mut {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (law : Machines.Storage.SliceLawful r m) {x : X}
    {s : Slice T} (href : r.as_ref x = ok s) :
    ∃ back, m.as_mut x = ok (s, back) ∧
      ∀ s', s'.length = s.length → r.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, hr0, hm0, hwb⟩ := law x
  have : s0 = s := by
    have := hr0.symm.trans href
    simpa using this
  subst this
  exact ⟨back, hm0, hwb⟩

theorem ordU16_max_val (x y : U16) : (core.cmp.impls.OrdU16.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU16.max
  split
  · rename_i hlt
    have : y.val < x.val := hlt
    omega
  · rename_i hlt
    have : ¬ y.val < x.val := hlt
    omega

theorem min_forward_val : fictionet_proto_ip.ipv4.MIN_FORWARD_MTU.val = 68 := by
  unfold fictionet_proto_ip.ipv4.MIN_FORWARD_MTU; rfl

theorem v4_header_val : v4.HEADER.val = 20 := by
  unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl

theorem v6_header_val : v6.HEADER.val = 40 := by
  unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl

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
    simp only [hslot, hs, lift, hi, he, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
    by_cases hh : ((e.mtu != 0#u16 && decide (e.destination = dst)) && decide (h.now < e.expires)) = true
    · simp only [hh, hconv, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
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
    · simp only [hh, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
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
    refine ⟨h, by simp only [hn0, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false], fun _ => rfl, fun hk => absurd (Or.inl (by simpa using hn0v)) hk⟩
  have hpos : 0 < n.val := by
    rcases Nat.eq_zero_or_pos n.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hn0
    · exact h0
  simp only at hcount
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h hs (fun _ => by rw [hc]; exact ⟨hpos, hcount⟩) dst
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
    refine ⟨h, by simp only [hn0, hr, hcur, hgt, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false], fun _ => rfl,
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
        fun _ => ⟨by first | rfl | (rw [hc]) | (rw [hc]; rfl), hwrite⟩⟩
      · simp only [hn0, hr, hcur, hgt, heqc, hheld, hi, hmut, hupd, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
        first | rfl | (rw [hc]) | (rw [hc]; rfl)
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
            simp only [hn0, hr, hcur, hgt, heqc, hheld, hi, hs, he, hhalf, hbz, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
          · have hd : ¬ e.destination = dst := fun hd => hsame ⟨hz, hd⟩
            simp only [hn0, hr, hcur, hgt, heqc, hheld, hi, hs, he, hhalf, hd, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
        · have ht : h.now < core.num.U64.saturating_sub e.expires half := hsub.mpr hnow
          simp only [hn0, hr, hcur, hgt, heqc, hheld, hi, hs, he, hhalf, ht, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
      · simp only [hheld, ↓reduceIte] at hupd
        have hz : e.mtu ≠ 0#u16 := fun hz => hkeep (Or.inl (fun hh => hh.1 hz))
        have hd : e.destination = dst := Classical.byContradiction fun hd =>
          hkeep (Or.inl (fun hh => hd hh.2))
        have ht : ¬ h.now < core.num.U64.saturating_sub e.expires half := fun ht =>
          hkeep (Or.inr (hsub.mp ht))
        have hbz : (e.mtu != 0#u16) = true := by simp [hz]
        refine ⟨{ h with learned_pmtu := (true, b6), pmtu4 := back s2 }, ?_, fun hk => ?_,
          fun _ => ⟨by first | rfl | (rw [hc]) | (rw [hc]; rfl), hwrite⟩⟩
        · simp only [hn0, hr, hcur, hgt, heqc, hheld, hi, hs, he, hhalf, hbz, hd, ht, hmut, hupd, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
          first | rfl | (rw [hc]) | (rw [hc]; rfl)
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
      fun _ => ⟨by first | rfl | (rw [hc]) | (rw [hc]; rfl), hwrite⟩⟩
    · by_cases hheld : mtu < floorU4 h
      · simp only [hheld, ↓reduceIte] at hupd
        simp only [hn0, hr, hcur, hgt, hne, hheld, hi, hmut, hupd, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
        first | rfl | (rw [hc]) | (rw [hc]; rfl)
      · simp only [hheld, ↓reduceIte] at hupd
        simp only [hn0, hr, hcur, hgt, hne, hheld, hi, hmut, hupd, uncurry_apply_pair, bind_ok, ↓reduceIte, decide_true, decide_false, decide_not, not_true_eq_false, not_false_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, gt_iff_lt, lt_self_iff_false]
        first | rfl | (rw [hc]) | (rw [hc]; rfl)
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

theorem getD_set_self' {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (x d : α) :
    (l.set i x).getD i d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hi)]
  rfl

theorem getD_set_ne' {α : Type} (l : List α) {i j : Nat} (hij : i ≠ j) (x d : α) :
    (l.set i x).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

theorem getD_mem_or {α : Type} (l : List α) (j : Nat) (d : α) : l.getD j d ∈ l ∨ l.getD j d = d := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj]
    exact Or.inl (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega)]
    exact Or.inr rfl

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
  · rw [if_pos hh, if_pos hh]
    have hz : (pathSlot4 s 61 dst).mtu ≠ 0#u16 := by
      intro hz
      simp [holds4, hz] at hh
    have := hfloor hz
    omega
  · rw [if_neg hh, if_neg hh]
    omega

/-- Lowering an IPv4 path MTU (`Host::lower_pmtu4`), read on the cache of
61 entries (`ipv4CacheOf`): a report whose MTU, raised to the floor, is below
the path's current MTU replaces the destination's slot (`Pmtu4Cache.lower`);
one above it changes nothing. Occupied entries stay at or above 68. -/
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
        ∀ row ∈ s'.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) := by
  obtain ⟨h', hrun, hkeep, hwrite⟩ :=
    lower_pmtu4_spec mem h hs law (by omega) (by omega) dst mtu
  have hlim := limit_payload4 h s hn link hpayload dst hfloor
  have hfl : 68 ≤ (floorU4 h).val := by rw [floorU4_val]; omega
  by_cases hk : lowerKeeps4 h s dst mtu
  · have h'h := hkeep hk
    subst h'h
    refine ⟨h', s, hrun, hs, fun hlt => ?_, fun _ => ⟨rfl, rfl⟩, id⟩
    exfalso
    unfold lowerKeeps4 at hk
    rcases hk with h0 | h1 | ⟨h2, _⟩ <;> omega
  · obtain ⟨hh', s', hs', hsv⟩ := hwrite hk
    have hlearned : h'.learned_pmtu.1 = true := by rw [hh']
    have hnow : h'.now = h.now := by rw [hh']
    have hrowm : (rowOf4 h dst mtu).mtu.val = max mtu.val (floorU4 h).val := rowOf4_mtu h dst mtu
    have hslotv : dst.val % h.path_mtu_entries.1.val < s.val.length := by
      rw [hn]; have := Nat.mod_lt dst.val (show 0 < 61 by decide); simp only [Slice.length] at hlen; omega
    refine ⟨h', s', hrun, hs', fun hlt => ?_, fun hgt => ?_, fun old row inside occupied => ?_⟩
    · funext j
      unfold Whole.Pmtu4Cache.lower
      rw [if_pos hlt]
      by_cases hj : j = Whole.Pmtu4Cache.slot dst.bv
      · rw [if_pos hj]
        have hjv : j.val = dst.val % h.path_mtu_entries.1.val := by rw [hj, hn]; rfl
        unfold ipv4CacheOf
        simp only [hsv, hjv, getD_set_self' _ hslotv]
        have hz : (rowOf4 h dst mtu).mtu ≠ 0#u16 := by
          intro hz
          have := congrArg UScalar.val hz
          rw [hrowm] at this
          simp at this
          omega
        have ht : h'.now < (rowOf4 h dst mtu).expires := by rw [hnow]; exact hfresh
        rw [if_pos ⟨hlearned, hz, ht⟩, hrowm]
        rfl
      · rw [if_neg hj]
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
    rw [if_neg (fun hh => past ((hin index).mp hh))]
  intro fuel
  induction fuel with
  | zero =>
    intro index remain
    refine ⟨fictionet_proto_ip.ipv4.MIN_FORWARD_MTU, hend index (by omega), ?_, by rw [min_forward_val]⟩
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
        rw [if_pos ((hin index).mpr below), hp, bind_ok]
      by_cases take : p < corrected
      · refine ⟨p, by rw [hstep, if_pos take], ?_, ?_⟩
        · have lt : p.val < corrected.val := take
          simp [drop, lt]
        · rw [hval]
          exact floor _ (List.getElem_mem hidx)
      · obtain ⟨next, hn, hnv⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hnext : next.val = index.val + 1 := hnv
        obtain ⟨mtu, run, value, bound⟩ := ih next (by omega)
        refine ⟨mtu, ?_, ?_, bound⟩
        · rw [hstep, if_neg take, hn, bind_ok, run]
        · have nlt : ¬ p.val < corrected.val := take
          simpa [drop, List.find?_cons, nlt, hnext] using value
    · refine ⟨fictionet_proto_ip.ipv4.MIN_FORWARD_MTU, hend index below, ?_, by rw [min_forward_val]⟩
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

/-! ## IPv6: `pmtu6_slot`, `path_payload6` and `Host::too_big6` -/

theorem usize_bits_le : UScalarTy.Usize.numBits ≤ 64 := by
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]

theorem usize_cast_u128 (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le x.hBounds
    (Nat.pow_le_pow_right (by decide) (le_trans usize_bits_le (by decide)))

/-- The index a remainder below a slice's length casts to. -/
theorem u128_cast_usize_of_lt {α : Type} (t : Slice α) (x : U128) (hx : x.val < t.length) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := t.length_ineq
  scalar_tac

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
      refine ⟨h, by (first | simp only [hge, ↓reduceIte] | rw [if_pos hge] | skip), fun _ => rfl, fun _ hlt2 => absurd hlt2 (by omega)⟩
    · have hgeN : ¬ (slot s.val (d.val % n.val)).mtu.val ≤ mtu.val := hge
      refine ⟨{ h with pmtu6 := back s2, learned_pmtu := (b4, true) }, ?_, fun hk => ?_,
        fun _ _ => ⟨by first | rfl | (rw [hc]) | (rw [hc]; rfl), hwrite⟩⟩
      · simp only [hge, ↓reduceIte, hmut, bind_ok, uncurry_apply_pair, hupd]
        first | rfl | (rw [hc]) | (rw [hc]; rfl)
      · exfalso
        rcases hk with h0 | h1
        · first | omega | (simp at h0; omega)
        · omega
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : mtu >= UScalar.cast .U32 m
    · have hgeN : (UScalar.cast .U32 m).val ≤ mtu.val := hge
      refine ⟨h, by (first | simp only [hge, ↓reduceIte] | rw [if_pos hge] | skip), fun _ => rfl, fun _ hlt2 => absurd hlt2 (by omega)⟩
    · have hgeN : ¬ (UScalar.cast .U32 m).val ≤ mtu.val := hge
      refine ⟨{ h with pmtu6 := back s2, learned_pmtu := (b4, true) }, ?_, fun hk => ?_,
        fun _ _ => ⟨by first | rfl | (rw [hc]) | (rw [hc]; rfl), hwrite⟩⟩
      · simp only [hge, ↓reduceIte, hmut, bind_ok, uncurry_apply_pair, hupd]
        first | rfl | (rw [hc]) | (rw [hc]; rfl)
      · exfalso
        rcases hk with h0 | h1
        · first | omega | (simp at h0; omega)
        · omega

end Native6
end IpLayerPmtu
