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
