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
theorem estimate_bounds (cfg : HostConfig) (mtu : Nat) (hmtu : cfg.mtu6 = mtu) {st : HostPaths}
    (hp : PmtuShape mtu st.paths) {k : PathKey} (hk : k.ipv6 = true) :
    min mtu 1280 ≤ st.estimate cfg k ∧ st.estimate cfg k ≤ mtu := by
  unfold HostPaths.estimate
  cases h : st.pmtuOf cfg k with
  | none => simp [firstHopMtu, hk, hmtu]
  | some e =>
    have hm : e ∈ st.paths := by
      unfold HostPaths.pmtuOf HostPaths.pathOf at h
      exact List.mem_of_find?_eq_some h
    obtain ⟨-, lo, hi, -⟩ := hp e hm
    exact ⟨lo, hi⟩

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
  set s := slotOf k.destination with hs
  have hslt : s < 61 := slotOf_lt _
  set E := (if (slot t s).mtu.val = 0 then mtuL else (slot t s).mtu.val) with hE
  have hEbounds : min mtuL 1280 ≤ E ∧ E ≤ mtuL := by
    rw [hE]; split
    · omega
    · rename_i hne
      exact ok _ (slot_mem (by omega)) hne
  have hest : st.estimate cfg k = E := by
    rw [(estimate_entry cfg hcfg hdisc ht hst hk).1, hmtu6]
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

/-! ## `pmtu6_slot`, `path_payload6` and `Host.too_big6` -/

theorem u32_sat_sub_val (a b : U32) :
    (core.num.U32.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U32.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U32.numBits
  scalar_tac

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

/-- The IPv6 link MTU `Host.mtu6` gives: the one the link last handed up, or
`config.mtu` while it handed up none. -/
def linkMtu6 {M A4 A6 R4 R6 Sl Re Ms Mb : Type} (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Nat :=
  if h.link_mtu6.val = 0 then h.config.mtu.val else h.link_mtu6.val

theorem mtu6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) :
    ∃ m : Usize, Host.mtu6 mem h = ok m ∧ m.val = linkMtu6 h := by
  unfold Host.mtu6 linkMtu6
  by_cases h0 : h.link_mtu6 = 0#u32
  · simp [h0]
  · have hne : h.link_mtu6.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq (by simpa using hv))
    refine ⟨UScalar.cast .Usize h.link_mtu6, by simp [h0], ?_⟩
    simp only [hne, ↓reduceIte, UScalar.cast_val_eq]
    have := h.link_mtu6.hBounds
    have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases Usize.bounds_eq with h32 | h64 <;> simp [UScalarTy.numBits] <;>
        rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at *; omega)

/-- `Host.too_big6`: the entry of the destination's slot becomes the least of
the reported MTU and its estimate (the entry, or the IPv6 link MTU `Host.mtu6`
while nothing is learned), at time `now`; nothing else changes. -/
theorem too_big6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (d : U128) (mtu : U32)
    (hmtu : h.config.mtu.val < 2 ^ 32) :
    ∃ (p : Std.Array Pmtu6 61#usize) (a : U32),
      Host.too_big6 mem h now d mtu = ok { h with pmtu6 := p } ∧
      p.val = h.pmtu6.val.set (d.val % 61) ⟨a, now⟩ ∧
      a.val = min mtu.val (if (slot h.pmtu6.val (d.val % 61)).mtu.val = 0 then linkMtu6 h
        else (slot h.pmtu6.val (d.val % 61)).mtu.val) := by
  obtain ⟨m, hm, hmv⟩ := mtu6_spec mem h
  have hm32 : m.val < 2 ^ 32 := by
    rw [hmv]; unfold linkMtu6; split
    · exact hmtu
    · have := h.link_mtu6.hBounds; simpa [UScalarTy.numBits] using this
  obtain ⟨s, hs, hsv⟩ := pmtu6_slot_spec d
  have hslt : s.val < 61 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  set e := slot h.pmtu6.val s.val with he
  let est : U32 := if e.mtu = 0#u32 then UScalar.cast .U32 m else e.mtu
  have hest : est.val = (if e.mtu.val = 0 then linkMtu6 h else e.mtu.val) := by
    by_cases h0 : e.mtu = 0#u32
    · have : e.mtu.val = 0 := by rw [h0]; rfl
      simp only [est, h0, ↓reduceIte, UScalar.cast_val_eq]
      rw [← hmv]; exact Nat.mod_eq_of_lt (by simpa using hm32)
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
  refine ⟨p, a, ?_, by rw [hpv, Array.set_val_eq, ← hsv], by rw [ha, hest, ← hsv]⟩
  have hest_ok : (if e.mtu = 0#u32 then ok (UScalar.cast .U32 m) else ok e.mtu)
      = (ok est : Result U32) := by by_cases h0 : e.mtu = 0#u32 <;> simp [est, h0]
  have ha_ok : (if mtu < est then ok mtu else ok est) = (ok a : Result U32) := by
    by_cases hlt : mtu < est <;> simp [a, hlt]
  unfold Host.too_big6
  rw [hm, bind_ok]
  simp only [lift, bind_ok]
  rw [hs, bind_ok, index_slot h.pmtu6 s hslt, bind_ok, ← he, hest_ok, bind_ok, ha_ok, bind_ok,
    hp, bind_ok]

end IpLayerPmtu
