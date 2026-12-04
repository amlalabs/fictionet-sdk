import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Options
import LinkLayer.Lemmas.StationSend

/-! # Link layer receive: Ethernet framing, `ndwire.envelope`, and `ndwire.read`

Exact correspondence between the translated receive paths in `layers/link` and
`rfc/link`:

1. Ethernet receive (`Link::arrive`, `Link::tagged`, `Link::client`) against
   `Link.Eth.decodeFor .envelope false`, `Link.Eth.HandsUp`, and
   `Link.Arp.ofFrame` — including runts (`< 60`), C-tags (`0x8100`, VID
   `0xFFF`), LLC frames, and MAC recognition.
2. `ndwire::envelope` against `Link.Calls.CarriesNd` (`ExtensionChain {} false`
   bijection).
3. `ndwire::read` against `Link.Nd.Receives`, reusing `LinkRfc.nd_receive_rfc`.

This file: `byteAt_map`, `be16At_map`, `mac_toList`, `broadcast_toList`, `map_ofWire_inj`, `mac_eq_iff`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerReceive

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

/-! ## Ethernet octet & MAC helpers -/

theorem byteAt_map (l : List U8) (i : Nat) :
    _root_.Link.byteAt (l.map _root_.Link.ofWire) i = (l.getD i 0#u8).val := by
  simp only [_root_.Link.byteAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem be16At_map (l : List U8) (i : Nat) :
    _root_.Link.be16At (l.map _root_.Link.ofWire) i =
      (l.getD i 0#u8).val * 256 + (l.getD (i + 1) 0#u8).val := by
  simp only [_root_.Link.be16At, byteAt_map]

theorem mac_toList (o : Slice U8) (h : 6 ≤ o.length) :
    (_root_.Link.Eth.macAt (wire o) 0).toList = (o.val.take 6).map _root_.Link.ofWire := by
  apply List.ext_getElem
  · simp [_root_.Link.Eth.macAt, Slice.length] at h ⊢; omega
  · intro i h1 h2
    simp only [_root_.Link.Eth.macAt, Vector.getElem_toList, Vector.getElem_ofFn, Nat.zero_add,
      List.getElem_map, List.getElem_take]
    have hi : i < o.val.length := by simp [Slice.length] at h; simp at h1; omega
    rw [LinkStationSend.getD_eq _ _ _ (by simp; exact hi), List.getElem_map]

theorem broadcast_toList :
    _root_.Link.Eth.broadcast.toList = BROADCAST.val.map _root_.Link.ofWire := by
  decide +kernel

theorem map_ofWire_inj {l1 l2 : List U8} (h : l1.map _root_.Link.ofWire = l2.map _root_.Link.ofWire) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (LinkNdHostRfc.ofWire_inj h.1) (ih h.2)

theorem mac_eq_iff (a b : _root_.Link.Eth.Mac) : a = b ↔ a.toList = b.toList :=
  ⟨fun h => by rw [h], fun h => Vector.ext fun i hi => by
    have := congrArg (fun l => l[i]?) h
    simpa [hi] using this⟩

theorem mac_station (o : Slice U8) (a : Std.Array U8 6#usize) (h : 6 ≤ o.length) :
    _root_.Link.Eth.macAt (wire o) 0 = macOf a ↔ o.val.take 6 = a.val := by
  rw [mac_eq_iff, mac_toList _ h, macOf_toList]
  exact ⟨map_ofWire_inj, fun e => by rw [e]⟩

theorem mac_broadcast (o : Slice U8) (h : 6 ≤ o.length) :
    _root_.Link.Eth.macAt (wire o) 0 = _root_.Link.Eth.broadcast ↔ o.val.take 6 = BROADCAST.val := by
  rw [mac_eq_iff, mac_toList _ h, broadcast_toList]
  exact ⟨map_ofWire_inj, fun e => by rw [e]⟩

theorem isGroup_mac (o : Slice U8) (h : 6 ≤ o.length) :
    _root_.Link.Eth.isGroup (_root_.Link.Eth.macAt (wire o) 0) = true ↔
      (o.val.getD 0 0#u8).val % 2 = 1 := by
  unfold _root_.Link.Eth.isGroup _root_.Link.Eth.macAt
  simp only [Vector.getElem_ofFn, Nat.add_zero, beq_iff_eq]
  rw [show ((wire o).getD 0 0).toNat = (o.val.getD 0 0#u8).val from byteAt_map o.val 0]

/-- How `cast_of` classifies destination octets. -/
def castOf (d : List U8) : fictionet_interface_packets.LinkCast :=
  if d = BROADCAST.val then .Broadcast
  else if (d.getD 0 0#u8).val % 2 = 1 then .Multicast else .Unicast

theorem broadcast_odd : (BROADCAST.val.getD 0 0#u8).val % 2 = 1 := by
  decide +kernel

theorem cast_of_spec (d : Std.Array U8 6#usize) :
    cast_of d = ok (castOf d.val) := by
  obtain ⟨c, hc, hce⟩ := LinkStationSend.ok_of_spec (LinkStationSend.cast_of_spec d)
  rw [hc, hce]; rfl

theorem isGroup_macOf (d : Std.Array U8 6#usize) :
    _root_.Link.Eth.isGroup (macOf d) = decide ((d.val.getD 0 0#u8).val % 2 = 1) := by
  unfold _root_.Link.Eth.isGroup macOf
  simp only [Vector.getElem_ofFn]
  have hof : (_root_.Link.ofWire (d.val.getD 0 0#u8)).toNat = (d.val.getD 0 0#u8).val := rfl
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, hof]

theorem macOf_broadcast (d : Std.Array U8 6#usize) :
    macOf d = _root_.Link.Eth.broadcast ↔ d.val = BROADCAST.val := by
  rw [mac_eq_iff, macOf_toList, broadcast_toList]
  exact ⟨map_ofWire_inj, fun e => by rw [e]⟩

theorem readCast_macOf (d : Std.Array U8 6#usize) :
    readCast (castOf d.val) = _root_.Link.Eth.cast (macOf d) := by
  unfold _root_.Link.Eth.cast castOf
  by_cases hb : d.val = BROADCAST.val
  · simp [hb, (macOf_broadcast d).2 hb, readCast]
  · have hnb : macOf d ≠ _root_.Link.Eth.broadcast := fun e => hb ((macOf_broadcast d).1 e)
    rw [isGroup_macOf]
    simp only [hb, hnb, ↓reduceIte]
    by_cases hg : (d.val.getD 0 0#u8).val % 2 = 1
    · simp only [hg, ↓reduceIte, decide_true, readCast]
    · simp only [hg, ↓reduceIte, decide_false, Bool.false_eq_true, readCast]

theorem isGroup_castOf_mac (d : Std.Array U8 6#usize) :
    (match castOf d.val with | .Unicast => false | _ => true) = _root_.Link.Eth.isGroup (macOf d) := by
  rw [isGroup_macOf]
  unfold castOf
  by_cases hb : d.val = BROADCAST.val
  · simp only [hb, ↓reduceIte]
    exact (decide_eq_true broadcast_odd).symm
  · simp only [hb, ↓reduceIte]
    by_cases hg : (d.val.getD 0 0#u8).val % 2 = 1 <;> simp only [hg, ↓reduceIte, decide_true, decide_false]

theorem recognizes_macOf (d a : Std.Array U8 6#usize)
    (ind : _root_.Link.Eth.isGroup (macOf a) = false) :
    (⟨macOf a, ind, _root_.Link.Eth.isGroup, fun _ g => g, false⟩ : _root_.Link.Eth.Recognition).Recognizes
      (macOf d) ↔
      ¬ (castOf d.val = .Unicast ∧ d ≠ a) := by
  unfold _root_.Link.Eth.Recognition.Recognizes
  have hgrp := isGroup_castOf_mac d
  have hst : macOf d = macOf a ↔ d = a := by
    rw [mac_eq_iff, macOf_toList, macOf_toList]
    refine ⟨fun h => ?_, fun e => by rw [e]⟩
    exact (Std.Array.eq_iff d a).mpr (map_ofWire_inj h)
  constructor
  · rintro (h1 | h1 | h1 | h1)
    · cases h1
    · rintro ⟨-, hne⟩; exact hne (hst.mp h1)
    · rintro ⟨hu, -⟩
      have : _root_.Link.Eth.isGroup (macOf d) = true := by
        rw [h1]; exact _root_.Link.Eth.isGroup_broadcast
      rw [← hgrp, hu] at this; simp at this
    · rintro ⟨hu, -⟩
      simp only at h1
      rw [← hgrp, hu] at h1; simp at h1
  · intro hnot
    by_cases hu : castOf d.val = .Unicast
    · have heq : d = a := by by_contra hne; exact hnot ⟨hu, hne⟩
      exact Or.inr (Or.inl (hst.mpr heq))
    · have hg : _root_.Link.Eth.isGroup (macOf d) = true := by
        rw [← hgrp]
        cases hc : castOf d.val
        · exact absurd hc hu
        · rfl
        · rfl
      exact Or.inr (Or.inr (Or.inr hg))

/-! ## Part 2: `ndwire.envelope` and `ExtensionChain {} false` -/

theorem be128_loop_spec (b : Slice U8) (at' : Usize) (hbound : at'.val + 16 ≤ b.val.length) :
    ∀ (k : Nat) (i : Usize) (acc : U128),
      16 - i.val = k → i.val ≤ 16 → acc.val < 256 ^ i.val →
      ∃ r, ndwire.be128_loop b at' acc i = ok r ∧
        r.val = acc.val * 256 ^ k + Wire.beNat ((b.val.drop (at'.val + i.val)).take k) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk hi _
    have hi16 : i = 16#usize := UScalar.eq_of_val_eq (by
      have : (16#usize).val = 16 := rfl; omega)
    rw [hi16, ndwire.be128_loop]
    simp [Wire.beNat]
  | succ k ih =>
    intro i acc hk hi hacc
    have hilt : i < 16#usize := by scalar_tac
    have hadd_lt : at'.val + i.val < b.val.length := by omega
    have hb_len := b.property
    obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := i) (by scalar_tac))
    have hidx : Slice.index_usize b i2 = ok (b.val.getD (at'.val + i.val) 0#u8) := by
      have hi2v' : i2.val = at'.val + i.val := by simpa using hi2v
      rw [LinkStationSend.getD_eq _ _ _ hadd_lt]
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hi2v', hadd_lt]
    have hshl : ∃ s1 : U128, acc <<< 8#i32 = ok s1 ∧ s1.val = acc.val * 256 := by
      have hsp := U128.ShiftLeft_IScalar_spec (x := acc) (y := 8#i32) (by decide) (by decide)
      obtain ⟨s1, hs1, hs1v, _⟩ := LinkStationSend.ok_of_spec hsp
      refine ⟨s1, hs1, ?_⟩
      have hpow : acc.val * 256 < U128.size := by
        have h1 : 256 ^ i.val * 256 ≤ 256 ^ 16 := by
          have : i.val + 1 ≤ 16 := by omega
          calc 256 ^ i.val * 256 = 256 ^ (i.val + 1) := by rw [Nat.pow_succ]
            _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by omega) this
        have h2 : (256 : Nat) ^ 16 = U128.size := by
          simp [U128.size, UScalar.size, U128.numBits, UScalarTy.numBits]
        omega
      have hmod : (acc.val <<< 8) % U128.size = acc.val * 256 := by
        rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
      have hval : s1.val = (acc.val <<< 8) % U128.size := by
        simpa [U128.size, UScalar.size, UScalarTy.numBits] using hs1v
      rw [hval, hmod]
    obtain ⟨s1, hs1, hs1v⟩ := hshl
    let bval := b.val.getD (at'.val + i.val) 0#u8
    let b128 : U128 := UScalar.cast .U128 bval
    have hb128 : b128.val = bval.val := by
      rw [UScalar.cast_val_eq]
      have := bval.hBounds
      simp [U128.size, UScalar.size, UScalarTy.numBits] at this ⊢
      omega
    have hor : (s1 ||| b128).val = acc.val * 256 + bval.val := by
      rw [UScalar.val_or, hs1v, hb128]
      have hlt : bval.val < 2 ^ 8 := bval.hBounds
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt hlt acc.val).symm
    obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi5v' : i5.val = i.val + 1 := by simpa using hi5v
    have hacc1 : (s1 ||| b128).val < 256 ^ i5.val := by
      rw [hor, hi5v', Nat.pow_succ]
      have hlt : bval.val < 256 := bval.hBounds
      have hmul : acc.val * 256 + 256 ≤ 256 ^ i.val * 256 := by
        have : acc.val + 1 ≤ 256 ^ i.val := by omega
        calc acc.val * 256 + 256 = (acc.val + 1) * 256 := by omega
          _ ≤ 256 ^ i.val * 256 := Nat.mul_le_mul_right 256 this
      omega
    obtain ⟨r, hr, hrv⟩ := ih i5 (s1 ||| b128) (by omega) (by omega) hacc1
    refine ⟨r, ?_, ?_⟩
    · rw [ndwire.be128_loop]
      simp only [hilt, ↓reduceIte, hs1, hi2, hidx, lift, hi5, Std.bind_ok]
      exact hr
    · have htake : (b.val.drop (at'.val + i.val)).take (k + 1) =
          bval :: (b.val.drop (at'.val + i5.val)).take k := by
        rw [hi5v', show at'.val + (i.val + 1) = at'.val + i.val + 1 by omega]
        have hdrop : b.val.drop (at'.val + i.val) = bval :: b.val.drop (at'.val + i.val + 1) := by
          rw [List.drop_eq_getElem_cons hadd_lt]
          congr 1
          exact (LinkStationSend.getD_eq _ _ _ hadd_lt).symm
        rw [hdrop, List.take_succ_cons]
      rw [htake, Wire.beNat_cons, hrv, hor, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
      have hlen_t : ((b.val.drop (at'.val + i5.val)).take k).length = k := by
        rw [List.length_take, List.length_drop]; omega
      rw [hlen_t, show k.succ = k + 1 from rfl]
      omega

theorem be128_spec (b : Slice U8) (at' : Usize) (hbound : at'.val + 16 ≤ b.val.length) :
    ∃ r, ndwire.be128 b at' = ok r ∧
      ip6Of r = _root_.Link.Nd.ip6At (wire b) at'.val := by
  obtain ⟨r, hr, hrv⟩ := be128_loop_spec b at' hbound 16 0#usize 0#u128 rfl (by decide) (by decide)
  refine ⟨r, hr, ?_⟩
  simp only [show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl,
    Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hrv
  apply Vector.ext
  intro j hj
  have h1 : (ip6Of r)[j] = _root_.Link.ofWire (Wire.byte (r.val / 256 ^ (15 - j))) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get r.val j hj
  rw [h1]
  have hbytes : Wire.beBytes 16 r.val = (b.val.drop at'.val).take 16 := by
    rw [hrv]
    have h := Wire.beBytes_beNat ((b.val.drop at'.val).take 16)
    have hl : ((b.val.drop at'.val).take 16).length = 16 := by
      rw [List.length_take, List.length_drop]; omega
    rwa [hl] at h
  have hget := Wire.beBytes_getElem? 16 r.val j hj
  rw [hbytes] at hget
  have hlt : at'.val + j < b.val.length := by omega
  have hget2 : ((b.val.drop at'.val).take 16)[j]? = some b.val[at'.val + j] := by
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_eq_getElem hlt]
  rw [hget2] at hget
  have hbeq : Wire.byte (r.val / 256 ^ (15 - j)) = b.val[at'.val + j] := Option.some.inj hget.symm
  rw [hbeq]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]

theorem passed_spec (next : U8) :
    ndwire.passed next = ok ((next == 0#u8) || (next == 60#u8) || (next == 43#u8)) := by
  unfold ndwire.passed
  simp only [ndwire.HOP_BY_HOP, ndwire.DESTINATION, ndwire.ROUTING]
  by_cases h0 : next = 0#u8 <;> by_cases h60 : next = 60#u8 <;> by_cases h43 : next = 43#u8 <;>
    simp [h0, h60, h43]

/-- Slice of wire octets `p[a..b]`. -/
def wireSlice (p : Slice U8) (a b : Nat) : _root_.Link.Bytes :=
  ((wire p).drop a).take (b - a)

theorem wireSlice_length (p : Slice U8) (a b : Nat) (hab : a ≤ b) (hb : b ≤ p.val.length) :
    (wireSlice p a b).length = b - a := by
  simp [wireSlice]; omega

theorem wireSlice_split (p : Slice U8) (a m b : Nat) (h1 : a ≤ m) (h2 : m ≤ b) :
    wireSlice p a b = wireSlice p a m ++ wireSlice p m b := by
  unfold wireSlice
  have h : b - a = (m - a) + (b - m) := by omega
  rw [h, List.take_add, List.drop_drop, Nat.add_sub_of_le h1]

theorem wireSlice_byteAt (p : Slice U8) (a b i : Nat) (hi : i < b - a) (hb : b ≤ p.val.length) :
    _root_.Link.byteAt (wireSlice p a b) i = (p.val.getD (a + i) 0#u8).val := by
  unfold wireSlice _root_.Link.byteAt
  have hlt : a + i < p.val.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop,
    List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp only [Option.map_some, Option.getD_some]
  rw [LinkStationSend.getD_eq _ _ _ hlt]
  rfl

/-- An `ExtensionChain` for the empty `Ipv6Layer` (`{}`) with `sending = false`
can only use `upper`, `options` (0 or 60), or `routing` with `segmentsLeft = 0`. -/
theorem extChain_empty_inv {pkt icmp raw hdrs : _root_.Link.Bytes} {first : Bool} {next extra : Nat}
    {route : Option _root_.Link.Nd.Ip6}
    (h : _root_.Link.Nd.ExtensionChain {} pkt icmp false first next raw hdrs extra route) :
    extra = 0 ∧ route = none ∧
    ((next = 58 ∧ raw = icmp ∧ hdrs = []) ∨
     (∃ h0 rest hdrs', raw = h0 ++ rest ∧ hdrs = h0 ++ hdrs' ∧
       (next = 0 ∨ next = 60 ∨ next = 43) ∧
       (next = 0 → first = true) ∧
       h0.length = 8 * (_root_.Link.byteAt h0 1 + 1) ∧
       (next = 43 → _root_.Link.byteAt h0 3 = 0) ∧
       (next ≠ 43 → _root_.Link.Nd.optionsSkip (h0.drop 2) = true) ∧
       _root_.Link.Nd.ExtensionChain {} pkt icmp false false (_root_.Link.byteAt h0 0) rest hdrs' 0 none)) := by
  induction h with
  | upper _ => exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | options _ kind h0 rest hdrs' extra' route' hkind hhop hsize hskip htail ih =>
    obtain ⟨he, hr, _⟩ := ih
    subst he; subst hr
    exact ⟨rfl, rfl, Or.inr ⟨h0, rest, hdrs', rfl, rfl,
      by rcases hkind with rfl | rfl <;> simp, hhop, hsize,
      by rcases hkind with rfl | rfl <;> simp, fun _ => hskip rfl, htail⟩⟩
  | routing _ h0 rest hdrs' extra' route' here hsize hrcv hdest htail ih =>
    obtain ⟨he, hr, _⟩ := ih
    subst he; subst hr
    have hseg : _root_.Link.byteAt h0 3 = 0 := hrcv rfl
    simp only [hseg, ↓reduceIte] at hdest
    subst hdest
    exact ⟨rfl, rfl, Or.inr ⟨h0, rest, hdrs', rfl, rfl, Or.inr (Or.inr rfl),
      by simp, hsize, fun _ => hseg, fun h => absurd rfl h, htail⟩⟩
  | authentication _ _ _ _ _ _ _ _ _ _ hauth _ _ =>
    simp at hauth
  | esp _ _ _ _ _ _ _ hauth _ _ _ _ =>
    simp at hauth

theorem skip_spec (p : Slice U8) (end' : Usize) (next : U8) (at' : Usize)
    (hpass : next = 0#u8 ∨ next = 60#u8 ∨ next = 43#u8)
    (hle : at'.val ≤ end'.val) (hend : end'.val ≤ p.val.length) (h40 : 40 ≤ at'.val) :
    ∃ n a, ndwire.skip p end' next at' = ok (n, a) ∧
      ((n = 59#u8 ∧ a = at' ∧
        ∀ pkt icmp hdrs extra route,
          ¬ _root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (at'.val = 40)) next.val
            (wireSlice p at'.val end'.val) hdrs extra route) ∨
       (at'.val + 8 ≤ a.val ∧ a.val ≤ end'.val ∧
        a.val = at'.val + 8 * ((p.val.getD (at'.val + 1) 0#u8).val + 1) ∧
        n = p.val.getD at'.val 0#u8 ∧
        (next = 0#u8 → at'.val = 40) ∧
        (next = 43#u8 → p.val.getD (at'.val + 3) 0#u8 = 0#u8) ∧
        ∀ pkt icmp hdrs,
          (_root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (at'.val = 40)) next.val
            (wireSlice p at'.val end'.val) (wireSlice p at'.val a.val ++ hdrs) 0 none ↔
           _root_.Link.Nd.ExtensionChain {} pkt icmp false false n.val
            (wireSlice p a.val end'.val) hdrs 0 none))) := by
  have hp_len := p.property
  unfold ndwire.skip
  simp only [ndwire.HOP_BY_HOP, ndwire.IPV6_HEADER, ndwire.NO_NEXT, ndwire.ROUTING]
  by_cases hhop : next = 0#u8 ∧ at' ≠ 40#usize
  · have h1 : (decide (next = 0#u8) && (at' != 40#usize)) = true := by simp [hhop.1, hhop.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    refine ⟨59#u8, at', rfl, Or.inl ⟨rfl, rfl, fun pkt icmp hdrs extra route hc => ?_⟩⟩
    obtain ⟨-, -, h | ⟨h0, rest, hdrs', _, _, _, hfirst, _⟩⟩ := extChain_empty_inv hc
    · rw [hhop.1] at h; simp at h
    · have hf := hfirst (by rw [hhop.1]; rfl)
      have : at'.val = 40 := by simpa using hf
      exact hhop.2 (UScalar.eq_of_val_eq this)
  · have h1 : (decide (next = 0#u8) && (at' != 40#usize)) = false := by
      by_cases hn : next = 0#u8
      · have : at' = 40#usize := by by_contra hne; exact hhop ⟨hn, hne⟩
        simp [hn, this]
      · simp [hn]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [h1]; decide))]
    obtain ⟨i, hi, hiv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := end') (y := at') (by scalar_tac))
    rw [hi, Std.bind_ok]
    by_cases hlt8 : i < 8#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt8)]
      refine ⟨59#u8, at', rfl, Or.inl ⟨rfl, rfl, fun pkt icmp hdrs extra route hc => ?_⟩⟩
      obtain ⟨-, -, h | ⟨h0, rest, _, hwire, _, _, _, hsize, _⟩⟩ := extChain_empty_inv hc
      · rcases hpass with rfl | rfl | rfl <;> simp at h
      · have hl := congrArg List.length hwire
        rw [wireSlice_length p at'.val end'.val hle hend, List.length_append, hsize] at hl
        scalar_tac
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt8)]
      have hge8 : 8 ≤ end'.val - at'.val := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = at'.val + 1 := by simpa using hi1v
      have hidx1 : Slice.index_usize p i1 = ok (p.val.getD (at'.val + 1) 0#u8) := by
        have hlt : at'.val + 1 < p.val.length := by omega
        rw [LinkStationSend.getD_eq _ _ _ hlt]
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hi1v', hlt]
      rw [hi1, Std.bind_ok, hidx1, Std.bind_ok]
      dsimp only [lift]
      rw [Std.bind_ok]
      let b1 := p.val.getD (at'.val + 1) 0#u8
      have hb1_lt : b1.val < 256 := b1.hBounds
      have hcast : (UScalar.cast .Usize b1).val = b1.val := by
        rw [UScalar.cast_val_eq]
        have := System.Platform.numBits_eq
        cases this <;> simp [Usize.size, UScalar.size, UScalarTy.numBits, *] <;> omega
      obtain ⟨i4, hi4, hi4v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := UScalar.cast .Usize b1) (y := 1#usize) (by
          have := System.Platform.numBits_eq
          cases this <;> simp [Usize.max, Usize.rMax, Usize.numBits, UScalar.max, UScalar.size,
            UScalarTy.numBits, *] at * <;> omega))
      have hi4v' : i4.val = b1.val + 1 := by
        have h1u : (1#usize).val = 1 := rfl; omega
      obtain ⟨length, hlen_ok, hlenv⟩ := LinkStationSend.ok_of_spec
        (Usize.mul_spec (x := 8#usize) (y := i4) (by
          have := System.Platform.numBits_eq
          cases this <;> simp [Usize.max, Usize.rMax, Usize.numBits, UScalar.max, UScalar.size,
            UScalarTy.numBits, *] at * <;> omega))
      rw [hi4, Std.bind_ok, hlen_ok, Std.bind_ok]
      have hlen_nat : length.val = 8 * (b1.val + 1) := by
        have h8 : (8#usize).val = 8 := rfl
        have : length.val = 8 * i4.val := by simpa [h8] using hlenv
        omega
      by_cases hshort : i < length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hshort)]
        refine ⟨59#u8, at', rfl, Or.inl ⟨rfl, rfl, fun pkt icmp hdrs extra route hc => ?_⟩⟩
        obtain ⟨-, -, h | ⟨h0, rest, _, hwire, _, _, _, hsize, _⟩⟩ := extChain_empty_inv hc
        · rcases hpass with rfl | rfl | rfl <;> simp at h
        · have hl := congrArg List.length hwire
          rw [wireSlice_length p at'.val end'.val hle hend, List.length_append] at hl
          have h1eq : _root_.Link.byteAt h0 1 = b1.val := by
            have hh0_gt : 1 < h0.length := by omega
            have hba : _root_.Link.byteAt (wireSlice p at'.val end'.val) 1 = _root_.Link.byteAt h0 1 := by
              rw [hwire]
              simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hh0_gt]
            rw [← hba, wireSlice_byteAt p at'.val end'.val 1 (by omega) hend]
          rw [h1eq] at hsize
          scalar_tac
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hshort)]
        have hle_len : length.val ≤ end'.val - at'.val := by scalar_tac
        have hidx0 : Slice.index_usize p at' = ok (p.val.getD at'.val 0#u8) := by
          have hlt : at'.val < p.val.length := by omega
          rw [LinkStationSend.getD_eq _ _ _ hlt]
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, hlt]
        obtain ⟨i8, hi8, hi8v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at') (y := length) (by scalar_tac))
        have hi8v' : i8.val = at'.val + length.val := by simpa using hi8v
        have hhop_ok : next = 0#u8 → at'.val = 40 := by
          intro hn
          have : at' = 40#usize := by by_contra hne; exact hhop ⟨hn, hne⟩
          rw [this]; rfl
        have hlen_nat' : length.val = 8 * ((p.val.getD (at'.val + 1) 0#u8).val + 1) := hlen_nat
        have hws_split := wireSlice_split p at'.val i8.val end'.val (by omega) (by omega)
        have hh0_len : (wireSlice p at'.val i8.val).length =
            8 * (_root_.Link.byteAt (wireSlice p at'.val i8.val) 1 + 1) := by
          rw [wireSlice_length p at'.val i8.val (by omega) (by omega),
            wireSlice_byteAt p at'.val i8.val 1 (by omega) (by omega)]
          omega
        have hh0_b0 : _root_.Link.byteAt (wireSlice p at'.val i8.val) 0 =
            (p.val.getD at'.val 0#u8).val := by
          simpa using wireSlice_byteAt p at'.val i8.val 0 (by omega) (by omega)
        have hh0_b3 : _root_.Link.byteAt (wireSlice p at'.val i8.val) 3 =
            (p.val.getD (at'.val + 3) 0#u8).val := by
          exact wireSlice_byteAt p at'.val i8.val 3 (by omega) (by omega)
        have hopts : (wireSlice p at'.val i8.val).drop 2 =
            LinkLayerOptions.octets p (at'.val + 2) i8.val :=
          LinkLayerOptions.octets_drop p at'.val i8.val 2
        -- Any chain from here starts with this header, of `length` octets.
        have hdecomp : ∀ {h0 rest : _root_.Link.Bytes}, wireSlice p at'.val end'.val = h0 ++ rest →
            h0.length = 8 * (_root_.Link.byteAt h0 1 + 1) →
            h0 = wireSlice p at'.val i8.val ∧ rest = wireSlice p i8.val end'.val := by
          intro h0 rest hwire hsize
          have h1eq : _root_.Link.byteAt h0 1 = b1.val := by
            have hl := congrArg List.length hwire
            rw [wireSlice_length p at'.val end'.val hle hend, List.length_append] at hl
            have hh0_gt : 1 < h0.length := by omega
            have hba : _root_.Link.byteAt (wireSlice p at'.val end'.val) 1 = _root_.Link.byteAt h0 1 := by
              rw [hwire]
              simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hh0_gt]
            rw [← hba, wireSlice_byteAt p at'.val end'.val 1 (by omega) hend]
          have hlen_eq : h0.length = (wireSlice p at'.val i8.val).length := by
            rw [wireSlice_length p at'.val i8.val (by omega) (by omega), hsize, h1eq]; omega
          rw [hws_split] at hwire
          have hpair := List.append_inj hwire hlen_eq.symm
          exact ⟨hpair.1.symm, hpair.2.symm⟩
        -- With its own check passed, the header is passed both ways.
        have hpass_iff : (next = 43#u8 → p.val.getD (at'.val + 3) 0#u8 = 0#u8) →
            (next ≠ 43#u8 → _root_.Link.Nd.optionsSkip (wireSlice p at'.val i8.val |>.drop 2) = true) →
            ∀ pkt icmp hdrs,
              (_root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (at'.val = 40)) next.val
                (wireSlice p at'.val end'.val) (wireSlice p at'.val i8.val ++ hdrs) 0 none ↔
               _root_.Link.Nd.ExtensionChain {} pkt icmp false false (p.val.getD at'.val 0#u8).val
                (wireSlice p i8.val end'.val) hdrs 0 none) := by
          intro hseg_ok hopt_ok pkt icmp hdrs
          constructor
          · intro hc
            obtain ⟨-, -, h | ⟨h0, rest, hdrs', hwire, hhdr, _, _, hsize, _, _, htail⟩⟩ :=
              extChain_empty_inv hc
            · rcases hpass with rfl | rfl | rfl <;> simp at h
            · obtain ⟨h0eq, hreq⟩ := hdecomp hwire hsize
              subst h0eq; subst hreq
              have hh' : hdrs' = hdrs := List.append_cancel_left hhdr.symm
              subst hh'
              rwa [hh0_b0] at htail
          · intro htail
            rw [hws_split]
            rcases hpass with rfl | rfl | rfl
            · exact _root_.Link.Nd.ExtensionChain.options (decide (at'.val = 40)) 0
                (wireSlice p at'.val i8.val) (wireSlice p i8.val end'.val) hdrs 0 none
                (Or.inl rfl) (fun _ => by simp [hhop_ok rfl]) hh0_len
                (fun _ => hopt_ok (by decide)) (by rw [hh0_b0]; exact htail)
            · exact _root_.Link.Nd.ExtensionChain.options (decide (at'.val = 40)) 60
                (wireSlice p at'.val i8.val) (wireSlice p i8.val end'.val) hdrs 0 none
                (Or.inr rfl) (by simp) hh0_len
                (fun _ => hopt_ok (by decide)) (by rw [hh0_b0]; exact htail)
            · have h3z : _root_.Link.byteAt (wireSlice p at'.val i8.val) 3 = 0 := by
                rw [hh0_b3, hseg_ok rfl]; rfl
              simpa [h3z] using _root_.Link.Nd.ExtensionChain.routing (decide (at'.val = 40))
                (wireSlice p at'.val i8.val) (wireSlice p i8.val end'.val) hdrs 0 none none
                hh0_len (fun _ => h3z) (by simp [h3z]) (by rw [hh0_b0]; exact htail)
        have hpassed : (next = 43#u8 → p.val.getD (at'.val + 3) 0#u8 = 0#u8) →
            (next ≠ 43#u8 → _root_.Link.Nd.optionsSkip (wireSlice p at'.val i8.val |>.drop 2) = true) →
            (at'.val + 8 ≤ i8.val ∧ i8.val ≤ end'.val ∧
              i8.val = at'.val + 8 * ((p.val.getD (at'.val + 1) 0#u8).val + 1) ∧
              p.val.getD at'.val 0#u8 = p.val.getD at'.val 0#u8 ∧
              (next = 0#u8 → at'.val = 40) ∧
              (next = 43#u8 → p.val.getD (at'.val + 3) 0#u8 = 0#u8) ∧
              ∀ pkt icmp hdrs,
                (_root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (at'.val = 40)) next.val
                  (wireSlice p at'.val end'.val) (wireSlice p at'.val i8.val ++ hdrs) 0 none ↔
                 _root_.Link.Nd.ExtensionChain {} pkt icmp false false (p.val.getD at'.val 0#u8).val
                  (wireSlice p i8.val end'.val) hdrs 0 none)) := fun hs ho =>
          ⟨by omega, by omega, by omega, rfl, hhop_ok, hs, hpass_iff hs ho⟩
        by_cases hrt : next = 43#u8
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [ndwire.ROUTING] using hrt))]
          obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := at') (y := 3#usize) (by scalar_tac))
          have hi5v' : i5.val = at'.val + 3 := by simpa using hi5v
          have hidx5 : Slice.index_usize p i5 = ok (p.val.getD (at'.val + 3) 0#u8) := by
            have hlt : at'.val + 3 < p.val.length := by omega
            rw [LinkStationSend.getD_eq _ _ _ hlt]
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, hi5v', hlt]
          rw [hi5, Std.bind_ok, hidx5, Std.bind_ok]
          by_cases hseg : p.val.getD (at'.val + 3) 0#u8 = 0#u8
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hseg]; decide)), hidx0, Std.bind_ok, hi8, Std.bind_ok]
            exact ⟨_, _, rfl, Or.inr (hpassed (fun _ => hseg) (fun h => absurd hrt h))⟩
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hseg))]
            refine ⟨59#u8, at', rfl, Or.inl ⟨rfl, rfl, fun pkt icmp hdrs extra route hc => ?_⟩⟩
            obtain ⟨-, -, h | ⟨h0, rest, _, hwire, _, _, _, hsize, hrt0, _⟩⟩ := extChain_empty_inv hc
            · rw [hrt] at h; simp at h
            · obtain ⟨h0eq, -⟩ := hdecomp hwire hsize
              subst h0eq
              have hz := hrt0 (by rw [hrt]; rfl)
              rw [hh0_b3] at hz
              exact hseg (UScalar.eq_of_val_eq hz)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [ndwire.ROUTING] using hrt))]
          obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := at') (y := 2#usize) (by scalar_tac))
          have hi5v' : i5.val = at'.val + 2 := by simpa using hi5v
          rw [hi5, Std.bind_ok, hi8, Std.bind_ok,
            LinkLayerOptions.options_skip_spec p i5 i8 (by omega) (by omega), Std.bind_ok, hi5v',
            ← hopts]
          by_cases hskip : _root_.Link.Nd.optionsSkip ((wireSlice p at'.val i8.val).drop 2) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip), hidx0, Std.bind_ok]
            exact ⟨_, _, rfl, Or.inr (hpassed (fun h => absurd h hrt) (fun _ => hskip))⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
            refine ⟨59#u8, at', rfl, Or.inl ⟨rfl, rfl, fun pkt icmp hdrs extra route hc => ?_⟩⟩
            obtain ⟨-, -, h | ⟨h0, rest, _, hwire, _, _, _, hsize, _, hopt, _⟩⟩ := extChain_empty_inv hc
            · rcases hpass with rfl | rfl | rfl <;> simp at h
            · obtain ⟨h0eq, -⟩ := hdecomp hwire hsize
              subst h0eq
              exact hskip (hopt (fun h => hrt (UScalar.eq_of_val_eq h)))

end LinkLayerReceive
