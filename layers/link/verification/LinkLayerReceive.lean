import LinkLayerState
import LinkLayerOptions
import LinkNdControl
import CodecMeaning.DriverWork
import LinkLayerReceiveNd

/-! # Link layer receive: Ethernet framing, `ndwire.envelope`, and `ndwire.read`

Exact correspondence between the translated receive paths in `layers/link` and
`rfc/link`:

1. Ethernet receive (`Link::arrive`, `Link::tagged`, `Link::client`) against
   `Link.Eth.decodeFor .envelope false`, `Link.Eth.HandsUp`, and
   `Link.Arp.ofFrame` — including runts (`< 60`), C-tags (`0x8100`, VID
   `0xFFF`), LLC frames, and MAC recognition.
2. `ndwire::envelope` against `Link.Calls.CarriesNd` (`ExtensionChain {} false`
   bijection).
3. `ndwire::read` against `Link.Nd.Receives`, reusing `LinkRfc.nd_receive_rfc`. -/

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

theorem envelope_loop_spec (p : Slice U8) (end' : Usize) (hend : end'.val ≤ p.val.length) :
    ∀ (m : Nat) (next : U8) (at' : Usize),
      end'.val - at'.val = m → at'.val ≤ end'.val → 40 ≤ at'.val →
      ∃ n a, ndwire.envelope_loop p next end' at' = ok (n, a) ∧
        at'.val ≤ a.val ∧ a.val ≤ end'.val ∧
        (n = 58#u8 → ∀ pkt,
          _root_.Link.Nd.ExtensionChain {} pkt (wireSlice p a.val end'.val) false
            (decide (at'.val = 40)) next.val (wireSlice p at'.val end'.val)
            (wireSlice p at'.val a.val) 0 none) ∧
        (∀ pkt icmp hdrs extra route,
          _root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (at'.val = 40)) next.val
            (wireSlice p at'.val end'.val) hdrs extra route →
          n = 58#u8 ∧ a.val = at'.val + hdrs.length ∧ extra = 0 ∧ route = none ∧
          hdrs = wireSlice p at'.val a.val ∧ icmp = wireSlice p a.val end'.val) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro next at' hm hle h40
  rw [ndwire.envelope_loop, passed_spec, Std.bind_ok]
  by_cases hpass : next = 0#u8 ∨ next = 60#u8 ∨ next = 43#u8
  · have hb : ((next == 0#u8) || (next == 60#u8) || (next == 43#u8)) = true := by
      rcases hpass with rfl | rfl | rfl <;> rfl
    simp only [hb, ↓reduceIte]
    obtain ⟨n1, a1, hskip, hcase⟩ := skip_spec p end' next at' hpass hle hend h40
    rw [hskip, Std.bind_ok]
    rcases hcase with ⟨hn1, ha1, hno⟩ | ⟨hstep, ha1_le, ha1_eq, -, -, -, hiff⟩
    · refine ⟨59#u8, at', ?_, le_refl _, hle, fun h => absurd h (by decide),
        fun pkt icmp hdrs extra route hc => absurd hc (hno pkt icmp hdrs extra route)⟩
      simp [hn1, ha1]
      rw [ndwire.envelope_loop, passed_spec]
      simp
    · obtain ⟨n, a, hloop, ha_ge, ha_le, hfwd, hbwd⟩ :=
        ih (end'.val - a1.val) (by omega) n1 a1 rfl ha1_le (by omega)
      have ha1_ne : decide (a1.val = 40) = false := by
        simp [show a1.val ≠ 40 by omega]
      refine ⟨n, a, hloop, by omega, ha_le, ?_, ?_⟩
      · intro hn pkt
        have htail := hfwd hn pkt
        rw [ha1_ne] at htail
        rw [wireSlice_split p at'.val a1.val a.val (by omega) ha_ge]
        exact (hiff pkt (wireSlice p a.val end'.val) (wireSlice p a1.val a.val)).mpr htail
      · intro pkt icmp hdrs extra route hc
        obtain ⟨he, hr, h | ⟨h0, rest, hdrs', hwire, hhdr, _, _, hsize, _, _, htail⟩⟩ :=
          extChain_empty_inv hc
        · rcases hpass with rfl | rfl | rfl <;> simp at h
        · subst he; subst hr
          have h1eq : _root_.Link.byteAt h0 1 = (p.val.getD (at'.val + 1) 0#u8).val := by
            have hh0_gt : 1 < h0.length := by omega
            have hba : _root_.Link.byteAt (wireSlice p at'.val end'.val) 1 = _root_.Link.byteAt h0 1 := by
              rw [hwire]
              simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hh0_gt]
            rw [← hba, wireSlice_byteAt p at'.val end'.val 1 (by omega) hend]
          have hlen_eq : h0.length = (wireSlice p at'.val a1.val).length := by
            rw [wireSlice_length p at'.val a1.val (by omega) (by omega), hsize, h1eq]; omega
          rw [wireSlice_split p at'.val a1.val end'.val (by omega) ha1_le] at hwire
          have hpair := List.append_inj hwire hlen_eq.symm
          have h0eq : h0 = wireSlice p at'.val a1.val := hpair.1.symm
          have hreq : rest = wireSlice p a1.val end'.val := hpair.2.symm
          subst h0eq; subst hreq; subst hhdr
          have htail' := (hiff pkt icmp hdrs').mp hc
          have htail'' : _root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (a1.val = 40)) n1.val
              (wireSlice p a1.val end'.val) hdrs' 0 none := by rwa [ha1_ne]
          obtain ⟨hn, ha, -, -, hhdrs', hicmp⟩ := hbwd pkt icmp hdrs' 0 none htail''
          refine ⟨hn, ?_, rfl, rfl, ?_, hicmp⟩
          · rw [List.length_append, wireSlice_length p at'.val a1.val (by omega) (by omega)]; omega
          · rw [hhdrs', ← wireSlice_split p at'.val a1.val a.val (by omega) ha_ge]
  · have hb : ((next == 0#u8) || (next == 60#u8) || (next == 43#u8)) = false := by
      cases h : ((next == 0#u8) || (next == 60#u8) || (next == 43#u8))
      · rfl
      · simp at h
        rcases h with (rfl | rfl) | rfl <;> exact absurd (by simp) hpass
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨next, at', rfl, le_refl _, hle, ?_, ?_⟩
    · intro hn pkt
      subst hn
      have hws : wireSlice p at'.val at'.val = [] := by simp [wireSlice]
      rw [hws]
      exact _root_.Link.Nd.ExtensionChain.upper _
    · intro pkt icmp hdrs extra route hc
      obtain ⟨he, hr, h | ⟨_, _, _, _, _, hkn, _⟩⟩ := extChain_empty_inv hc
      · obtain ⟨hn58, rfl, rfl⟩ := h
        have hws : wireSlice p at'.val at'.val = [] := by simp [wireSlice]
        exact ⟨UScalar.eq_of_val_eq hn58, by simp, he, hr, hws.symm, rfl⟩
      · exfalso; apply hpass
        rcases hkn with h1 | h1 | h1
        · exact Or.inl (UScalar.eq_of_val_eq h1)
        · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h1))
        · exact Or.inr (Or.inr (UScalar.eq_of_val_eq h1))

theorem envelope_spec (p : Slice U8) :
    ∃ res, ndwire.envelope p = ok res ∧
      match res with
      | some env =>
        40 ≤ env.start.val ∧ env.start.val < env.end.val ∧ env.end.val ≤ p.val.length ∧
        env.end.val = 40 + _root_.Link.be16At (wire p) 4 ∧
        env.end.val - env.start.val ≤ 65535 ∧
        let ip : _root_.Link.Nd.IpFields :=
          { src := ip6Of env.source, dst := ip6Of env.destination,
            hopLimit := env.hop_limit.val,
            extensionHeaders := wireSlice p 40 env.start.val,
            securityOverhead := 0, checksumDestination := none }
        let icmp := wireSlice p env.start.val env.end.val
        _root_.Link.Nd.Ipv6PacketMatches {} false ip icmp
          ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) ∧
        (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0)).isSome = true
      | none =>
        ∀ ip icmp,
          ¬ (_root_.Link.Nd.Ipv6PacketMatches {} false ip icmp
              ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) ∧
             (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0)).isSome = true) := by
  have hno_short : p.val.length < 40 →
      ∀ ip icmp, ¬ (_root_.Link.Nd.Ipv6PacketMatches {} false ip icmp
        ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) ∧
        (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0)).isSome = true) := by
    intro hlt ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _⟩, _⟩
    have hl := congrArg List.length hpkt
    simp [List.length_take, List.length_append, hhlen] at hl
    omega
  unfold ndwire.envelope
  simp only [ndwire.IPV6_HEADER, ndwire.ICMP6, ndwire.HOP_BY_HOP, ndwire.DESTINATION, ndwire.ROUTING]
  by_cases h40 : Slice.len p < 40#usize
  · simp only [h40, ↓reduceIte]
    exact ⟨none, rfl, hno_short (by scalar_tac)⟩
  · simp only [h40, ↓reduceIte]
    have hp40 : 40 ≤ p.val.length := by scalar_tac
    have hidx : ∀ (k : Usize) (n : Nat), k.val = n → n < 40 → Slice.index_usize p k = ok (p.val.getD n 0#u8) := by
      intro k n hkn hk
      simp only [Slice.index_usize]
      have hlt : n < p.val.length := by omega
      rw [LinkStationSend.getD_eq _ _ _ hlt]
      simp [Slice.getElem?_Usize_eq, hkn, hlt]
    rw [hidx 6#usize 6 rfl (by decide), Std.bind_ok]
    let next := p.val.getD 6 0#u8
    by_cases hnext : next ≠ 58#u8 ∧ next ≠ 0#u8 ∧ next ≠ 60#u8 ∧ next ≠ 43#u8
    · have hcond : (((next != 58#u8) && (next != 0#u8) && (next != 60#u8) && (next != 43#u8)) : Bool) = true := by
        simp [hnext.1, hnext.2.1, hnext.2.2.1, hnext.2.2.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, _, _, _, _, hchain, _⟩, _⟩ => ?_⟩
      have hb6 : _root_.Link.byteAt h 6 = next.val := by
        have h1 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 6 =
            _root_.Link.byteAt h 6 := by
          rw [hpkt]
          simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show 6 < h.length by omega)]
        rw [← h1]
        have h2 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 6 =
            _root_.Link.byteAt (wire p) 6 := by
          simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (show 6 < 40 + _root_.Link.be16At (wire p) 4 by omega)]
        rw [h2, byteAt_map]
      obtain ⟨-, -, h1 | ⟨_, _, _, _, _, hkn, _⟩⟩ := extChain_empty_inv hchain
      · rw [hb6] at h1; exact hnext.1 (UScalar.eq_of_val_eq h1.1)
      · rw [hb6] at hkn
        rcases hkn with h2 | h2 | h2
        · exact hnext.2.1 (UScalar.eq_of_val_eq h2)
        · exact hnext.2.2.1 (UScalar.eq_of_val_eq h2)
        · exact hnext.2.2.2 (UScalar.eq_of_val_eq h2)
    · have hcond : (((next != 58#u8) && (next != 0#u8) && (next != 60#u8) && (next != 43#u8)) : Bool) = false := by
        by_cases h1 : next = 58#u8; · simp [h1]
        by_cases h2 : next = 0#u8; · simp [h2]
        by_cases h3 : next = 60#u8; · simp [h3]
        by_cases h4 : next = 43#u8; · simp [h4]
        exact absurd ⟨h1, h2, h3, h4⟩ hnext
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hcond]; decide))]
      rw [hidx 0#usize 0 rfl (by decide), Std.bind_ok]
      let b0 := p.val.getD 0 0#u8
      obtain ⟨i2, hi2, hi2v, _⟩ := LinkStationSend.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
      rw [hi2, Std.bind_ok]
      have hi2_div : i2.val = b0.val / 16 := by
        rw [hi2v]; have : (4#i32).toNat = 4 := by decide
        rw [this, Nat.shiftRight_eq_div_pow]
      by_cases hver : i2 ≠ 6#u8
      · have hcv : (i2 != 6#u8) = true := by simp [hver]
        simp only [hcv, ↓reduceIte]
        refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, h6, _⟩, _⟩ => ?_⟩
        have hb0 : _root_.Link.byteAt h 0 = b0.val := by
          have h1 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 0 =
              _root_.Link.byteAt h 0 := by
            rw [hpkt]
            simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (show 0 < h.length by omega)]
          rw [← h1]
          have h2 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 0 =
              _root_.Link.byteAt (wire p) 0 := by
            simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (show 0 < 40 + _root_.Link.be16At (wire p) 4 by omega)]
          rw [h2, byteAt_map]
        rw [hb0] at h6
        exact hver (UScalar.eq_of_val_eq (by rw [hi2_div, h6]; rfl))
      · have hi2eq : i2 = 6#u8 := by by_contra h; exact hver h
        have hcv : (i2 != 6#u8) = false := by simp [hi2eq]
        simp only [hcv, Bool.false_eq_true, ↓reduceIte]
        rw [hidx 4#usize 4 rfl (by decide), Std.bind_ok]
        dsimp only [lift]; rw [Std.bind_ok]
        let b4 := p.val.getD 4 0#u8
        let b5 := p.val.getD 5 0#u8
        have hb4_cast : (UScalar.cast .Usize b4).val = b4.val := by
          rw [UScalar.cast_val_eq]
          have := b4.hBounds
          cases System.Platform.numBits_eq <;> simp [Usize.size, UScalar.size, UScalarTy.numBits, *] at * <;> omega
        have hb5_cast : (UScalar.cast .Usize b5).val = b5.val := by
          rw [UScalar.cast_val_eq]
          have := b5.hBounds
          cases System.Platform.numBits_eq <;> simp [Usize.size, UScalar.size, UScalarTy.numBits, *] at * <;> omega
        obtain ⟨i5, hi5, hi5v, _⟩ := LinkStationSend.ok_of_spec
          (Usize.ShiftLeft_IScalar_spec (x := UScalar.cast .Usize b4) (y := 8#i32)
            (by decide) (by cases System.Platform.numBits_eq <;> simp [Usize.numBits, UScalarTy.numBits, *]))
        rw [hi5, Std.bind_ok, hidx 5#usize 5 rfl (by decide), Std.bind_ok]
        simp only [lift, Std.bind_ok]
        have hi5_nat : i5.val = b4.val * 256 := by
          rw [hi5v, hb4_cast]
          have : (8#i32).toNat = 8 := by decide
          rw [this, Nat.shiftLeft_eq]
          have hb4b := b4.hBounds
          simp [UScalarTy.numBits] at hb4b
          rw [Nat.mod_eq_of_lt]
          cases System.Platform.numBits_eq <;> simp [Usize.size, UScalar.size, Usize.numBits, UScalarTy.numBits, *] <;> omega
        let size : Usize := i5 ||| UScalar.cast .Usize b5
        have hsize_nat : size.val = _root_.Link.be16At (wire p) 4 := by
          rw [be16At_map]
          have h3 : size.bv.toNat = (i5.bv ||| (UScalar.cast .Usize b5).bv).toNat := rfl
          change size.bv.toNat = _
          rw [h3, BitVec.toNat_or]
          have h1 : i5.bv.toNat = b4.val * 256 := hi5_nat
          have h2 : (UScalar.cast .Usize b5).bv.toNat = b5.val := hb5_cast
          rw [h1, h2]
          have hb5_lt : b5.val < 256 := by
            have := b5.hBounds; simp [U8.numBits, UScalarTy.numBits] at this; omega
          have hlor : (b4.val * 256) ||| b5.val = b4.val * 256 + b5.val := by
            rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq]
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hj : j < 8
            · have hge : ¬ (8 ≤ j) := by omega
              simp only [hge, decide_false, Bool.false_and, Bool.false_or]
              rw [Nat.shiftLeft_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ 8 = 2 ^ j * 2 ^ (8 - j) := by rw [← Nat.pow_add]; congr 1; omega
              have hdiv : (b4.val * 2 ^ 8 + b5.val) / 2 ^ j = b4.val * 2 ^ (8 - j) + b5.val / 2 ^ j := by
                rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b4.val (2 ^ j), Nat.mul_assoc,
                  Nat.mul_add_div (Nat.pow_pos (by omega))]
              rw [hdiv]
              have heven : 2 ∣ 2 ^ (8 - j) := by
                rw [show 8 - j = (7 - j) + 1 by omega, Nat.pow_succ]
                exact Nat.dvd_mul_left 2 _
              obtain ⟨q, hq⟩ := heven
              rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_comm,
                Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
                Nat.add_mul_mod_self_left]
            · have hge : 8 ≤ j := by omega
              have hb5j : b5.val.testBit j = false := by
                apply Nat.testBit_eq_false_of_lt
                have : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge
                omega
              simp only [hge, decide_true, Bool.true_and, hb5j, Bool.or_false]
              rw [Nat.shiftLeft_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ j = 2 ^ 8 * 2 ^ (j - 8) := by rw [← Nat.pow_add]; congr 1; omega
              rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm,
                Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hb5_lt, Nat.zero_add]
          exact hlor
        have hsize_le65535 : size.val ≤ 65535 := by
          have h1 : _root_.Link.byteAt (wire p) 4 < 256 := by unfold _root_.Link.byteAt; exact UInt8.toNat_lt _
          have h2 : _root_.Link.byteAt (wire p) (4 + 1) < 256 := by unfold _root_.Link.byteAt; exact UInt8.toNat_lt _
          rw [hsize_nat]; unfold _root_.Link.be16At; omega
        obtain ⟨i9, hi9, hi9v⟩ := LinkStationSend.ok_of_spec
          (Usize.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
        rw [hi9, Std.bind_ok]
        have hi9_nat : i9.val = p.val.length - 40 := by simpa using hi9v.1
        by_cases htrunc : i9 < size
        · rw [ite_eq_left_of_eq_true _ _ (eq_true htrunc)]
          refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, hplen, _⟩, _⟩ => ?_⟩
          have hl := congrArg List.length hpkt
          simp only [List.length_take, List.length_map, List.length_append, hhlen] at hl
          have h40p : p.val.length < 40 + _root_.Link.be16At (wire p) 4 := by
            have : i9.val < size.val := by scalar_tac
            omega
          have hbe : _root_.Link.be16At h 4 = _root_.Link.be16At (wire p) 4 := by
            set L := 40 + _root_.Link.be16At (wire p) 4
            have h1 : _root_.Link.be16At ((wire p).take L) 4 = _root_.Link.be16At h 4 := by
              rw [hpkt]
              simp [_root_.Link.be16At, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (show 4 < h.length by omega),
                List.getElem?_append_left (show 5 < h.length by omega)]
            rw [← h1]
            have h4lt : 4 < L := by omega
            have h5lt : 5 < L := by omega
            simp only [_root_.Link.be16At, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt h4lt, List.getElem?_take_of_lt h5lt]
          rw [hbe] at hplen
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false htrunc)]
          have hfit : 40 + size.val ≤ p.val.length := by
            have : ¬ (i9.val < size.val) := fun hc => htrunc (by scalar_tac)
            omega
          obtain ⟨end', hend_ok, hendv⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := 40#usize) (y := size) (by have := p.property; scalar_tac))
          rw [hend_ok, Std.bind_ok]
          have hend_nat : end'.val = 40 + _root_.Link.be16At (wire p) 4 := by
            rw [← hsize_nat]; scalar_tac
          have hend_le : end'.val ≤ p.val.length := by omega
          obtain ⟨next1, at', hloop, hat_ge, hat_le, hfwd, hbwd⟩ :=
            envelope_loop_spec p end' hend_le (end'.val - 40) next 40#usize rfl (by omega) (by decide)
          rw [hloop, Std.bind_ok]
          change ∃ res, (if ((next1 != 58#u8) || decide (at' ≥ end')) = true then _ else _) = ok res ∧ _
          by_cases hbad : next1 ≠ 58#u8 ∨ at'.val ≥ end'.val
          · have hcb : ((next1 != 58#u8) || decide (at' ≥ end')) = true := by
              rcases hbad with h1 | h1
              · simp [h1]
              · have : at' ≥ end' := by scalar_tac
                simp [this]
            rw [hcb]
            simp only [↓reduceIte]
            refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, hplen, _, _, _, hchain, _⟩, hkind⟩ => ?_⟩
            have hpay : payload = wireSlice p 40 end'.val := by
              have hlen_p : ((wire p).take end'.val).length = end'.val := by
                simp; omega
              have hsp : (wire p).take end'.val = (wire p).take 40 ++ wireSlice p 40 end'.val := by
                unfold wireSlice
                have : end'.val = 40 + (end'.val - 40) := by omega
                conv_lhs => rw [this, List.take_add]
              rw [← hend_nat, hsp] at hpkt
              have hpair := List.append_inj hpkt (by simp [hhlen]; omega)
              exact hpair.2.symm
            have hb6 : _root_.Link.byteAt h 6 = next.val := by
              have h1 : _root_.Link.byteAt ((wire p).take end'.val) 6 = _root_.Link.byteAt h 6 := by
                rw [hend_nat, hpkt]
                simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (show 6 < h.length by omega)]
              rw [← h1]
              simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                List.getElem?_take_of_lt (show 6 < end'.val by omega), List.getElem?_map,
                List.getElem?_eq_getElem (show 6 < p.val.length by omega), next]
            rw [hpay, hb6] at hchain
            obtain ⟨hn58, ha, -, -, -, hicmp⟩ := hbwd _ icmp ip.extensionHeaders ip.securityOverhead route hchain
            rcases hbad with hne | hge
            · exact hne hn58
            · have hemp : icmp = [] := by
                rw [hicmp]; unfold wireSlice; simp [show end'.val - at'.val = 0 by omega]
              rw [hemp] at hkind; simp [_root_.Link.byteAt, _root_.Link.Nd.kindOf] at hkind
          · have hn58 : next1 = 58#u8 := by by_contra h; exact hbad (Or.inl h)
            have hat_lt : at'.val < end'.val := by by_contra h; exact hbad (Or.inr (by omega))
            have hcb : ((next1 != 58#u8) || decide (at' ≥ end')) = false := by
              have : ¬ (at' ≥ end') := by scalar_tac
              simp [hn58, this]
            rw [hcb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hidx_at : Slice.index_usize p at' = ok (p.val.getD at'.val 0#u8) := by
              simp only [Slice.index_usize]
              have hlt : at'.val < p.val.length := by omega
              rw [LinkStationSend.getD_eq _ _ _ hlt]
              simp [Slice.getElem?_Usize_eq, hlt]
            rw [hidx_at, Std.bind_ok]
            let kind := p.val.getD at'.val 0#u8
            have hk_range : (kind < fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION ||
                kind > fictionet_proto_link.ndp.kind.REDIRECT) =
                !(_root_.Link.Nd.kindOf kind.val).isSome := by
              have h133 : fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION = 133#u8 := by
                simp [fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION]
              have h137 : fictionet_proto_link.ndp.kind.REDIRECT = 137#u8 := by
                simp [fictionet_proto_link.ndp.kind.REDIRECT]
              rw [h133, h137]
              unfold _root_.Link.Nd.kindOf
              by_cases h1 : kind.val < 133
              · have hlt : kind < 133#u8 := by scalar_tac
                simp [hlt]; split <;> [omega; omega; omega; omega; omega; rfl]
              · by_cases h2 : kind.val > 137
                · have hgt : kind > 137#u8 := by scalar_tac
                  simp [hgt]; split <;> [omega; omega; omega; omega; omega; rfl]
                · have hge : ¬ kind < 133#u8 := by scalar_tac
                  have hle : ¬ kind > 137#u8 := by scalar_tac
                  simp [hge, hle]
                  have : kind.val = 133 ∨ kind.val = 134 ∨ kind.val = 135 ∨ kind.val = 136 ∨ kind.val = 137 := by omega
                  rcases this with h | h | h | h | h <;> simp [h]
            rw [hk_range]
            by_cases hks : (_root_.Link.Nd.kindOf kind.val).isSome = true
            · simp only [hks, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨src, hsrc, hsrc_ip⟩ := be128_spec p 8#usize (by change 8 + 16 ≤ p.val.length; omega)
              obtain ⟨dst, hdst, hdst_ip⟩ := be128_spec p 24#usize (by change 24 + 16 ≤ p.val.length; omega)
              have hat_ge40 : 40 ≤ at'.val := hat_ge
              rw [hsrc, Std.bind_ok, hdst, Std.bind_ok, hidx 7#usize 7 rfl (by decide), Std.bind_ok]
              refine ⟨some ⟨src, dst, p.val.getD 7 0#u8, at', end'⟩, rfl,
                hat_ge40, hat_lt, hend_le, hend_nat, by dsimp only; omega, ?_, ?_⟩
              · refine ⟨(wire p).take 40, wireSlice p 40 end'.val, none, ?_, by simp; omega,
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
                · rw [← hend_nat]
                  unfold wireSlice
                  have : end'.val = 40 + (end'.val - 40) := by omega
                  conv_lhs => rw [this, List.take_add]
                · have : _root_.Link.byteAt ((wire p).take 40) 0 = b0.val := by
                    simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                      List.getElem?_take_of_lt (show 0 < 40 by decide), List.getElem?_map,
                      List.getElem?_eq_getElem (show 0 < p.val.length by omega), b0]
                  rw [this, ← hi2_div, hi2eq]; rfl
                · have : _root_.Link.be16At ((wire p).take 40) 4 = _root_.Link.be16At (wire p) 4 := by
                    simp [_root_.Link.be16At, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
                      List.getElem?_take_of_lt (show 4 < 40 by decide),
                      List.getElem?_take_of_lt (show 5 < 40 by decide)]
                  rw [this, wireSlice_length p 40 end'.val (by omega) hend_le]; omega
                · simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 7 < 40 by decide), List.getElem?_map,
                    List.getElem?_eq_getElem (show 7 < p.val.length by omega)]
                · rw [hsrc_ip]
                  apply Vector.ext; intro j hj
                  simp [_root_.Link.Nd.ip6At, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 8 + j < 40 by omega)]
                · rw [hdst_ip]
                  apply Vector.ext; intro j hj
                  simp [_root_.Link.Nd.ip6At, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 24 + j < 40 by omega)]
                · have hb6 : _root_.Link.byteAt ((wire p).take 40) 6 = next.val := by
                    simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                      List.getElem?_take_of_lt (show 6 < 40 by decide), List.getElem?_map,
                      List.getElem?_eq_getElem (show 6 < p.val.length by omega), next]
                  rw [hb6]
                  exact hfwd hn58 _
                · simp only [wireSlice_length p 40 end'.val (by omega) hend_le,
                    wireSlice_length p 40 at'.val hat_ge40 (by omega),
                    wireSlice_length p at'.val end'.val (by omega) hend_le]
                  omega
              · have hb0 : _root_.Link.byteAt (wireSlice p at'.val end'.val) 0 = kind.val := by
                  simpa [kind, List.getD_eq_getElem?_getD] using
                    wireSlice_byteAt p at'.val end'.val 0 (by omega) hend_le
                rwa [hb0]
            · have hkf : (_root_.Link.Nd.kindOf kind.val).isSome = false := by
                cases h : (_root_.Link.Nd.kindOf kind.val).isSome with
                | false => rfl
                | true => exact absurd h hks
              simp only [hkf, Bool.not_false, ↓reduceIte]
              refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, _, _, _, _, hchain, _⟩, hkind⟩ => ?_⟩
              have hpay : payload = wireSlice p 40 end'.val := by
                have hsp : (wire p).take end'.val = (wire p).take 40 ++ wireSlice p 40 end'.val := by
                  unfold wireSlice
                  have : end'.val = 40 + (end'.val - 40) := by omega
                  conv_lhs => rw [this, List.take_add]
                rw [← hend_nat, hsp] at hpkt
                exact (List.append_inj hpkt (by simp [hhlen]; omega)).2.symm
              have hb6 : _root_.Link.byteAt h 6 = next.val := by
                have h1 : _root_.Link.byteAt ((wire p).take end'.val) 6 = _root_.Link.byteAt h 6 := by
                  rw [hend_nat, hpkt]
                  simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show 6 < h.length by omega)]
                rw [← h1]
                simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                  List.getElem?_take_of_lt (show 6 < end'.val by omega), List.getElem?_map,
                  List.getElem?_eq_getElem (show 6 < p.val.length by omega), next]
              rw [hpay, hb6] at hchain
              obtain ⟨-, -, -, -, -, hicmp⟩ := hbwd _ icmp ip.extensionHeaders ip.securityOverhead route hchain
              rw [hicmp] at hkind
              have hb0 : _root_.Link.byteAt (wireSlice p at'.val end'.val) 0 = kind.val := by
                simpa [kind, List.getD_eq_getElem?_getD] using
                  wireSlice_byteAt p at'.val end'.val 0 (by omega) hend_le
              rw [hb0, hkf] at hkind; cases hkind

/-! ## Part 3: `ndwire.View`, `ndwire.read`, and `Link.Nd.Receives` -/

theorem own_place_in_loop_spec (own : Slice nd.Own) (address : U128) :
    ∀ (k : Nat) (at' : Usize), own.val.length - at'.val = k → at'.val ≤ own.val.length →
      ∃ idx, nd.own_place_in_loop own address at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ own.val.length ∧
        (∀ j, at'.val ≤ j → j < idx.val → (own.val.getD j nd.NO_OWN).address ≠ address) ∧
        (idx.val < own.val.length → (own.val.getD idx.val nd.NO_OWN).address = address) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have heq : at' = Slice.len own := UScalar.eq_of_val_eq (by scalar_tac)
    rw [nd.own_place_in_loop]
    simp only [heq, lt_irrefl, ↓reduceIte]
    exact ⟨Slice.len own, rfl, le_refl _, le_refl _, fun _ h1 h2 => by omega, fun h => by scalar_tac⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < Slice.len own := by scalar_tac
    have hlt_n : at'.val < own.val.length := by omega
    have hidx : Slice.index_usize own at' = ok (own.val.getD at'.val nd.NO_OWN) := by
      simp only [Slice.index_usize]
      rw [LinkStationSend.getD_eq _ _ _ hlt_n]
      simp [Slice.getElem?_Usize_eq, hlt_n]
    rw [nd.own_place_in_loop]
    simp only [hlt, ↓reduceIte, hidx, Std.bind_ok]
    by_cases he : (own.val.getD at'.val nd.NO_OWN).address = address
    · simp only [he, ↓reduceIte]
      exact ⟨at', rfl, le_refl _, by omega, fun _ h1 h2 => by omega, fun _ => he⟩
    · simp only [he, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by have := own.property; scalar_tac))
      have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hres, h1, h2, h3, h4⟩ := ih at1 (by omega) (by omega)
      refine ⟨idx, hres, by omega, h2, fun j hj1 hj2 => ?_, h4⟩
      by_cases hje : j = at'.val
      · subst hje; exact he
      · exact h3 j (by omega) hj2

theorem own_in_spec (own : Slice nd.Own) (address : U128) (state : nd.OwnState)
    (hnodup : (own.val.map (·.address)).Nodup) :
    nd.own_in own address state = ok (own.val.any fun o => o.address == address &&
      match o.state, state with
      | .Tentative, .Tentative => true
      | .Assigned, .Assigned => true
      | .Duplicate, .Duplicate => true
      | _, _ => false) := by
  unfold nd.own_in nd.own_place_in
  obtain ⟨idx, hidx, _, hle, hpre, hhit⟩ := own_place_in_loop_spec own address own.val.length 0#usize rfl (Nat.zero_le _)
  rw [hidx, Std.bind_ok]
  by_cases he : idx = Slice.len own
  · simp only [he, ↓reduceIte]
    have hnone : (own.val.any fun o => o.address == address &&
        match o.state, state with
        | .Tentative, .Tentative => true
        | .Assigned, .Assigned => true
        | .Duplicate, .Duplicate => true
        | _, _ => false) = false := by
      apply List.any_eq_false.mpr
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hne := hpre j (Nat.zero_le _) (by rw [he]; scalar_tac)
      rw [LinkStationSend.getD_eq _ _ _ hj] at hne
      simp [hne]
    rw [hnone]
  · simp only [he, ↓reduceIte]
    have hlt : idx.val < own.val.length := by
      have : idx.val ≠ own.val.length := fun e => he (UScalar.eq_of_val_eq e)
      omega
    have hget : Slice.index_usize own idx = ok own.val[idx.val] := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hlt]
    rw [hget, Std.bind_ok]
    have haddr : own.val[idx.val].address = address := by
      have := hhit hlt
      rwa [LinkStationSend.getD_eq _ _ _ hlt] at this
    have huniq : ∀ j (hj : j < own.val.length), own.val[j].address = address → j = idx.val := by
      intro j hj hja
      by_contra hne
      have hnd := List.nodup_iff_injective_getElem.mp hnodup
      have := @hnd ⟨j, by simpa using hj⟩ ⟨idx.val, by simpa using hlt⟩ (by simp [hja, haddr])
      exact hne (by simpa using this)
    have hmatch : ∀ (a b : nd.OwnState),
        (own.val.any fun o => o.address == address &&
          match o.state, b with
          | .Tentative, .Tentative => true
          | .Assigned, .Assigned => true
          | .Duplicate, .Duplicate => true
          | _, _ => false) =
        (match own.val[idx.val].state, b with
         | .Tentative, .Tentative => true
         | .Assigned, .Assigned => true
         | .Duplicate, .Duplicate => true
         | _, _ => false) := by
      intro _ b
      cases hval : (match own.val[idx.val].state, b with
         | .Tentative, .Tentative => true
         | .Assigned, .Assigned => true
         | .Duplicate, .Duplicate => true
         | _, _ => false)
      · apply List.any_eq_false.mpr
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        by_cases hja : own.val[j].address = address
        · have hj' := huniq j hj hja
          subst hj'
          simp [hja, hval]
        · simp [hja]
      · apply List.any_eq_true.mpr
        exact ⟨own.val[idx.val], List.getElem_mem hlt, by simp [haddr, hval]⟩
    rw [hmatch own.val[idx.val].state state]
    cases own.val[idx.val].state <;> cases state <;> rfl

theorem dest_place_in_loop_spec (dests : Slice nd.Dest6) (destination : U128) :
    ∀ (k : Nat) (at' : Usize), dests.val.length - at'.val = k → at'.val ≤ dests.val.length →
      ∃ idx, nd.dest_place_in_loop dests destination at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ dests.val.length ∧
        (∀ j, at'.val ≤ j → j < idx.val → (dests.val.getD j nd.NO_DEST6).destination ≠ destination) ∧
        (idx.val < dests.val.length → (dests.val.getD idx.val nd.NO_DEST6).destination = destination) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have heq : at' = Slice.len dests := UScalar.eq_of_val_eq (by scalar_tac)
    rw [nd.dest_place_in_loop]
    simp only [heq, lt_irrefl, ↓reduceIte]
    exact ⟨Slice.len dests, rfl, le_refl _, le_refl _, fun _ h1 h2 => by omega, fun h => by scalar_tac⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < Slice.len dests := by scalar_tac
    have hlt_n : at'.val < dests.val.length := by omega
    have hidx : Slice.index_usize dests at' = ok (dests.val.getD at'.val nd.NO_DEST6) := by
      simp only [Slice.index_usize]
      rw [LinkStationSend.getD_eq _ _ _ hlt_n]
      simp [Slice.getElem?_Usize_eq, hlt_n]
    rw [nd.dest_place_in_loop]
    simp only [hlt, ↓reduceIte, hidx, Std.bind_ok]
    by_cases he : (dests.val.getD at'.val nd.NO_DEST6).destination = destination
    · simp only [he, ↓reduceIte]
      exact ⟨at', rfl, le_refl _, by omega, fun _ h1 h2 => by omega, fun _ => he⟩
    · simp only [he, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by have := dests.property; scalar_tac))
      have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hres, h1, h2, h3, h4⟩ := ih at1 (by omega) (by omega)
      refine ⟨idx, hres, by omega, h2, fun j hj1 hj2 => ?_, h4⟩
      by_cases hje : j = at'.val
      · subst hje; exact he
      · exact h3 j (by omega) hj2

theorem first_hop_in_spec (dests : Slice nd.Dest6) (destination : U128) :
    ∃ hop, nd.first_hop_in dests destination = ok hop ∧
      hop = (if destination = 0#u128 then none
             else (dests.val.find? fun d => d.destination == destination).map (·.hop)) := by
  unfold nd.first_hop_in nd.dest_place_in
  by_cases hz : destination = 0#u128
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    obtain ⟨idx, hidx, _, hle, hpre, hhit⟩ :=
      dest_place_in_loop_spec dests destination dests.val.length 0#usize rfl (Nat.zero_le _)
    rw [hidx, Std.bind_ok]
    by_cases he : idx = Slice.len dests
    · simp only [he, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      have hfn : (dests.val.find? fun d => d.destination == destination) = none := by
        rw [List.find?_eq_none]
        intro d hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
        have hne := hpre j (Nat.zero_le _) (by rw [he]; scalar_tac)
        rw [LinkStationSend.getD_eq _ _ _ hj] at hne
        simp [hne]
      rw [hfn]; rfl
    · simp only [he, ↓reduceIte]
      have hlt : idx.val < dests.val.length := by
        have : idx.val ≠ dests.val.length := fun e => he (UScalar.eq_of_val_eq e)
        omega
      have hget : Slice.index_usize dests idx = ok dests.val[idx.val] := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hlt]
      rw [hget, Std.bind_ok]
      have haddr : dests.val[idx.val].destination = destination := by
        have := hhit hlt
        rwa [LinkStationSend.getD_eq _ _ _ hlt] at this
      have hfind : (dests.val.find? fun d => d.destination == destination) = some dests.val[idx.val] := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp [haddr], idx.val, hlt, rfl, fun j hj => ?_⟩
        have hne := hpre j (Nat.zero_le _) hj
        rw [LinkStationSend.getD_eq _ _ _ (by omega)] at hne
        simp [hne]
      rw [hfind]; exact ⟨some dests.val[idx.val].hop, rfl, rfl⟩

theorem router_in_loop_spec (routers : Slice nd.Router6) (address : U128)
    (k : Nat) (at' : Usize) (hk : routers.val.length - at'.val = k) (hle : at'.val ≤ routers.val.length) :
    nd.router_in_loop routers address at' =
      ok ((routers.val.drop at'.val).any fun r => r.address == address) := by
  induction k generalizing at' with
  | zero =>
    have heq : at'.val = routers.val.length := by omega
    rw [nd.router_in_loop]
    have hlt : ¬ at' < Slice.len routers := by intro h; scalar_tac
    simp only [hlt, ↓reduceIte, heq, List.drop_length, List.any_nil]
  | succ k ih =>
    have hlt : at'.val < routers.val.length := by omega
    have hlt_u : at' < Slice.len routers := by scalar_tac
    rw [nd.router_in_loop]
    simp only [hlt_u, ↓reduceIte]
    have hget : Slice.index_usize routers at' = ok routers.val[at'.val] := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hlt, getElem?_pos]; rfl
    rw [hget, Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt, List.any_cons]
    by_cases he : routers.val[at'.val].address = address
    · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
      change ok true = ok ((routers.val[at'.val].address == address) || _)
      congr 1; simp [he]
    · have hbeq : (routers.val[at'.val].address == address) = false := beq_false_of_ne he
      rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
      change _ = ok ((routers.val[at'.val].address == address) || _)
      rw [hbeq, Bool.false_or]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
      rw [hat1, Std.bind_ok]
      have := ih at1 (by omega) (by omega)
      simpa [hat1v'] using this

theorem router_in_spec (routers : Slice nd.Router6) (address : U128) :
    nd.router_in routers address =
      ok (address != 0#u128 && routers.val.any fun r => r.address == address) := by
  unfold nd.router_in
  by_cases hz : address = 0#u128
  · simp [hz]
  · have hnz : (address != 0#u128) = true := by simp [hz]
    simp only [hz, ↓reduceIte, hnz, Bool.true_and]
    simpa using router_in_loop_spec routers address routers.val.length 0#usize rfl (Nat.zero_le _)

theorem cache_is_router_in_loop_spec (cache : Slice nd.Neighbour6) (address : U128)
    (k : Nat) (at' : Usize) (hk : cache.val.length - at'.val = k) (hle : at'.val ≤ cache.val.length) :
    nd.cache_is_router_in_loop cache address at' =
      ok ((cache.val.drop at'.val).any fun n =>
        (decide (n.address = address) && decide (¬ n.failed = true)) &&
          match n.entry.router with | .No => false | .Yes => true) := by
  induction k generalizing at' with
  | zero =>
    have heq : at'.val = cache.val.length := by omega
    rw [nd.cache_is_router_in_loop]
    have hlt : ¬ at' < Slice.len cache := by intro h; scalar_tac
    simp only [hlt, ↓reduceIte, heq, List.drop_length, List.any_nil]
  | succ k ih =>
    have hlt : at'.val < cache.val.length := by omega
    have hlt_u : at' < Slice.len cache := by scalar_tac
    rw [nd.cache_is_router_in_loop]
    simp only [hlt_u, ↓reduceIte]
    have hget : Slice.index_usize cache at' = ok cache.val[at'.val] := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hlt, getElem?_pos]; rfl
    rw [hget, Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt, List.any_cons]
    obtain ⟨next, add, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have nextIndex : next.val = at'.val + 1 := by simpa using nextVal
    have tail := ih next (by omega) (by omega)
    rw [nextIndex] at tail
    cases hr : cache.val[at'.val].entry.router <;>
      by_cases hfailed : cache.val[at'.val].failed = true <;>
      by_cases heq : cache.val[at'.val].address = address <;>
      simp [hr, hfailed, heq, add, Std.bind_ok, tail] <;>
      first
      | exact Or.inl ⟨heq, Bool.eq_false_iff.mpr hfailed⟩
      | intro ha hf
        first
        | exact (heq ha).elim
        | exact Bool.noConfusion (hfailed.symm.trans hf)

theorem cache_is_router_in_spec (cache : Slice nd.Neighbour6) (address : U128) :
    nd.cache_is_router_in cache address =
      ok (address != 0#u128 && cache.val.any fun n =>
        (decide (n.address = address) && decide (¬ n.failed = true)) &&
          match n.entry.router with | .No => false | .Yes => true) := by
  unfold nd.cache_is_router_in
  by_cases hz : address = 0#u128
  · simp [hz]
  · have hnz : (address != 0#u128) = true := by simp [hz]
    simp only [hz, ↓reduceIte, hnz, Bool.true_and]
    simpa using cache_is_router_in_loop_spec cache address cache.val.length 0#usize rfl (Nat.zero_le _)

/-- `ndwire.View` for a `StateInv` state satisfies `LinkNdHeader.ReceiverCalls` with `q.nd.rx`. -/
theorem view_receiver_calls {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (ownSl : Slice nd.Own) (hownSl : ownSl.val = s.nd.own.val.take s.nd.own_len.val)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    let v : ndwire.View :=
      { max_mtu := nd.MAX_ETHERNET_MTU, own := ownSl, dests := s.nd.dests.to_slice,
        cache := s.nd.cache.to_slice, routers := s.nd.routers.to_slice }
    LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v (q.nd.rx s.now.val) ∧
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.configured_mtu v = ok (some nd.MAX_ETHERNET_MTU) ∧
    (q.nd.rx s.now.val).configuredMtu = none ∧
    (q.nd.rx s.now.val).WellFormed := by
  have hip : ∀ x : U128, LinkWire.ip6 x.val = ip6Of x := fun x => by
    rw [← LinkRfc.ip6At_beBytes]; rfl
  let v : ndwire.View :=
    { max_mtu := nd.MAX_ETHERNET_MTU, own := ownSl, dests := s.nd.dests.to_slice,
      cache := s.nd.cache.to_slice, routers := s.nd.routers.to_slice }
  have hvalid_eq : ∀ a : U128,
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.valid v a =
        ok ((q.nd.rx s.now.val).valid (LinkWire.ip6 a.val)) := by
    intro a
    unfold ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.valid
    rw [own_in_spec ownSl a .Assigned (by rw [hownSl]; exact inv.own_nodup), hownSl, hip]
    congr 1
    change _ = q.nd.assigned (ip6Of a)
    unfold _root_.Link.Calls.NdState.assigned
    rw [inv.own_eq]
    simp only [List.any_filterMap]
    refine List.any_congr rfl fun o => ?_
    cases o.state with
    | Tentative => simp
    | Assigned =>
      simp only [Option.isSome_some, Bool.true_and]
      by_cases he : o.address = a
      · subst he; simp
      · have hne : ip6Of o.address ≠ ip6Of a := fun e => he (ip6Of_inj e)
        simp [he, hne]
    | Duplicate => simp
  have htent_eq : ∀ a : U128,
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.tentative v a =
        ok ((q.nd.rx s.now.val).tentative (LinkWire.ip6 a.val)) := by
    intro a
    unfold ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.tentative
    rw [own_in_spec ownSl a .Tentative (by rw [hownSl]; exact inv.own_nodup), hownSl, hip]
    congr 1
    change _ = q.nd.tentative (ip6Of a)
    unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
    rw [inv.own_eq, Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, Bool.and_eq_true, Option.isSome_iff_exists,
      List.findSome?_eq_some_iff, List.mem_filterMap]
    constructor
    · rintro ⟨o, ho, haddr, hst⟩
      have ho_t : o.state = .Tentative := by cases hs : o.state <;> simp [hs] at hst; rfl
      refine ⟨⟨o.dad.sent.val, 0⟩, ?_⟩
      -- Show `findSome?` finds `some ⟨o.dad.sent.val, 0⟩`
      have hmem : (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩,
          none, none⟩ : _root_.Link.Nd.Host.OwnAddress) ∈
          (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none := by
        rw [List.mem_filterMap]; exact ⟨o, ho, by simp [ho_t]⟩
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
      have hnone : ∀ x ∈ l1, (if x.address = ip6Of a then
          match x.status with | .tentative d => some d | .assigned _ => none
        else none) = none := by
        intro x hx
        by_cases hxa : x.address = ip6Of a
        · exfalso
          have hxmem : x ∈ l1 ++ (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩,
              none, none⟩ : _root_.Link.Nd.Host.OwnAddress) :: l2 := by simp [hx]
          rw [← hsplit, List.mem_filterMap] at hxmem
          obtain ⟨ox, hox, hox_eq⟩ := hxmem
          have hox_addr : ox.address = a := by
            cases hoxs : ox.state <;> simp [hoxs] at hox_eq
            · rw [← hox_eq] at hxa; exact ip6Of_inj hxa
            · rw [← hox_eq] at hxa; exact ip6Of_inj hxa
          -- By `own_nodup`, `x` cannot appear before `o` in the mapped list!
          have hnodup_map : (((s.nd.own.val.take s.nd.own_len.val).filterMap (fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none : nd.Own → Option _root_.Link.Nd.Host.OwnAddress)).map (·.address)).Nodup := by
            have h1 := inv.own_nodup
            have hsub : ∀ (l : List nd.Own), (l.map nd.Own.address).Nodup →
                ((l.filterMap (fun o =>
                  match o.state with
                  | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
                  | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
                  | .Duplicate => none : nd.Own → Option _root_.Link.Nd.Host.OwnAddress)).map (·.address)).Nodup := by
              intro l hl
              induction l with
              | nil => simp
              | cons u us ihu =>
                simp only [List.map_cons, List.nodup_cons] at hl
                simp only [List.filterMap_cons]
                cases hu : u.state with
                | Duplicate => exact ihu hl.2
                | Tentative | Assigned =>
                  simp only [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ihu hl.2⟩
                  intro hmem'
                  rw [List.mem_map] at hmem'
                  obtain ⟨y, hy, hyaddr⟩ := hmem'
                  rw [List.mem_filterMap] at hy
                  obtain ⟨oy, hoy, hoyeq⟩ := hy
                  have : oy.address = u.address := by
                    cases hoys : oy.state <;> simp [hoys] at hoyeq
                    · rw [← hoyeq] at hyaddr; exact ip6Of_inj hyaddr
                    · rw [← hoyeq] at hyaddr; exact ip6Of_inj hyaddr
                  exact hl.1 (List.mem_map.mpr ⟨oy, hoy, this⟩)
            exact hsub _ h1
          rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnodup_map
          exact hnodup_map.2.2 x.address (List.mem_map.mpr ⟨x, hx, rfl⟩)
            (ip6Of o.address) (by simp) (hxa.trans (congrArg ip6Of haddr.symm))
        · simp only [hxa, ↓reduceIte]
      exact ⟨l1, _, l2, hsplit, by simp [haddr], hnone⟩
    · rintro ⟨d, l1, x, l2, hsplit, hx_res, -⟩
      have hxmem : x ∈ (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none := hsplit ▸ List.mem_append_right l1 List.mem_cons_self
      rw [List.mem_filterMap] at hxmem
      obtain ⟨o, ho, ho_eq⟩ := hxmem
      cases host : o.state <;> simp [host] at ho_eq
      · subst ho_eq
        simp only at hx_res
        split at hx_res
        · rename_i haddr
          exact ⟨o, ho, ip6Of_inj haddr, by simp [host]⟩
        · cases hx_res
      · subst ho_eq
        simp only at hx_res
        split at hx_res <;> cases hx_res
  refine ⟨?_, rfl, rfl, ?_⟩
  · exact
      { role := rfl
        valid := hvalid_eq
        proxied := fun _ => rfl
        tentative := htent_eq
        firstHop := fun d => by
          dsimp only [v]
          unfold ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.first_hop
            nd.first_hop_router_in
          obtain ⟨hop, hhop, hval⟩ := first_hop_in_spec s.nd.dests.to_slice d
          rw [hhop, Std.bind_ok]
          have hdest_eq : hop.map (fun x => LinkWire.ip6 x.val) = q.nd.dest (ip6Of d) := by
            rw [hval, inv.dests_eq]
            simp only [Array.val_to_slice]
            by_cases hz : d = 0#u128
            · subst hz
              simp only [↓reduceIte, Option.map_none]
              symm
              rw [Option.map_eq_none_iff, List.find?_eq_none]
              intro x _
              by_cases hx : x.destination = 0#u128
              · simp [hx]
              · have hne : ip6Of x.destination ≠ ip6Of 0#u128 := fun e => hx (ip6Of_inj e)
                simp [hx, hne]
            · simp only [hz, ↓reduceIte]
              have hpred : (fun x : nd.Dest6 => x.destination == d) =
                  (fun x : nd.Dest6 => x.destination != 0#u128 && decide (ip6Of x.destination = ip6Of d)) := by
                funext x
                by_cases hx : x.destination = d
                · subst hx; simp [hz]
                · have hne : ip6Of x.destination ≠ ip6Of d := fun e => hx (ip6Of_inj e)
                  simp [hx, hne]
              rw [hpred]
              cases s.nd.dests.val.find? (fun x => x.destination != 0#u128 && decide (ip6Of x.destination = ip6Of d)) with
              | none => rfl
              | some x => simp [hip]
          rw [hip]
          change ∃ res : Option U128, _ = ok res ∧ res.map (fun x => LinkWire.ip6 x.val) = q.nd.firstHopRouter s.now.val (ip6Of d)
          unfold _root_.Link.Calls.NdState.firstHopRouter
          rw [← hdest_eq]
          cases hop with
          | none => exact ⟨none, rfl, rfl⟩
          | some h =>
            simp only [Option.map_some]
            by_cases hself : h = d
            · subst hself
              exact ⟨none, by simp, by simp [hip]⟩
            · have hne_ip : LinkWire.ip6 h.val ≠ ip6Of d := by
                rw [hip]; exact fun e => hself (ip6Of_inj e)
              simp only [hself, ↓reduceIte, hne_ip, ne_eq, not_false_eq_true, true_and]
              rw [router_in_spec, cache_is_router_in_spec, Std.bind_ok, Std.bind_ok]
              have halive_eq : (q.nd.routers (LinkWire.ip6 h.val)).any (s.now.val < ·) =
                  (q.nd.routers (LinkWire.ip6 h.val)).isSome := by
                rw [hip, inv.routers_eq]
                cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of h)) with
                | none => rfl
                | some r =>
                  have hmem := List.mem_of_find?_eq_some hf
                  have hpred := List.find?_some hf
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpred
                  have hlt := hlive r hmem hpred.1
                  simp [hlt]
              have hrt_eq : (h != 0#u128 && s.nd.routers.to_slice.val.any fun r => r.address == h) =
                  (q.nd.routers (LinkWire.ip6 h.val)).isSome := by
                rw [hip, inv.routers_eq, Option.isSome_map, List.isSome_find?]
                simp only [Array.val_to_slice]
                by_cases hh0 : h = 0#u128
                · subst hh0
                  simp only [bne_self_eq_false, Bool.false_and]
                  symm; rw [List.any_eq_false]
                  intro r _
                  by_cases hr0 : r.address = 0#u128
                  · simp [hr0]
                  · have hne : ip6Of r.address ≠ ip6Of 0#u128 := fun e => hr0 (ip6Of_inj e)
                    simp [hr0, hne]
                · have hne0 : (h != 0#u128) = true := bne_iff_ne.mpr hh0
                  simp only [hne0, Bool.true_and]
                  refine List.any_congr rfl fun r => ?_
                  by_cases hr : r.address = h
                  · subst hr; simp [hh0]
                  · have hne : ip6Of r.address ≠ ip6Of h := fun e => hr (ip6Of_inj e)
                    simp [hr, hne]
              have hcr_eq : (h != 0#u128 && s.nd.cache.to_slice.val.any fun n =>
                  (decide (n.address = h) && decide (¬ n.failed = true)) &&
                    match n.entry.router with | .No => false | .Yes => true) =
                  (q.nd.cache (LinkWire.ip6 h.val)).any (·.isRouter) := by
                rw [hip, inv.cache_eq]
                simp only [Array.val_to_slice]
                by_cases hh0 : h = 0#u128
                · subst hh0
                  simp only [bne_self_eq_false, Bool.false_and]
                  have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
                    rw [List.find?_eq_none]
                    intro n _
                    by_cases hn0 : n.address = 0#u128
                    · simp [hn0]
                    · have hne : ip6Of n.address ≠ ip6Of 0#u128 := fun e => hn0 (ip6Of_inj e)
                      simp [hn0, hne]
                  rw [hf]; rfl
                · have hne0 : (h != 0#u128) = true := bne_iff_ne.mpr hh0
                  simp only [hne0, Bool.true_and]
                  cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of h)) with
                  | none =>
                    simp only [Option.bind_none, Option.any_none]
                    rw [List.any_eq_false]
                    intro n hn
                    have hno := (List.find?_eq_none.mp hf) n hn
                    by_cases hnh : n.address = h
                    · subst hnh; simp [hh0] at hno
                    · simp [hnh]
                  | some n =>
                    have hmem := List.mem_of_find?_eq_some hf
                    have hpred := List.find?_some hf
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpred
                    have hnh : n.address = h := ip6Of_inj hpred.2
                    have honly : ∀ n' ∈ s.nd.cache.val, n'.address = h → n' = n := by
                      intro n' hn' hEq
                      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hmem
                      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hn'
                      have hlen : s.nd.cache.val.length = 8 := s.nd.cache.property
                      have hieq : i1 = i2 := by
                        by_contra hne
                        exact inv.cache_nodup i1 i2 (by omega) (by omega) hne
                          s.nd.cache.val[i1] s.nd.cache.val[i2]
                          (by simp [hi1]) (by simp [hi2])
                          (by rw [hnh]; exact hh0) (by rw [hEq]; exact hh0)
                          (by rw [hnh, hEq])
                      subst hieq; rfl
                    have hno : n.failed = true ∨ n.entry.router = .No →
                        (s.nd.cache.val.any fun n =>
                          (decide (n.address = h) && decide (¬ n.failed = true)) &&
                    match n.entry.router with | .No => false | .Yes => true) = false := by
                      intro rejected
                      rw [List.any_eq_false]
                      intro n' hn'
                      by_cases hEq : n'.address = h
                      · rw [honly n' hn' hEq]
                        rcases rejected with failed | host
                        · simp [failed]
                        · simp [host]
                      · simp [hEq]
                    cases hfl : n.failed with
                    | true =>
                      simp only [Option.bind_some, hfl, ↓reduceIte, Option.any_none]
                      exact hno (Or.inl hfl)
                    | false =>
                      simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, Option.any_some, readEntry]
                      cases hr : n.entry.router with
                      | Yes =>
                        rw [List.any_eq_true]
                        exact ⟨n, hmem, by simp [hnh, hr, hfl]⟩
                      | No => simpa using hno (Or.inr hr)
              rw [halive_eq, hrt_eq, hcr_eq]
              cases ((q.nd.routers (LinkWire.ip6 h.val)).isSome || (q.nd.cache (LinkWire.ip6 h.val)).any (·.isRouter)) with
              | true => exact ⟨some h, by simp, by simp⟩
              | false => exact ⟨none, by simp, by simp⟩ }
  · -- `q.nd.rx.WellFormed`: valid/tentative are non-unspecified/non-loopback/non-multicast and disjoint
    have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown_mem : ∀ a, (q.nd.assigned a = true ∨ q.nd.tentative a = true) →
        ∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ ip6Of o.address = a ∧
          (o.state = .Assigned ∨ o.state = .Tentative) := by
      intro a ha
      rcases ha with hv | ht
      · unfold _root_.Link.Calls.NdState.assigned at hv
        rw [inv.own_eq, List.any_filterMap, List.any_eq_true] at hv
        obtain ⟨o, ho, hm⟩ := hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
        have hi_lt : i < s.nd.own_len.val := by
          have : i < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi
          omega
        have hi_arr : i < s.nd.own.val.length := by have := inv.own_len_le; omega
        have hget : s.nd.own.val[i]? = some s.nd.own.val[i] := List.getElem?_eq_getElem hi_arr
        rw [List.getElem_take] at hm
        cases hs : s.nd.own.val[i].state <;> simp [hs] at hm
        exact ⟨i, hi_lt, s.nd.own.val[i], hget, hm, Or.inl hs⟩
      · unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at ht
        rw [inv.own_eq, Option.isSome_iff_exists] at ht
        obtain ⟨d, hd⟩ := ht
        rw [List.findSome?_eq_some_iff] at hd
        obtain ⟨l1, x, l2, hsplit, hx_eq, -⟩ := hd
        have hxmem : x ∈ (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none := hsplit ▸ List.mem_append_right l1 List.mem_cons_self
        rw [List.mem_filterMap] at hxmem
        obtain ⟨o, ho, ho_eq⟩ := hxmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
        have hi_lt : i < s.nd.own_len.val := by
          have : i < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi
          omega
        have hi_arr : i < s.nd.own.val.length := by have := inv.own_len_le; omega
        have hget : s.nd.own.val[i]? = some s.nd.own.val[i] := List.getElem?_eq_getElem hi_arr
        rw [List.getElem_take] at ho_eq
        cases hs : s.nd.own.val[i].state <;> simp [hs] at ho_eq
        · subst ho_eq
          simp only at hx_eq
          split at hx_eq
          · rename_i haddr
            exact ⟨i, hi_lt, s.nd.own.val[i], hget, haddr, Or.inr hs⟩
          · cases hx_eq
        · subst ho_eq
          simp only at hx_eq
          split at hx_eq <;> cases hx_eq
    refine ⟨fun a ha => ?_, fun a ht => ?_⟩
    · simp only [_root_.Link.Calls.NdState.rx, Bool.or_false, Bool.or_eq_true] at ha
      obtain ⟨i, hi, o, ho, rfl, -⟩ := hown_mem a ha
      obtain ⟨h0, h1, hm⟩ := inv.own_nonzero i hi o ho
      rw [isUnspecified_ip6Of, isLoopback_ip6Of, isMulticast_ip6Of]
      have hm' : o.address.val / 1329227995784915872903807060280344576 ≠ 255 := by
        simpa [show (2 : Nat) ^ 120 = 1329227995784915872903807060280344576 by decide] using hm
      simp [h0, h1, hm']
    · simp only [_root_.Link.Calls.NdState.rx] at ht ⊢
      by_contra hv
      have hv' : q.nd.assigned a = true := by cases h : q.nd.assigned a <;> simp_all
      -- Both `assigned a` and `tentative a` hold -> two indices in `own` with same address & different state!
      unfold _root_.Link.Calls.NdState.assigned at hv'
      rw [inv.own_eq, List.any_filterMap, List.any_eq_true] at hv'
      obtain ⟨o1, ho1, hm1⟩ := hv'
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem ho1
      have hi1_arr : i1 < s.nd.own.val.length := by
        have : i1 < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi1
        omega
      rw [List.getElem_take] at hm1
      cases hs1 : s.nd.own.val[i1].state <;> simp [hs1] at hm1
      unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at ht
      rw [inv.own_eq, Option.isSome_iff_exists] at ht
      obtain ⟨d, hd⟩ := ht
      rw [List.findSome?_eq_some_iff] at hd
      obtain ⟨l1, x, l2, hsplit, hx_eq, -⟩ := hd
      have hxmem : x ∈ (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
          match o.state with
          | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
          | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
          | .Duplicate => none := hsplit ▸ List.mem_append_right l1 List.mem_cons_self
      rw [List.mem_filterMap] at hxmem
      obtain ⟨o2, ho2, ho2_eq⟩ := hxmem
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem ho2
      have hi2_arr : i2 < s.nd.own.val.length := by
        have : i2 < min s.nd.own_len.val s.nd.own.val.length := by simpa using hi2
        omega
      rw [List.getElem_take] at ho2_eq
      cases hs2 : s.nd.own.val[i2].state <;> simp [hs2] at ho2_eq
      · subst ho2_eq
        simp only at hx_eq
        split at hx_eq
        · rename_i hm2
          have heq_addr : (s.nd.own.val.take s.nd.own_len.val)[i1].address =
              (s.nd.own.val.take s.nd.own_len.val)[i2].address := by
            simp only [List.getElem_take]
            exact ip6Of_inj (hm1.trans hm2.symm)
          have hnd := List.nodup_iff_injective_getElem.mp inv.own_nodup
          have hi_eq := @hnd ⟨i1, by simpa using hi1⟩ ⟨i2, by simpa using hi2⟩
            (by simpa [List.getElem_take] using heq_addr)
          have hi12 : i1 = i2 := by simpa using hi_eq
          subst hi12
          rw [hs1] at hs2; cases hs2
        · cases hx_eq
      · subst ho2_eq
        simp only at hx_eq
        split at hx_eq <;> cases hx_eq

/-! ## Connecting `ndwire.read_with_mtu_loop` to `LinkNdDrive.received` -/

/-- Pure fold of `ndwire.gather` over a list of `ndp.Event`s. -/
def gatherOne (got : ndwire.Gathered) (ev : fictionet_proto_link.ndp.Event) : ndwire.Gathered :=
  match ev with
  | .Header h => { got with header := some h }
  | .Option opt =>
    match opt with
    | .SourceLinkLayer link => if got.slla.isNone then { got with slla := some link } else got
    | .TargetLinkLayer link => if got.tlla.isNone then { got with tlla := some link } else got
    | .Mtu mtu => { got with mtu := mtu }
    | .Unknown kind data =>
      if kind = fictionet_proto_link.ndp.option.NONCE ∧ got.nonce_start = 0#usize then
        { got with nonce_start := data.start, nonce_end := data.end }
      else got
    | _ => got
  | .End => got

theorem gather_eq (got : ndwire.Gathered) (ev : fictionet_proto_link.ndp.Event) :
    ndwire.gather got ev = ok (gatherOne got ev) := by
  cases ev with
  | Header h => rfl
  | End => rfl
  | Option opt =>
    cases opt with
    | SourceLinkLayer link =>
      unfold ndwire.gather gatherOne core.option.Option.is_none
      cases got.slla <;> rfl
    | TargetLinkLayer link =>
      unfold ndwire.gather gatherOne core.option.Option.is_none
      cases got.tlla <;> rfl
    | PrefixInformation _ => rfl
    | RedirectedHeader _ => rfl
    | Mtu mtu => rfl
    | Unknown kind data =>
      unfold ndwire.gather gatherOne
      dsimp only
      by_cases h : kind = fictionet_proto_link.ndp.option.NONCE ∧ got.nonce_start = 0#usize
      · simp [h]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte]

/-- An option other than a link-layer address leaves `slla` and `tlla` alone;
only an MTU option changes `mtu`. -/
theorem gatherOne_unknown (got : ndwire.Gathered) (k : U8) (d : fictionet_codec.parse.Span) :
    (gatherOne got (.Option (.Unknown k d))).slla = got.slla ∧
      (gatherOne got (.Option (.Unknown k d))).tlla = got.tlla ∧
      (gatherOne got (.Option (.Unknown k d))).mtu = got.mtu ∧
      (gatherOne got (.Option (.Unknown k d))).header = got.header := by
  unfold gatherOne; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Folding `gatherOne` over `Header H :: os.map Option` extracts `H`, `slla`, `tlla`, and `mtu`,
when every delivered MTU option is one Ethernet allows. -/
theorem gatherOne_fold_options (os : List fictionet_proto_link.ndp.NdOption) (icmp : List U8)
    (hrange : ∀ x ∈ _root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmp)),
      1280 ≤ x ∧ x ≤ 1500) :
    ∀ (got : ndwire.Gathered),
      let res := (os.map .Option).foldl gatherOne got
      res.header = got.header ∧
      res.slla.map macOf = (got.slla.map macOf <|>
        _root_.Link.Calls.slla (os.map (LinkNdOptionRead.meaning icmp))) ∧
      res.tlla.map macOf = (got.tlla.map macOf <|>
        _root_.Link.Calls.tlla (os.map (LinkNdOptionRead.meaning icmp))) ∧
      (if res.mtu = 0#u32 then none else some res.mtu.val) =
        (_root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmp))).foldl
          (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then some x else m)
          (if got.mtu = 0#u32 then none else some got.mtu.val) := by
  induction os with
  | nil =>
    intro got
    simp [_root_.Link.Calls.slla, _root_.Link.Calls.tlla, _root_.Link.Calls.mtus]
  | cons o os ih =>
    intro got
    simp only [List.map_cons, List.foldl_cons]
    have htail : ∀ x ∈ _root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmp)),
        1280 ≤ x ∧ x ≤ 1500 := by
      intro x hx
      apply hrange x
      unfold _root_.Link.Calls.mtus at hx ⊢
      rw [List.map_cons, List.filterMap_cons]
      split
      · exact hx
      · exact List.mem_cons_of_mem _ hx
    obtain ⟨hh, hs, ht, hm⟩ := ih htail (gatherOne got (.Option o))
    have hgh : (gatherOne got (.Option o)).header = got.header := by
      cases o <;> unfold gatherOne <;> dsimp only <;> (try split) <;> rfl
    have hh' : ((os.map .Option).foldl gatherOne (gatherOne got (.Option o))).header = got.header :=
      hh.trans hgh
    have hmac_eth : ∀ link : Std.Array U8 6#usize,
        _root_.Link.Nd.ethLinkAddr (link.val.map _root_.Link.ofWire) = some (macOf link) := by
      intro link
      unfold _root_.Link.Nd.ethLinkAddr
      have hl : (link.val.map _root_.Link.ofWire).length = 6 := by simp [link.property]
      simp only [hl, ↓reduceIte]
      congr 1
      apply Vector.ext; intro i hi
      have hlt : i < link.val.length := by rw [link.property]; exact hi
      simp only [macOf, _root_.Link.Eth.macAt, Vector.getElem_ofFn, Nat.zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
      rfl
    cases o with
    | SourceLinkLayer link =>
      refine ⟨hh', ?_, ?_, ?_⟩
      · rw [hs]
        cases hgs : got.slla <;>
          simp [gatherOne, hgs, _root_.Link.Calls.slla, LinkNdOptionRead.meaning, hmac_eth,
            OrElse.orElse, Option.orElse]
      · rw [ht]
        cases hgs : got.slla <;>
          simp [gatherOne, hgs, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning]
      · rw [hm]
        cases hgs : got.slla <;>
          simp [gatherOne, hgs, _root_.Link.Calls.mtus, LinkNdOptionRead.meaning]
    | TargetLinkLayer link =>
      refine ⟨hh', ?_, ?_, ?_⟩
      · rw [hs]
        cases hgt : got.tlla <;>
          simp [gatherOne, hgt, _root_.Link.Calls.slla, LinkNdOptionRead.meaning]
      · rw [ht]
        cases hgt : got.tlla <;>
          simp [gatherOne, hgt, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning, hmac_eth,
            OrElse.orElse, Option.orElse]
      · rw [hm]
        cases hgt : got.tlla <;>
          simp [gatherOne, hgt, _root_.Link.Calls.mtus, LinkNdOptionRead.meaning]
    | PrefixInformation _ =>
      refine ⟨hh', ?_, ?_, ?_⟩
      · simpa [gatherOne, _root_.Link.Calls.slla, LinkNdOptionRead.meaning] using hs
      · simpa [gatherOne, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning] using ht
      · exact hm
    | RedirectedHeader _ =>
      refine ⟨hh', ?_, ?_, ?_⟩
      · simpa [gatherOne, _root_.Link.Calls.slla, LinkNdOptionRead.meaning] using hs
      · simpa [gatherOne, _root_.Link.Calls.tlla, LinkNdOptionRead.meaning] using ht
      · exact hm
    | Mtu m =>
      refine ⟨hh', ?_, ?_, ?_⟩
      · have : (gatherOne got (.Option (.Mtu m))).slla = got.slla := rfl
        rw [hs, this]; simp [_root_.Link.Calls.slla, LinkNdOptionRead.meaning]
      · have : (gatherOne got (.Option (.Mtu m))).tlla = got.tlla := rfl
        rw [ht, this]; simp [_root_.Link.Calls.tlla, LinkNdOptionRead.meaning]
      · rw [hm]
        have hok : 1280 ≤ m.val ∧ m.val ≤ 1500 :=
          hrange m.val (by simp [_root_.Link.Calls.mtus, LinkNdOptionRead.meaning])
        have hnz : m ≠ 0#u32 := fun e => by rw [e] at hok; exact absurd hok.1 (by decide)
        unfold _root_.Link.Calls.mtus
        simp only [List.map_cons, List.filterMap_cons, LinkNdOptionRead.meaning, List.foldl_cons, gatherOne]
        simp [hok, hnz]
    | Unknown k d =>
      obtain ⟨us, ut, um, -⟩ := gatherOne_unknown got k d
      refine ⟨hh', ?_, ?_, ?_⟩
      · rw [hs, us]; simp [_root_.Link.Calls.slla, LinkNdOptionRead.meaning]
      · rw [ht, ut]; simp [_root_.Link.Calls.tlla, LinkNdOptionRead.meaning]
      · rw [hm, um]; simp [_root_.Link.Calls.mtus, LinkNdOptionRead.meaning]

/-- After folding `gatherOne` over options, the recorded nonce span is the one it started
with or the span of an unknown option in the list. -/
theorem gatherOne_fold_nonce (os : List fictionet_proto_link.ndp.NdOption) :
    ∀ (got : ndwire.Gathered),
      let res := (os.map .Option).foldl gatherOne got
      (res.nonce_start = got.nonce_start ∧ res.nonce_end = got.nonce_end) ∨
      ∃ k d, fictionet_proto_link.ndp.NdOption.Unknown k d ∈ os ∧
        res.nonce_start = d.start ∧ res.nonce_end = d.end := by
  induction os with
  | nil => intro got; exact Or.inl ⟨rfl, rfl⟩
  | cons o os ih =>
    intro got
    simp only [List.map_cons, List.foldl_cons]
    rcases ih (gatherOne got (.Option o)) with ⟨hs, he⟩ | ⟨k, d, hd, hs, he⟩
    · rw [hs, he]
      cases o with
      | Unknown k d =>
        unfold gatherOne; dsimp only
        split
        · exact Or.inr ⟨k, d, List.mem_cons_self, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      | SourceLinkLayer _ => left; unfold gatherOne; dsimp only; split <;> exact ⟨rfl, rfl⟩
      | TargetLinkLayer _ => left; unfold gatherOne; dsimp only; split <;> exact ⟨rfl, rfl⟩
      | _ => exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨k, d, List.mem_cons_of_mem _ hd, hs, he⟩

/-- Helper: `bind` on `Result` returning `ok`. -/
theorem bind_eq_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa [Std.bind] using h⟩
  | vis _ _ => simp [Std.bind] at h
  | div => simp [Std.bind] at h

/-- Forgetting the neighbour hint changes only the hint. -/
theorem forget_keeps (x : ArrayLink) (at' : Usize) (y : ArrayLink)
    (h : Link.forget_neighbour_hint Mem x at' = ok y) :
    y = { x with neighbour_hint := y.neighbour_hint } := by
  unfold Link.forget_neighbour_hint at h
  split at h
  · rw [← Result.ok_injective h]
  · rw [← Result.ok_injective h]

/-- One step of a counter below a bound. -/
theorem add_one_val (x y r : Usize) (hlt : x < y) (hr : x + 1#usize = ok r) : r.val = x.val + 1 := by
  obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac))
  rw [hv] at hr
  rw [← Result.ok_injective hr, hvv]
  rfl

/-- The loop of `set_ipv4_broadcasts` that clears cached broadcasts leaves the broadcast
table, its length and its capacity as they were. -/
theorem set_ipv4_broadcasts_loop_keeps : ∀ (k : Nat) m i i1 a t i2 t1 i3 len t2 i4 nh i5 i6 n t3 i7 i8 t4 i9 i10 i11 i12 i13 i14
    (at' : Usize) res, i4.val - at'.val = k →
    Link.set_ipv4_broadcasts_loop Mem m i i1 a t i2 t1 i3 len t2 i4 nh i5 i6 n t3 i7 i8 t4 i9 i10 i11
      i12 i13 i14 at' = ok res →
    res.2.2.2.2.2.2.1 = t1 ∧ res.2.2.2.2.2.2.2.2.1 = len ∧ res.2.2.2.2.2.2.2.1 = i3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m i i1 a t i2 t1 i3 len t2 i4 nh i5 i6 n t3 i7 i8 t4 i9 i10 i11 i12 i13 i14 at' res hk h
  rw [Link.set_ipv4_broadcasts_loop] at h
  split at h
  · rename_i hlt
    obtain ⟨sl, -, h⟩ := bind_eq_ok_iff h
    obtain ⟨n1, -, h⟩ := bind_eq_ok_iff h
    obtain ⟨b, -, h⟩ := bind_eq_ok_iff h
    split at h
    · obtain ⟨self, hself, h⟩ := bind_eq_ok_iff h
      have hs := forget_keeps _ _ _ hself
      obtain ⟨⟨s1, back⟩, -, h⟩ := bind_eq_ok_iff h
      obtain ⟨s2, -, h⟩ := bind_eq_ok_iff h
      obtain ⟨at1, hat1, h⟩ := bind_eq_ok_iff h
      have hv := add_one_val at' i4 at1 hlt hat1
      have e1 : self.ipv4_broadcasts = t1 := congrArg Link.ipv4_broadcasts hs
      have e2 : self.broadcasts_len = len := congrArg Link.broadcasts_len hs
      have e3 : self.broadcasts_capacity = i3 := congrArg Link.broadcasts_capacity hs
      have e4 : self.neighbours_used = i4 := congrArg Link.neighbours_used hs
      have := ih (i4.val - at1.val) (by have hlt' : at'.val < i4.val := hlt; omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [e4]) h
      rw [e1, e2, e3] at this
      exact this
    · obtain ⟨at1, hat1, h⟩ := bind_eq_ok_iff h
      have hv := add_one_val at' i4 at1 hlt hat1
      exact ih (i4.val - at1.val) (by have hlt' : at'.val < i4.val := hlt; omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl h
  · rw [← Result.ok_injective h]
    exact ⟨rfl, rfl, rfl⟩

/-- Writing `x` at the front of a longer list and taking `x.length` gives `x`. -/
theorem take_setSlice_zero {α : Type} (s x : List α) (h : x.length ≤ s.length) :
    (s.setSlice! 0 x).take x.length = x := by
  have hm : min x.length (s.length - 0) = x.length := by omega
  simp only [List.setSlice!, List.take_zero, List.nil_append, hm, Nat.zero_add, List.take_length]
  rw [List.take_append_of_le_length (by simp)]
  simp

/-- Setting the directed broadcasts keeps the first `broadcasts_capacity` of them, and the station
configuration with those agrees with the native table. -/
theorem set_ipv4_broadcasts_agrees (s next : ArrayLink) (cfg : _root_.Link.Station.Config)
    (broadcasts : Slice U32)
    (run : fictionet_layer_link.Link.set_ipv4_broadcasts Mem s broadcasts = ok next) :
    ArpBroadcastsAgree next
      { cfg with ipv4Broadcasts := (broadcasts.val.take s.broadcasts_capacity.val).map bytes4 } := by
  unfold fictionet_layer_link.Link.set_ipv4_broadcasts at run
  obtain ⟨len, hlen, run⟩ := bind_eq_ok_iff run
  obtain ⟨⟨sl, back⟩, has, run⟩ := bind_eq_ok_iff run
  obtain ⟨⟨s1, back1⟩, hidx, run⟩ := bind_eq_ok_iff run
  obtain ⟨s2, hs2, run⟩ := bind_eq_ok_iff run
  obtain ⟨s3, hs3, run⟩ := bind_eq_ok_iff run
  obtain ⟨res, hloop, run⟩ := bind_eq_ok_iff run
  obtain ⟨m, i1, i2, a, t1, i3, t2, i4, i5, t3, i6, nh, i7, i8, n, t4, i9, i10, t5, i11, i12, i13, i14,
    i15, i16⟩ := res
  obtain ⟨self1, htrim, run⟩ := bind_eq_ok_iff run
  obtain ⟨i17, -, run⟩ := bind_eq_ok_iff run
  have hnext := Result.ok_injective run
  obtain ⟨kt2, klen, -⟩ := set_ipv4_broadcasts_loop_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hloop
  unfold Link.trim_neighbours at htrim
  obtain ⟨_, -, htrim⟩ := bind_eq_ok_iff htrim
  obtain ⟨_, -, htrim⟩ := bind_eq_ok_iff htrim
  have hself := Result.ok_injective htrim
  -- The arithmetic and slice steps before the loop.
  have hlenv : len.val = min broadcasts.val.length s.broadcasts_capacity.val := by
    rw [← Result.ok_injective hlen]; simp
  rw [mem_addrs_mut] at has
  obtain ⟨⟨sl', back'⟩, has', hslv, hsll, hback⟩ :=
    LinkStationSend.ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec s.ipv4_broadcasts)
  rw [has'] at has
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective has)
  subst sl back
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at hidx
  have hle : len.val ≤ sl'.length := by
    by_contra hgt
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at hidx
    rw [if_neg (by scalar_tac)] at hidx
    simp at hidx
  obtain ⟨⟨s1', back1'⟩, hidx', hs1v, hs1l, hback1⟩ :=
    LinkStationSend.ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := len } sl' hle)
  rw [hidx'] at hidx
  obtain ⟨e3, e4⟩ := Prod.mk.inj (Result.ok_injective hidx)
  subst s1 back1
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at hs2
  obtain ⟨s2', hs2', hs2v, hs2l⟩ :=
    LinkStationSend.ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := len } broadcasts (by scalar_tac))
  rw [hs2'] at hs2
  have e5 := Result.ok_injective hs2
  subst s2
  obtain ⟨s3', hs3', e7⟩ :=
    LinkStationSend.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU32 s1' s2'
      (by rw [hs1l, hs2l]))
  subst s3'
  rw [hs3'] at hs3
  have e6 := Result.ok_injective hs3
  subst s3
  apply arpBroadcastsAgree_of_read
  unfold readArpBroadcasts
  rw [← hnext, ← hself]
  dsimp only
  rw [show t2 = _ from kt2, show i5 = len from klen]
  have hb1 : (back1' s2').val = sl'.val.setSlice! 0 s2'.val := hback1 s2'
  have hbl : (back1' s2').length = (4#usize).val := by
    simp [Slice.length, hb1, List.length_setSlice!, hslv]
  rw [hback _ hbl, hb1, hslv, hs2v]
  have hsl4 : sl'.val.length = 4 := by rw [hslv]; exact s.ipv4_broadcasts.property
  have hle' : len.val ≤ sl'.val.length := hle
  have htake : (broadcasts.val.slice 0 len.val).length = len.val := by
    simp [List.slice]; omega
  generalize hx : broadcasts.val.slice 0 len.val = x at htake ⊢
  have hfit : x.length ≤ s.ipv4_broadcasts.val.length := by
    rw [htake, s.ipv4_broadcasts.property]; omega
  rw [← htake, take_setSlice_zero _ _ hfit, ← hx]
  congr 1
  simp only [List.slice, List.drop_zero, Nat.sub_zero, hlenv]
  by_cases hc : broadcasts.val.length ≤ s.broadcasts_capacity.val
  · rw [Nat.min_eq_left hc, List.take_of_length_le hc, List.take_length]
  · rw [Nat.min_eq_right (by omega)]

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simp only [ok.injEq] at h; exact h

theorem ok_prod_inj {α β : Type} {a1 a2 : α} {b1 b2 : β}
    (h : (ok (a1, b1) : Result (α × β)) = ok (a2, b2)) : a1 = a2 ∧ b1 = b2 := by
  simp only [ok.injEq, Prod.mk.injEq] at h; exact h

private theorem let_pair_eq {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem let_triple_eq {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    (let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

/-- Every non-full `mbyte` step increases `total` by at most 1, preserves `receiver`,
only sets `done = true` together with `out = some (.Err _)`, and only produces
`.More` (never `.Last`) in `out`. -/
theorem mbyte_props {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s t : fictionet_proto_link.ndp.Message R) (b : U8)
    (h : LinkNdRun.mbyte inst s b = ok t) :
    t.total.val ≤ s.total.val + 1 ∧
    t.receiver = s.receiver ∧
    (LinkNdRun.Full s → t = s) ∧
    (s.done = false → s.out = none →
      ((t.done = false ∧ (t.out = none ∨ ∃ ev, t.out = some (.Ok (.More ev)))) ∨
       (t.done = true ∧ ∃ e, t.out = some (.Err e))) ∧ t.ended = s.ended) := by
  by_cases hf : LinkNdRun.Full s
  · rw [LinkNdRun.byte_full inst s b hf] at h
    have heq := (ok_inj h).symm; subst heq
    refine ⟨by omega, rfl, fun _ => rfl, fun hd ho => ?_⟩
    exact ⟨Or.inl ⟨hd, Or.inl ho⟩, rfl⟩
  · have hnf : s.done = false := by
      cases h1 : s.done
      · rfl
      · exact absurd (Or.inl h1) hf
    have hout : s.out = none := by
      cases h1 : s.out
      · rfl
      · exact absurd (Or.inr (by simp [h1])) hf
    unfold LinkNdRun.mbyte fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.byte at h
    rw [LinkNdRun.full_spec] at h
    simp only [hnf, hout, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Std.bind_ok] at h
    obtain ⟨⟨res, s1⟩, hadv, hres⟩ := bind_eq_ok_iff h
    -- Properties of `option_kind`, `option_length`, `option_body`, `finish_option`, `option_byte`, `header_byte`
    have h_okind : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_kind inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.out = u.out ∧ u'.ended = u.ended := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.option_kind at ho
      obtain ⟨f, _, ho⟩ := bind_eq_ok_iff ho
      dsimp only [lift] at ho; rw [Std.bind_ok] at ho
      obtain ⟨r0, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val =>
        obtain ⟨r1, _, ho⟩ := bind_eq_ok_iff ho
        obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
        cases cf1 with
        | Continue val1 => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | Break _ =>
          obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h_olen : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_length inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.out = u.out ∧ u'.ended = u.ended := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.option_length at ho
      obtain ⟨r0, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val =>
        obtain ⟨r1, _, ho⟩ := bind_eq_ok_iff ho
        obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
        cases cf1 with
        | Continue val1 =>
          obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | Break _ =>
          obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h_obody : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_body inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.out = u.out ∧ u'.ended = u.ended := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.option_body at ho
      obtain ⟨⟨r0, f⟩, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val => cases val <;> (obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h_fin : ∀ (u : fictionet_proto_link.ndp.Message R) opt r u',
        fictionet_proto_link.ndp.Message.finish_option inst u opt = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
        (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
      intro u opt r u' ho
      unfold fictionet_proto_link.ndp.Message.finish_option at ho
      obtain ⟨r0, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val =>
        rcases val with ⟨opt1, del⟩
        cases del with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          obtain ⟨-, rfl⟩ := ok_prod_inj ho
          exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
        | true =>
          simp only [↓reduceIte] at ho
          obtain ⟨-, rfl⟩ := ok_prod_inj ho
          exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    have h_ob : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_byte inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
        (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
      intro u r u' ho
      have h_after : ∀ (u1 : fictionet_proto_link.ndp.Message R) (r0 : core.result.Result Unit fictionet_proto_link.ndp.Error),
          u1.total = u.total → u1.receiver = u.receiver → u1.done = u.done → u1.out = u.out → u1.ended = u.ended →
          (do
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
            match cf with
            | .Continue _ =>
              let o ← lift (Usize.checked_add u1.option_have 1#usize)
              let r1 ← core.option.Option.ok_or o fictionet_proto_link.ndp.Error.Length
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | .Continue val =>
                if (val >= 2#usize) && (val = u1.option_size) then
                  let (r2, u2) ← fictionet_proto_link.ndp.Message.finish_option inst
                    { u1 with option_have := val } u1.option
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | .Continue _ => ok (core.result.Result.Ok (), u2)
                  | .Break residual =>
                    let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
                    ok (r3, u2)
                else ok (core.result.Result.Ok (), { u1 with option_have := val })
              | .Break residual =>
                let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
                ok (r2, u1)
            | .Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
              ok (r1, u1)) = ok (r, u') →
          u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
          (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
        intro u1 r0 ht hr hd hout1 hend1 hm
        obtain ⟨cf, _, hm⟩ := bind_eq_ok_iff hm
        cases cf with
        | Break _ =>
          obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht, hr, hd, hend1, Or.inl hout1⟩
        | Continue _ =>
          dsimp only [lift] at hm; rw [Std.bind_ok] at hm
          obtain ⟨r1, _, hm⟩ := bind_eq_ok_iff hm
          obtain ⟨cf1, _, hm⟩ := bind_eq_ok_iff hm
          cases cf1 with
          | Break _ =>
            obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht, hr, hd, hend1, Or.inl hout1⟩
          | Continue val =>
            by_cases hcond : ((val >= 2#usize) && (val = u1.option_size)) = true
            · simp only [hcond, ↓reduceIte] at hm
              obtain ⟨⟨r2, u2⟩, hfin, hm⟩ := bind_eq_ok_iff hm
              obtain ⟨ht2, hr2, hd2, hend2, ho2⟩ := h_fin _ _ _ _ hfin
              obtain ⟨cf2, _, hm⟩ := bind_eq_ok_iff hm
              cases cf2 with
              | Continue _ =>
                obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht2.trans ht, hr2.trans hr, hd2.trans hd,
                  hend2.trans hend1, ho2.imp (fun e => e.trans hout1) id⟩
              | Break _ =>
                obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm
                obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht2.trans ht, hr2.trans hr, hd2.trans hd,
                  hend2.trans hend1, ho2.imp (fun e => e.trans hout1) id⟩
            · simp only [hcond, ↓reduceIte] at hm
              obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht, hr, hd, hend1, Or.inl hout1⟩
      unfold fictionet_proto_link.ndp.Message.option_byte at ho
      cases hhv : u.option_have.val with
      | zero =>
        simp only [hhv] at ho
        obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
        obtain ⟨ht, hr, hd, hout1, hend1⟩ := h_okind u r0 u1 h1
        exact h_after u1 r0 ht hr hd hout1 hend1 ho
      | succ k =>
        cases k with
        | zero =>
          simp only [hhv] at ho
          obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
          obtain ⟨ht, hr, hd, hout1, hend1⟩ := h_olen u r0 u1 h1
          exact h_after u1 r0 ht hr hd hout1 hend1 ho
        | succ m =>
          simp only [hhv] at ho
          obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
          obtain ⟨ht, hr, hd, hout1, hend1⟩ := h_obody u r0 u1 h1
          exact h_after u1 r0 ht hr hd hout1 hend1 ho
    have h_hb : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.header_byte inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
        (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.header_byte at ho
      obtain ⟨⟨r0, f⟩, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      | Continue val =>
        cases val with
        | none => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
        | some hdr =>
          obtain ⟨⟨r1, u1⟩, hacc, ho⟩ := bind_eq_ok_iff ho
          have h_acc : u1.total = u.total ∧ u1.receiver = u.receiver ∧ u1.done = u.done ∧ u1.ended = u.ended ∧
              (u1.out = u.out ∨ ∃ ev, u1.out = some (.Ok (.More ev))) := by
            unfold fictionet_proto_link.ndp.Message.accept_header at hacc
            obtain ⟨r2, _, hacc⟩ := bind_eq_ok_iff hacc
            obtain ⟨cf2, _, hacc⟩ := bind_eq_ok_iff hacc
            cases cf2 with
            | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hacc; exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
            | Break _ =>
              obtain ⟨_, _, hacc⟩ := bind_eq_ok_iff hacc; obtain ⟨-, rfl⟩ := ok_prod_inj hacc; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
          obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
          cases cf1 with
          | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact h_acc
          | Break _ =>
            obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact h_acc
    have hadv_props : s1.total.val ≤ s.total.val + 1 ∧ s1.receiver = s.receiver ∧
        s1.done = false ∧ s1.ended = s.ended ∧ (s1.out = none ∨ ∃ ev, s1.out = some (.Ok (.More ev))) := by
      unfold fictionet_proto_link.ndp.Message.advance_byte at hadv
      obtain ⟨i, _, hadv⟩ := bind_eq_ok_iff hadv
      split at hadv
      · obtain ⟨-, rfl⟩ := ok_prod_inj hadv; exact ⟨by omega, rfl, hnf, rfl, Or.inl hout⟩
      · dsimp only [lift] at hadv; rw [Std.bind_ok] at hadv
        obtain ⟨r0, hr0, hadv⟩ := bind_eq_ok_iff hadv
        obtain ⟨cf, hcf, hadv⟩ := bind_eq_ok_iff hadv
        cases cf with
        | Break _ =>
          obtain ⟨_, _, hadv⟩ := bind_eq_ok_iff hadv
          obtain ⟨-, rfl⟩ := ok_prod_inj hadv; exact ⟨by omega, rfl, hnf, rfl, Or.inl hout⟩
        | Continue val =>
          have hval : val.val = s.total.val + 1 := by
            cases hca : Usize.checked_add s.total 1#usize with
            | none =>
              simp [hca, core.option.Option.ok_or] at hr0
              rw [← hr0] at hcf; simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            | some v =>
              have hc := Usize.checked_add_bv_spec s.total 1#usize
              rw [hca] at hc hr0
              simp [core.option.Option.ok_or] at hr0
              rw [← hr0] at hcf; simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              subst hcf; simp at hc; exact hc.2.1
          obtain ⟨p0, _, hadv⟩ := bind_eq_ok_iff hadv
          obtain ⟨⟨_, i1, _⟩, _, hadv⟩ := bind_eq_ok_iff hadv
          split at hadv
          · obtain ⟨ht, hr, hd, hend, ho⟩ := h_ob _ _ _ hadv
            exact ⟨by rw [ht, hval], hr, hd.trans hnf, hend, ho.imp (fun e => e.trans hout) id⟩
          · obtain ⟨ht, hr, hd, hend, ho⟩ := h_hb _ _ _ hadv
            exact ⟨by rw [ht, hval], hr, hd.trans hnf, hend, ho.imp (fun e => e.trans hout) id⟩
    cases res with
    | Ok _ =>
      have ht := ok_inj hres; subst ht
      exact ⟨hadv_props.1, hadv_props.2.1, fun h => absurd h hf,
        fun _ _ => ⟨Or.inl ⟨hadv_props.2.2.1, hadv_props.2.2.2.2⟩, hadv_props.2.2.2.1⟩⟩
    | Err e =>
      have ht := ok_inj hres; subst ht
      exact ⟨hadv_props.1, hadv_props.2.1, fun h => absurd h hf,
        fun _ _ => ⟨Or.inr ⟨rfl, e, rfl⟩, hadv_props.2.2.2.1⟩⟩

theorem feed_total_le {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (l : List U8) : ∀ (s t : fictionet_proto_link.ndp.Message R),
    LinkNdRun.feed inst s l = ok t → t.total.val ≤ s.total.val + l.length := by
  induction l with
  | nil =>
    intro s t h; simp only [LinkNdRun.feed, ok.injEq] at h; subst h; omega
  | cons b l ih =>
    intro s t h
    rw [LinkNdRun.feed_cons] at h
    obtain ⟨m, hm, hrest⟩ := bind_eq_ok_iff h
    have h1 := (mbyte_props inst s m b hm).1
    have h2 := ih m t hrest
    simp only [List.length_cons]; omega

/-- If `feed` consumes `l` and advances `total` by exactly `l.length`, every strict
prefix was not full, so `l.foldl (LinkNdDrive.step inst)` agrees with `feed`. -/
theorem feed_exact_drive {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (l : List U8) : ∀ (evs : List fictionet_proto_link.ndp.Event) (s t : fictionet_proto_link.ndp.Message R),
    LinkNdRun.feed inst s l = ok t → s.done = false → s.out = none →
    t.total.val = s.total.val + l.length →
    l.foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
      match t.out with
      | none => ok (.ok (evs, t))
      | some (.Ok (.More ev)) => ok (.ok (evs ++ [ev], { t with out := none }))
      | some (.Ok (.Last ev)) => ok (.ok (evs ++ [ev], { t with out := none }))
      | some (.Err e) => ok (.error e) := by
  induction l with
  | nil =>
    intro evs s t h _ ho _
    simp only [LinkNdRun.feed, ok.injEq] at h; subst h
    simp [ho]
  | cons b l ih =>
    intro evs s t h hsd hso htot
    rw [LinkNdRun.feed_cons] at h
    obtain ⟨m, hm, hrest⟩ := bind_eq_ok_iff h
    have hp := mbyte_props inst s m b hm
    have hle_rest := feed_total_le inst l m t hrest
    simp only [List.length_cons] at htot
    have hm_tot : m.total.val = s.total.val + 1 := by omega
    have hrest_tot : t.total.val = m.total.val + l.length := by omega
    cases l with
    | nil =>
      simp only [LinkNdRun.feed, ok.injEq] at hrest; subst hrest
      simp only [List.foldl_cons, List.foldl_nil]
      rcases hp.2.2.2 hsd hso with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
      · rw [LinkNdDrive.step_quiet inst evs s m b hm hmd hmo]
        simp [hmo]
      · rw [LinkNdDrive.step_more inst evs s m b ev hm hmo]
        simp [hmo]
      · rw [LinkNdDrive.step_refuse inst evs s m b e hm hmo]
        simp [hmo]
    | cons b2 l2 =>
      -- `m` cannot be full, otherwise `feed_full` would freeze `total`
      have hmnf : ¬ LinkNdRun.Full m := by
        intro hfm
        rw [LinkNdRun.feed_full inst m (b2 :: l2) hfm] at hrest
        have heq := (ok_inj hrest).symm; subst heq
        simp only [List.length_cons] at hrest_tot; omega
      have hmd : m.done = false := by
        cases h1 : m.done
        · rfl
        · exact absurd (Or.inl h1) hmnf
      have hmo : m.out = none := by
        cases h1 : m.out
        · rfl
        · exact absurd (Or.inr (by simp [h1])) hmnf
      simp only [List.foldl_cons, LinkNdDrive.step_quiet inst evs s m b hm hmd hmo]
      exact ih evs m t hrest hmd hmo hrest_tot

/-- `run_header` advances `total` by `n.val` whenever it returns `some n`. -/
theorem run_header_total {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s u : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (n : Usize)
    (h : fictionet_proto_link.ndp.Message.run_header inst s bytes = ok (some n, u)) :
    u.total.val = s.total.val + n.val ∧ u.done = s.done ∧ u.receiver = s.receiver := by
  unfold fictionet_proto_link.ndp.Message.run_header at h
  obtain ⟨o, _, h⟩ := bind_eq_ok_iff h
  cases o with
  | none => exact absurd (ok_prod_inj h).1 (by simp)
  | some p =>
    rcases p with ⟨r, size⟩
    cases r with
    | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
    | Ok o1 =>
      cases o1 with
      | none => exact absurd (ok_prod_inj h).1 (by simp)
      | some hdr =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok_iff h
        cases r1 with
        | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
        | Ok _ =>
          dsimp only [lift] at h; rw [Std.bind_ok] at h
          cases hca : Usize.checked_add s.total size with
          | none => simp only [hca] at h; exact absurd (ok_prod_inj h).1 (by simp)
          | some total =>
            simp only [hca, Std.bind_ok] at h
            obtain ⟨im, _, h⟩ := bind_eq_ok_iff h
            split at h
            · exact absurd (ok_prod_inj h).1 (by simp)
            · obtain ⟨o3, _, h⟩ := bind_eq_ok_iff h
              cases o3 with
              | none => exact absurd (ok_prod_inj h).1 (by simp)
              | some whole =>
                obtain ⟨⟨_, i1⟩, _, h⟩ := bind_eq_ok_iff h
                obtain ⟨hsn, rfl⟩ := ok_prod_inj h
                have hsz : size = n := Option.some.inj hsn
                subst hsz
                have hc := Usize.checked_add_bv_spec s.total size
                rw [hca] at hc
                exact ⟨hc.2.1, rfl, rfl⟩

/-- `run_option` advances `total` by `n.val` whenever it returns `some n`. -/
theorem run_option_total {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s u : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (n : Usize)
    (h : fictionet_proto_link.ndp.Message.run_option inst s bytes = ok (some n, u)) :
    u.total.val = s.total.val + n.val ∧ u.done = s.done ∧ u.receiver = s.receiver := by
  unfold fictionet_proto_link.ndp.Message.run_option at h
  dsimp only at h
  split at h
  · exact absurd (ok_prod_inj h).1 (by simp)
  · obtain ⟨_, _, h⟩ := bind_eq_ok_iff h
    obtain ⟨_, _, h⟩ := bind_eq_ok_iff h
    obtain ⟨r, _, h⟩ := bind_eq_ok_iff h
    cases r with
    | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
    | Ok _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok_iff h
      cases r1 with
      | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
      | Ok p =>
        rcases p with ⟨opt, size⟩
        change (if size < 8#usize then _ else _) = _ at h
        by_cases hsz : size < 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsz)] at h
          exact absurd (ok_prod_inj h).1 (by simp)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsz)] at h
          simp only [lift] at h
          cases hca : Usize.checked_add s.total size with
          | none => simp [hca] at h
          | some total =>
            simp only [hca, Std.bind_ok] at h
            obtain ⟨im, _, h⟩ := bind_eq_ok_iff h
            split at h
            · exact absurd (ok_prod_inj h).1 (by simp)
            · obtain ⟨o3, _, h⟩ := bind_eq_ok_iff h
              cases o3 with
              | none => exact absurd (ok_prod_inj h).1 (by simp)
              | some whole =>
                obtain ⟨o4, _, h⟩ := bind_eq_ok_iff h
                cases o4 with
                | none => exact absurd (ok_prod_inj h).1 (by simp)
                | some body =>
                  obtain ⟨fl, _, h⟩ := bind_eq_ok_iff h
                  obtain ⟨o5, _, h⟩ := bind_eq_ok_iff h
                  cases o5 with
                  | none => exact absurd (ok_prod_inj h).1 (by simp)
                  | some fields =>
                    obtain ⟨o6, _, h⟩ := bind_eq_ok_iff h
                    cases o6 with
                    | none => exact absurd (ok_prod_inj h).1 (by simp)
                    | some r2 =>
                      cases r2 with
                      | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
                      | Ok opt1 =>
                        obtain ⟨r3, _, h⟩ := bind_eq_ok_iff h
                        cases r3 with
                        | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
                        | Ok p2 =>
                          rcases p2 with ⟨opt2, del⟩
                          obtain ⟨⟨_, i1⟩, _, h⟩ := bind_eq_ok_iff h
                          cases del with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at h
                            obtain ⟨hsn, rfl⟩ := ok_prod_inj h
                            have hsz : size = n := Option.some.inj hsn; subst hsz
                            have hc := Usize.checked_add_bv_spec s.total size
                            rw [hca] at hc; exact ⟨hc.2.1, rfl, rfl⟩
                          | true =>
                            simp only [↓reduceIte] at h
                            obtain ⟨hsn, rfl⟩ := ok_prod_inj h
                            have hsz : size = n := Option.some.inj hsn; subst hsz
                            have hc := Usize.checked_add_bv_spec s.total size
                            rw [hca] at hc; exact ⟨hc.2.1, rfl, rfl⟩

/-- `run_loop` advances `total` by `n.val - taken.val`. -/
theorem run_loop_total {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (rx : _root_.Link.Nd.Receiver) (bytes : Slice U8) :
    ∀ (m : Nat) (u : fictionet_proto_link.ndp.Message R) (taken : Usize),
      bytes.val.length - taken.val = m → taken.val ≤ bytes.val.length →
      (∀ v, u.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx) →
      LinkNdRun.Answers inst u.receiver →
      ∃ n t, fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u bytes taken =
          ok (n, t) ∧
        taken.val ≤ n.val ∧ n.val ≤ bytes.val.length ∧
        LinkNdRun.feed inst u ((bytes.val.drop taken.val).take (n.val - taken.val)) = ok t ∧
        t.total.val = u.total.val + (n.val - taken.val) ∧
        t.receiver = u.receiver := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u taken hm hle hrx hans
  rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop, LinkNdRun.full_spec]
  cases hfull : (u.done || u.out.isSome)
  swap
  · exact ⟨taken, u, by simp, le_refl _, hle, by simp [LinkNdRun.feed], by omega, rfl⟩
  have hnf : u.done = false := by simp at hfull; exact hfull.1
  have hout : u.out = none := by
    simp at hfull; cases h : u.out with | none => rfl | some _ => simp [h] at hfull
  have hrest : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
      { start := taken } = ok (some (bytes.drop taken)) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      show taken ≤ bytes.length by scalar_tac]
  have hdrop : (bytes.drop taken).val = bytes.val.drop taken.val := by simp [Slice.drop]
  have step_cont : ∀ (size : Usize) (u' : fictionet_proto_link.ndp.Message R),
      0 < size.val → size.val ≤ (bytes.drop taken).val.length →
      LinkNdRun.feed inst u ((bytes.drop taken).val.take size.val) = ok u' →
      u'.total.val = u.total.val + size.val → u'.receiver = u.receiver →
      ∃ t1 : Usize, taken + size = ok t1 ∧
      ∃ n t, fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u' bytes t1 =
          ok (n, t) ∧
        taken.val ≤ n.val ∧ n.val ≤ bytes.val.length ∧
        LinkNdRun.feed inst u ((bytes.val.drop taken.val).take (n.val - taken.val)) = ok t ∧
        t.total.val = u.total.val + (n.val - taken.val) ∧
        t.receiver = u.receiver := by
    intro size u' hpos hlen hf htot hr
    rw [hdrop] at hlen hf
    simp only [List.length_drop] at hlen
    obtain ⟨t1, ht1, ht1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := taken) (y := size) (by have := bytes.property; scalar_tac))
    obtain ⟨n, t, hrun, hn1, hn2, hfn, htn, hrn⟩ :=
      ih (bytes.val.length - t1.val) (by omega) u' t1 rfl (by omega) (hr ▸ hrx) (hr ▸ hans)
    refine ⟨t1, ht1, n, t, hrun, by omega, hn2, ?_, by omega, hrn.trans hr⟩
    have hsplit : (bytes.val.drop taken.val).take (n.val - taken.val) =
        (bytes.val.drop taken.val).take size.val ++
        (bytes.val.drop t1.val).take (n.val - t1.val) := by
      have : n.val - taken.val = size.val + (n.val - t1.val) := by omega
      rw [this, List.take_add, List.drop_drop, ht1v]
    rw [hsplit, LinkNdRun.feed_append, hf, bind_ok, hfn]
  by_cases hhd : u.header_done
  · by_cases hhave : u.option_have = 0#usize
    · obtain ⟨o, u', hro, hnone, hsome⟩ :=
        LinkNdRun.run_option_spec inst u (bytes.drop taken) hans hnf hout hhd hhave
      cases o with
      | none =>
        have hu := hnone rfl; subst hu
        exact ⟨taken, u', by simp [hrest, hhd, hhave, hro], le_refl _, hle,
          by simp [LinkNdRun.feed], by omega, rfl⟩
      | some size =>
        obtain ⟨hpos, hlen, hf, ⟨-, hr, -⟩⟩ := hsome size rfl
        have htot := (run_option_total inst u u' (bytes.drop taken) size hro).1
        obtain ⟨t1, ht1, n, t, hrun, h1, h2, h3, h4, h5⟩ := step_cont size u' hpos hlen hf htot hr
        exact ⟨n, t, by simp [hrest, hhd, hhave, hro, ht1, hrun], h1, h2, h3, h4, h5⟩
    · exact ⟨taken, u, by simp [hrest, hhd, hhave], le_refl _, hle,
        by simp [LinkNdRun.feed], by omega, rfl⟩
  · have hhd' : u.header_done = false := by simpa using hhd
    cases hfix : u.fixed with
    | Start =>
      obtain ⟨o, u', hro, hnone, hsome⟩ :=
        LinkNdRun.run_header_spec inst rx u (bytes.drop taken) hrx hnf hout hhd' hfix
      cases o with
      | none =>
        have hu := hnone rfl; subst hu
        exact ⟨taken, u', by simp [hrest, hhd', hfix, hro,
          fictionet_proto_link.ndp.fixed.Fixed.is_start], le_refl _, hle,
          by simp [LinkNdRun.feed], by omega, rfl⟩
      | some size =>
        obtain ⟨hpos, hlen, hf, -, hr⟩ := hsome size rfl
        have htot := (run_header_total inst u u' (bytes.drop taken) size hro).1
        obtain ⟨t1, ht1, n, t, hrun, h1, h2, h3, h4, h5⟩ := step_cont size u' hpos hlen hf htot hr
        exact ⟨n, t, by simp [hrest, hhd', hfix, hro, ht1, hrun,
          fictionet_proto_link.ndp.fixed.Fixed.is_start], h1, h2, h3, h4, h5⟩
    | Body _ _ =>
      exact ⟨taken, u, by simp [hrest, hhd', hfix,
        fictionet_proto_link.ndp.fixed.Fixed.is_start], le_refl _, hle,
        by simp [LinkNdRun.feed], by omega, rfl⟩

/-- If `mbyte inst s b = ok t` with `s.done = false`, `s.out = none`, and `s.total.val < LinkNdRun.MAX`,
then `t.total.val = s.total.val + 1`. -/
theorem mbyte_total_eq {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s t : fictionet_proto_link.ndp.Message R) (b : U8)
    (h : LinkNdRun.mbyte inst s b = ok t)
    (hsd : s.done = false) (hso : s.out = none) (hlt : s.total.val < LinkNdRun.MAX) :
    t.total.val = s.total.val + 1 := by
  have h1 := mbyte_props inst s t b h
  unfold LinkNdRun.mbyte fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.byte at h
  rw [LinkNdRun.full_spec] at h
  simp only [hsd, hso, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok] at h
  obtain ⟨⟨res, s1⟩, hadv, hres⟩ := bind_eq_ok_iff h
  have ht_eq : t.total = s1.total := by cases res <;> (have ht := ok_inj hres; subst ht; rfl)
  rw [ht_eq]
  unfold fictionet_proto_link.ndp.Message.advance_byte at hadv
  rw [LinkNdRun.max_message, Std.bind_ok] at hadv
  have hnotge : ¬ (s.total ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    intro hge
    have hmv := LinkNdRun.max_message_val
    have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val ≤ s.total.val := by scalar_tac
    omega
  simp only [hnotge, ↓reduceIte] at hadv
  dsimp only [lift] at hadv; rw [Std.bind_ok] at hadv
  have hca_ok : ∃ v, Usize.checked_add s.total 1#usize = some v ∧ v.val = s.total.val + 1 := by
    have hc := Usize.checked_add_bv_spec s.total 1#usize
    cases hca : Usize.checked_add s.total 1#usize with
    | none =>
      rw [hca] at hc; simp at hc
      have hmax_lt : LinkNdRun.MAX ≤ Usize.max := by
        unfold LinkNdRun.MAX
        cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.rMax, Usize.numBits,
          UScalar.max, UScalar.size, UScalarTy.numBits, *]
      omega
    | some v =>
      rw [hca] at hc; exact ⟨v, rfl, by simp at hc; exact hc.2.1⟩
  obtain ⟨val, hca, hval⟩ := hca_ok
  rw [hca] at hadv
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hadv
  obtain ⟨p0, _, hadv⟩ := bind_eq_ok_iff hadv
  obtain ⟨⟨_, i1, _⟩, _, hadv⟩ := bind_eq_ok_iff hadv
  -- Neither `option_byte` nor `header_byte` modifies `total`!
  have h_ob_tot : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
      fictionet_proto_link.ndp.Message.option_byte inst u b = ok (r, u') → u'.total = u.total := by
    intro u r u' ho
    -- Re-use the same observation: every branch in `option_byte` preserves `total`
    have h_okind : ∀ (x : fictionet_proto_link.ndp.Message R) r1 x1,
        fictionet_proto_link.ndp.Message.option_kind inst x b = ok (r1, x1) → x1.total = x.total := by
      intro x r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.option_kind at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; dsimp only [lift] at hk; rw [Std.bind_ok] at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue _ =>
        obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf1, _, hk⟩ := bind_eq_ok_iff hk
        cases cf1 with
        | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
        | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_olen : ∀ (x : fictionet_proto_link.ndp.Message R) r1 x1,
        fictionet_proto_link.ndp.Message.option_length inst x b = ok (r1, x1) → x1.total = x.total := by
      intro x r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.option_length at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue _ =>
        obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf1, _, hk⟩ := bind_eq_ok_iff hk
        cases cf1 with
        | Continue _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
        | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_obody : ∀ (x : fictionet_proto_link.ndp.Message R) r1 x1,
        fictionet_proto_link.ndp.Message.option_body inst x b = ok (r1, x1) → x1.total = x.total := by
      intro x r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.option_body at hk
      obtain ⟨⟨_, _⟩, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue v => cases v <;> (obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl)
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_fin : ∀ (x : fictionet_proto_link.ndp.Message R) opt r1 x1,
        fictionet_proto_link.ndp.Message.finish_option inst x opt = ok (r1, x1) → x1.total = x.total := by
      intro x opt r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.finish_option at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue v =>
        rcases v with ⟨_, del⟩
        cases del with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
        | true => simp only [↓reduceIte] at hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_after : ∀ (u1 : fictionet_proto_link.ndp.Message R) (r0 : core.result.Result Unit fictionet_proto_link.ndp.Error),
        u1.total = u.total →
        (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
          match cf with
          | .Continue _ =>
            let o ← lift (Usize.checked_add u1.option_have 1#usize)
            let r1 ← core.option.Option.ok_or o fictionet_proto_link.ndp.Error.Length
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val =>
              if (val >= 2#usize) && (val = u1.option_size) then
                let (r2, u2) ← fictionet_proto_link.ndp.Message.finish_option inst
                  { u1 with option_have := val } u1.option
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | .Continue _ => ok (core.result.Result.Ok (), u2)
                | .Break residual =>
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
                  ok (r3, u2)
              else ok (core.result.Result.Ok (), { u1 with option_have := val })
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
              ok (r2, u1)
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
            ok (r1, u1)) = ok (r, u') → u'.total = u.total := by
      intro u1 r0 ht hm
      obtain ⟨cf, _, hm⟩ := bind_eq_ok_iff hm
      cases cf with
      | Break _ => obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ht
      | Continue _ =>
        dsimp only [lift] at hm; rw [Std.bind_ok] at hm
        obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨cf1, _, hm⟩ := bind_eq_ok_iff hm
        cases cf1 with
        | Break _ => obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ht
        | Continue val =>
          by_cases hcond : ((val >= 2#usize) && (val = u1.option_size)) = true
          · simp only [hcond, ↓reduceIte] at hm
            obtain ⟨⟨_, u2⟩, hfin, hm⟩ := bind_eq_ok_iff hm
            obtain ⟨cf2, _, hm⟩ := bind_eq_ok_iff hm
            cases cf2 with
            | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact (h_fin _ _ _ _ hfin).trans ht
            | Break _ => obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact (h_fin _ _ _ _ hfin).trans ht
          · simp only [hcond, ↓reduceIte] at hm
            obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ht
    unfold fictionet_proto_link.ndp.Message.option_byte at ho
    cases hhv : u.option_have.val with
    | zero =>
      simp only [hhv] at ho; obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
      exact h_after u1 r0 (h_okind u r0 u1 h1) ho
    | succ k =>
      cases k with
      | zero =>
        simp only [hhv] at ho; obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
        exact h_after u1 r0 (h_olen u r0 u1 h1) ho
      | succ m =>
        simp only [hhv] at ho; obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
        exact h_after u1 r0 (h_obody u r0 u1 h1) ho
  have h_hb_tot : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
      fictionet_proto_link.ndp.Message.header_byte inst u b = ok (r, u') → u'.total = u.total := by
    intro u r u' ho
    unfold fictionet_proto_link.ndp.Message.header_byte at ho
    obtain ⟨⟨_, _⟩, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
    cases cf with
    | Break _ => obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; rfl
    | Continue v =>
      cases v with
      | none => obtain ⟨-, rfl⟩ := ok_prod_inj ho; rfl
      | some hdr =>
        obtain ⟨⟨_, u1⟩, hacc, ho⟩ := bind_eq_ok_iff ho
        have hacc_t : u1.total = u.total := by
          unfold fictionet_proto_link.ndp.Message.accept_header at hacc
          obtain ⟨_, _, hacc⟩ := bind_eq_ok_iff hacc; obtain ⟨cf2, _, hacc⟩ := bind_eq_ok_iff hacc
          cases cf2 with
          | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hacc; rfl
          | Break _ => obtain ⟨_, _, hacc⟩ := bind_eq_ok_iff hacc; obtain ⟨-, rfl⟩ := ok_prod_inj hacc; rfl
        obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
        cases cf1 with
        | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact hacc_t
        | Break _ => obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact hacc_t
  split at hadv
  · rw [h_ob_tot _ _ _ hadv]; exact hval
  · rw [h_hb_tot _ _ _ hadv]; exact hval

/-- `parse.pull_loop` for `ndp.Message` on a `Piece Borrowed` agrees with `LinkNdDrive.step`
when the fold of `LinkNdDrive.step` over the remaining input terminates cleanly. -/
private theorem pull_loop_stop {P I : Type} (PI : fictionet_codec.parse.Bytewise P)
    (src : fictionet_codec.machine.Source I U8) (s : P) (i : I) (did : Bool) :
    fictionet_codec.parse.pull_loop PI src s i did false = ok (s, i, did) := by
  rw [fictionet_codec.parse.pull_loop]; rfl

theorem ndp_pull_loop_drive {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (rx : _root_.Link.Nd.Receiver) (v : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst v rx)
    (hans : LinkNdRun.Answers inst (some v)) :
    ∀ (k : Nat) (s : fictionet_proto_link.ndp.Message R)
      (input : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed)
      (did more : Bool) (evs : List fictionet_proto_link.ndp.Event)
      (final : Except fictionet_proto_link.ndp.Error (List fictionet_proto_link.ndp.Event × fictionet_proto_link.ndp.Message R)),
      (CodecMeaning.pieceHeld id input).length ≤ k →
      CodecMeaning.pieceValid id input →
      s.receiver = some v →
      s.done = false →
      s.out = none →
      more = true →
      s.total.val + (CodecMeaning.pieceHeld id input).length ≤ 65535 →
      (CodecMeaning.pieceHeld id input).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) = ok final →
      ∃ s1 input1 did1,
        fictionet_codec.parse.pull_loop
          (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
          (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
          s input did more = ok (s1, input1, did1) ∧
        CodecMeaning.pieceValid id input1 ∧
        s1.receiver = some v ∧
        ∃ consumed,
          CodecMeaning.pieceHeld id input = consumed ++ CodecMeaning.pieceHeld id input1 ∧
          LinkNdRun.feed inst s consumed = ok s1 ∧
          s1.total.val = s.total.val + consumed.length ∧
          (CodecMeaning.pieceHeld id input1 = [] ∨ LinkNdRun.Full s1) ∧
          (CodecMeaning.pieceHeld id input ≠ [] → 0 < consumed.length) := by
  have hfifo := CodecMeaning.piece_fifo (view := id)
    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref
  have hrx_of : ∀ s : fictionet_proto_link.ndp.Message R, s.receiver = some v →
      ∀ v', s.receiver = some v' → LinkNdHeader.ReceiverCalls inst v' rx := by
    intro s hs v' hv'; rw [hs] at hv'; cases hv'; exact hcalls
  intro k
  induction k with
  | zero =>
    intro s input did more evs final hk hv hrec hsd hso hmore hmax _
    have hemp : CodecMeaning.pieceHeld id input = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    obtain ⟨r, hr, hrv⟩ := CodecMeaning.piece_ready id
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref input hv
    have hrnil : r.val = [] := hrv.trans hemp
    have hnext_m := hfifo.next_eq input hv
    rw [hemp] at hnext_m
    obtain ⟨j, hnext, hvj, hhj⟩ := hnext_m
    have hfull_s : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s = ok false := by
      simpa [hsd, hso] using LinkNdRun.full_spec inst s
    have hise : core.slice.Slice.is_empty r = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hrnil]
    refine ⟨s, j, did, ?_, hvj, hrec, [], by simp [hemp, hhj], rfl, by simp,
      Or.inl hhj, fun h => absurd hemp h⟩
    have hchunk : CodecMeaning.Work.Chunk
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
        (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
        s input s input false := .empty hr hrnil
    rw [hmore]
    simpa using CodecMeaning.Work.pullRounds_refines (.empty hchunk hfull_s hnext)
  | succ k ih =>
    intro s input did more evs final hk hv hrec hsd hso hmore hmax hfold
    obtain ⟨r, hr, hrv⟩ := CodecMeaning.piece_ready id
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref input hv
    by_cases hre : r.val = []
    · have hemp : CodecMeaning.pieceHeld id input = [] := hrv.symm.trans hre
      have hnext_m := hfifo.next_eq input hv
      rw [hemp] at hnext_m
      obtain ⟨j, hnext, hvj, hhj⟩ := hnext_m
      have hfull_s : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s = ok false := by
        simpa [hsd, hso] using LinkNdRun.full_spec inst s
      refine ⟨s, j, did, ?_, hvj, hrec, [], by simp [hemp, hhj], rfl, by simp,
        Or.inl hhj, fun h => absurd hemp h⟩
      have hchunk : CodecMeaning.Work.Chunk
          (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
          (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
          s input s input false := .empty hr hre
      rw [hmore]
      simpa using CodecMeaning.Work.pullRounds_refines (.empty hchunk hfull_s hnext)
    · have hne : CodecMeaning.pieceHeld id input ≠ [] := by rwa [← hrv]
      obtain ⟨n, s2, hrun, _, hn_le, hfeed2, htot2, hrec2⟩ :=
        run_loop_total inst rx r r.val.length s 0#usize rfl (Nat.zero_le _)
          (hrx_of s hrec) (hrec ▸ hans)
      simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.drop_zero] at hfeed2 htot2
      obtain ⟨i2, hskip, hv2, hh2⟩ := hfifo.skip_eq input hv r hr n hn_le
      have hchunk : CodecMeaning.Work.Chunk
          (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
          (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
          s input s2 i2 (n != 0#usize) := .taken hr hre hrun hn_le hskip
      have hfull2 : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s2 =
          ok (s2.done || s2.out.isSome) := LinkNdRun.full_spec inst s2
      have hsplit1 : CodecMeaning.pieceHeld id input =
          r.val.take n.val ++ CodecMeaning.pieceHeld id i2 := by
        rw [hh2, ← hrv, List.take_append_drop]
      by_cases hf2 : (s2.done || s2.out.isSome) = true
      · have hn_pos : 0 < n.val := by
          by_contra h0
          have hz : n.val = 0 := by omega
          rw [hz, List.take_zero] at hfeed2
          simp only [LinkNdRun.feed, ok.injEq] at hfeed2; subst hfeed2
          simp [hsd, hso] at hf2
        have hfull_s2 : LinkNdRun.Full s2 := by
          unfold LinkNdRun.Full; simp at hf2; exact hf2
        refine ⟨s2, i2, did || (n != 0#usize), ?_, hv2, hrec2.trans hrec,
          r.val.take n.val, hsplit1, hfeed2, by rw [List.length_take, Nat.min_eq_left hn_le]; exact htot2,
          Or.inr hfull_s2, fun _ => by rw [List.length_take, Nat.min_eq_left hn_le]; exact hn_pos⟩
        rw [hmore, CodecMeaning.Work.chunk_refines hchunk did]
        unfold CodecMeaning.Work.afterChunk
        rw [hfull2, hf2, Std.bind_ok]
        simp only [↓reduceIte]
        exact pull_loop_stop _ _ s2 i2 (did || (n != 0#usize))
      · have hf2' : (s2.done || s2.out.isSome) = false := by
          cases h : (s2.done || s2.out.isSome) with | false => rfl | true => exact absurd h hf2
        have hs2d : s2.done = false := by simp at hf2'; exact hf2'.1
        have hs2o : s2.out = none := by
          simp at hf2'; cases h : s2.out with | none => rfl | some _ => simp [h] at hf2'
        have hnext_m := hfifo.next_eq i2 hv2
        cases hh2_cases : CodecMeaning.pieceHeld id i2 with
        | nil =>
          rw [hh2_cases] at hnext_m
          obtain ⟨j, hnext, hvj, hhj⟩ := hnext_m
          have hn_pos : 0 < n.val := by
            have hl := congrArg List.length hsplit1
            rw [hh2_cases, List.append_nil, List.length_take, Nat.min_eq_left hn_le, ← hrv] at hl
            have : 0 < r.val.length := List.length_pos_iff.mpr hre
            omega
          refine ⟨s2, j, did || (n != 0#usize), ?_, hvj, hrec2.trans hrec,
            r.val.take n.val, by rw [hsplit1, hh2_cases, hhj], hfeed2,
            by rw [List.length_take, Nat.min_eq_left hn_le]; exact htot2,
            Or.inl hhj, fun _ => by rw [List.length_take, Nat.min_eq_left hn_le]; exact hn_pos⟩
          rw [hmore]
          exact CodecMeaning.Work.pullRounds_refines (.empty hchunk (by rw [hfull2, hf2']) hnext)
        | cons b rest =>
          rw [hh2_cases] at hnext_m
          obtain ⟨i3, hnext, hv3, hh3⟩ := hnext_m
          have hs2_lt : s2.total.val < LinkNdRun.MAX := by
            have hl := congrArg List.length hsplit1
            rw [hh2_cases, List.length_append, List.length_take, Nat.min_eq_left hn_le, List.length_cons] at hl
            unfold LinkNdRun.MAX; omega
          -- Extract `mbyte inst s2 b = ok s3` directly from `hfold`!
          have hfold_pre : (r.val.take n.val).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
              ok (.ok (evs, s2)) := LinkNdDrive.fold_feed inst (r.val.take n.val) evs s s2 hfeed2 hs2d hs2o
          rw [hsplit1, hh2_cases, List.foldl_append, hfold_pre, List.foldl_cons] at hfold
          -- From `rest.foldl (step inst) (step inst (ok (.ok (evs, s2))) b) = ok final`,
          -- `step inst (ok (.ok (evs, s2))) b` must be `ok _`!
          have hstep_ok : ∃ a, LinkNdDrive.step inst (ok (.ok (evs, s2))) b = ok a ∧
              rest.foldl (LinkNdDrive.step inst) (ok a) = ok final := by
            have hgen : ∀ (xs : List U8) (acc : Result (Except fictionet_proto_link.ndp.Error
                (List fictionet_proto_link.ndp.Event × fictionet_proto_link.ndp.Message R))),
                xs.foldl (LinkNdDrive.step inst) acc = ok final →
                ∃ a, acc = ok a ∧ xs.foldl (LinkNdDrive.step inst) (ok a) = ok final := by
              intro xs
              induction xs with
              | nil => intro acc h; exact ⟨final, h, rfl⟩
              | cons y ys ihy =>
                intro acc h
                simp only [List.foldl_cons] at h
                obtain ⟨a1, ha1, hys⟩ := ihy _ h
                unfold LinkNdDrive.step at ha1
                obtain ⟨a0, ha0, hst⟩ := bind_eq_ok_iff ha1
                refine ⟨a0, ha0, ?_⟩
                simp only [List.foldl_cons]
                have : LinkNdDrive.step inst (ok a0) y = ok a1 := by
                  unfold LinkNdDrive.step; rw [Std.bind_ok]; exact hst
                rw [this]; exact hys
            exact hgen rest _ hfold
          obtain ⟨a_step, hstep_eq, hrest_fold⟩ := hstep_ok
          unfold LinkNdDrive.step at hstep_eq
          rw [Std.bind_ok] at hstep_eq
          obtain ⟨s3, hs3_eq, hstep_tail⟩ := bind_eq_ok_iff hstep_eq
          have hs3_tot : s3.total.val = s2.total.val + 1 := mbyte_total_eq inst s2 s3 b hs3_eq hs2d hs2o hs2_lt
          have hp3 := mbyte_props inst s2 s3 b hs3_eq
          have hrec3 : s3.receiver = some v := hp3.2.1.trans (hrec2.trans hrec)
          have hfull3 : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full inst s3 =
              ok (s3.done || s3.out.isSome) := LinkNdRun.full_spec inst s3
          have hsplit2 : CodecMeaning.pieceHeld id input =
              (r.val.take n.val ++ [b]) ++ CodecMeaning.pieceHeld id i3 := by
            rw [hsplit1, hh2_cases, hh3]; simp
          have hfeed3 : LinkNdRun.feed inst s (r.val.take n.val ++ [b]) = ok s3 := by
            have hm3 : LinkNdRun.mbyte inst s2 b = ok s3 := hs3_eq
            rw [LinkNdRun.feed_append, hfeed2, bind_ok, LinkNdRun.feed_cons, hm3, bind_ok, LinkNdRun.feed_nil]
          have htot3 : s3.total.val = s.total.val + (r.val.take n.val ++ [b]).length := by
            simp only [List.length_append, List.length_take, Nat.min_eq_left hn_le, List.length_singleton]
            omega
          by_cases hf3 : (s3.done || s3.out.isSome) = true
          · have hfull_s3 : LinkNdRun.Full s3 := by
              unfold LinkNdRun.Full; simp at hf3; exact hf3
            refine ⟨s3, i3, true, ?_, hv3, hrec3, r.val.take n.val ++ [b], hsplit2, hfeed3, htot3,
              Or.inr hfull_s3, fun _ => by simp⟩
            have hstep_b : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).byte s2 b = ok s3 := hs3_eq
            have hstep_f : (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst).full s3 = ok true := by
              change fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full inst s3 = ok true
              rw [hfull3, hf3]
            rw [hmore]
            exact CodecMeaning.Work.pullRounds_refines
              (.byte hchunk (by rw [hfull2, hf2']) hnext hstep_b hstep_f (.stop _ _ _))
          · have hf3' : (s3.done || s3.out.isSome) = false := by
              cases h : (s3.done || s3.out.isSome) with | false => rfl | true => exact absurd h hf3
            have hs3d : s3.done = false := by simp at hf3'; exact hf3'.1
            have hs3o : s3.out = none := by
              simp at hf3'; cases h : s3.out with | none => rfl | some _ => simp [h] at hf3'
            have ha_step_eq : a_step = .ok (evs, s3) := by
              rw [hfull3, Std.bind_ok, hf3'] at hstep_tail
              exact (ok_inj hstep_tail).symm
            subst ha_step_eq
            have hlen3 : (CodecMeaning.pieceHeld id i3).length ≤ k := by
              have hl := congrArg List.length hsplit2
              simp only [List.length_append, List.length_singleton] at hl
              omega
            have hmax3 : s3.total.val + (CodecMeaning.pieceHeld id i3).length ≤ 65535 := by
              have hl := congrArg List.length hsplit2
              rw [List.length_append] at hl
              omega
            obtain ⟨s4, i4, did4, hloop4, hv4, hrec4, cons4, hsp4, hfeed4, htot4, hstop4, _⟩ :=
              ih s3 i3 true true evs final hlen3 hv3 hrec3 hs3d hs3o rfl hmax3 (hh3.symm ▸ hrest_fold)
            refine ⟨s4, i4, did4, ?_, hv4, hrec4, (r.val.take n.val ++ [b]) ++ cons4, ?_, ?_, ?_, hstop4,
              fun _ => by simp⟩
            · have hafter : ∀ (t : Bool),
                  CodecMeaning.Work.afterChunk
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
                    (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
                      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
                    s2 i2 t =
                  fictionet_codec.parse.pull_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise inst)
                    (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
                      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
                    s3 i3 true true := by
                intro t
                have hnext' : fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next
                    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 i2 = ok (some b, i3) := hnext
                simp [CodecMeaning.Work.afterChunk, LinkNdRun.full_spec, hf2', hnext', hs3_eq, hs3d, hs3o]
              rw [hmore, CodecMeaning.Work.chunk_refines hchunk did, hafter]
              exact hloop4
            · rw [hsplit2, hsp4]; simp [List.append_assoc]
            · rw [LinkNdRun.feed_append, hfeed3, bind_ok, hfeed4]
            · simp only [List.length_append] at htot3 ⊢; omega

/-- `ndwire.read_with_mtu_loop` produces the exact same outcome as `LinkNdDrive.step` folded over
the remaining bytes, with `got` equal to `gatherOne` folded over the emitted events. -/
theorem read_loop_eq_drive (rx : _root_.Link.Nd.Receiver) (v : ndwire.View)
    (hcalls : LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v rx)
    (hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some v)) :
    ∀ (k : Nat) (parser : fictionet_proto_link.ndp.Message ndwire.View)
      (input : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed)
      (got : ndwire.Gathered) (evs : List fictionet_proto_link.ndp.Event)
      (final : Except fictionet_proto_link.ndp.Error
        (List fictionet_proto_link.ndp.Event × fictionet_proto_link.ndp.Message ndwire.View)),
      (CodecMeaning.pieceHeld id input).length ≤ k →
      CodecMeaning.pieceValid id input →
      parser.receiver = some v →
      parser.done = false →
      parser.out = none →
      parser.ended = false →
      parser.total.val + (CodecMeaning.pieceHeld id input).length ≤ 65535 →
      got = evs.foldl gatherOne { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } →
      (CodecMeaning.pieceHeld id input).foldl
        (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
        (ok (.ok (evs, parser))) = ok final →
      ∃ res, ndwire.read_with_mtu_loop parser input got true = ok res ∧
        let (e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3, got', valid') := res
        let p' : fictionet_proto_link.ndp.Message ndwire.View :=
          ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩
        match final with
        | .error _ => valid' = false
        | .ok (evs', pf) =>
          valid' = true ∧ p' = pf ∧
          got' = evs'.foldl gatherOne { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro parser input got evs final hk hv hrec hsd hso hse hmax hgot hfold
  have his_empty : fictionet_core.piece.Piece.is_empty
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input =
      ok (decide (CodecMeaning.pieceHeld id input = [])) := by
    obtain ⟨h1, h2⟩ := hv
    unfold fictionet_core.piece.Piece.is_empty CodecMeaning.pieceHeld
    by_cases hlt : input.start.val < input.end.val
    · have hge : ¬ (input.start ≥ input.end) := by intro h; have := (UScalar.le_equiv _ _).mp h; omega
      have hne : (input.bytes.val.slice input.start.val input.end.val) ≠ [] := by
        intro hemp
        have hl := congrArg List.length hemp
        simp only [List.slice, List.length_take, List.length_drop, List.length_nil] at hl
        have : input.end.val ≤ input.bytes.val.length := h2
        omega
      simp [hge, hne]
    · have he : input.start.val = input.end.val := by omega
      have hge : input.start ≥ input.end := (UScalar.le_equiv _ _).mpr (by omega)
      simp [hge, List.slice, he]
  rw [ndwire.read_with_mtu_loop, his_empty, Std.bind_ok]
  by_cases hemp : CodecMeaning.pieceHeld id input = []
  · simp only [hemp, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hemp] at hfold
    simp only [List.foldl_nil, ok.injEq] at hfold
    subst hfold
    exact ⟨_, rfl, rfl, rfl, hgot⟩
  · simp only [hemp, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
    -- Run one `ndwire.parse_step`
    obtain ⟨s1, i1, did1, hloop, hv1, hrec1, consumed, hsplit, hfeed1, htot1, hstop1, hpos1⟩ :=
      ndp_pull_loop_drive ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView rx v hcalls hans
        (CodecMeaning.pieceHeld id input).length parser input false true evs final
        (le_refl _) hv hrec hsd hso rfl hmax hfold
    have hstep_pull : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecMachineSMU8.step
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
        (fictionet_codec.fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
        parser 0#u64 input = ok (if did1 then some 0#u64 else none, s1, i1) := by
      unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecMachineSMU8.step
        fictionet_codec.parse.pull
      have hfull_p : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full
          ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser = ok false := by
        simpa [hsd, hso] using LinkNdRun.full_spec ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser
      simp [hfull_p, hloop]
      cases did1 <;> rfl
    have hfeed_props : ((s1.done = false ∧ (s1.out = none ∨ ∃ ev, s1.out = some (.Ok (.More ev)))) ∨
        (s1.done = true ∧ ∃ e, s1.out = some (.Err e))) ∧ s1.ended = false := by
      have hgen : ∀ (xs : List U8) (u w : fictionet_proto_link.ndp.Message ndwire.View),
          LinkNdRun.feed ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView u xs = ok w →
          u.done = false → u.out = none → u.ended = false →
          ((w.done = false ∧ (w.out = none ∨ ∃ ev, w.out = some (.Ok (.More ev)))) ∨
           (w.done = true ∧ ∃ e, w.out = some (.Err e))) ∧ w.ended = false := by
        intro xs
        induction xs with
        | nil =>
          intro u w hf hud huo hue
          simp only [LinkNdRun.feed, ok.injEq] at hf; subst hf
          exact ⟨Or.inl ⟨hud, Or.inl huo⟩, hue⟩
        | cons b ys ihys =>
          intro u w hf hud huo hue
          rw [LinkNdRun.feed_cons] at hf
          obtain ⟨m, hm, hrest⟩ := bind_eq_ok_iff hf
          obtain ⟨hpm, hme⟩ := (mbyte_props _ u m b hm).2.2.2 hud huo
          have hme' : m.ended = false := hme.trans hue
          rcases hpm with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
          · exact ihys m w hrest hmd hmo hme'
          · rw [LinkNdRun.feed_full _ m ys (Or.inr (by simp [hmo]))] at hrest
            have he := (ok_inj hrest).symm; subst he
            exact ⟨Or.inl ⟨hmd, Or.inr ⟨ev, hmo⟩⟩, hme'⟩
          · rw [LinkNdRun.feed_full _ m ys (Or.inl hmd)] at hrest
            have he := (ok_inj hrest).symm; subst he
            exact ⟨Or.inr ⟨hmd, e, hmo⟩, hme'⟩
      exact hgen consumed parser s1 hfeed1 hsd hso hse
    obtain ⟨hfeed_props, hs1e⟩ := hfeed_props
    have hnext_eq : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView s1 =
        ok (s1.out, { s1 with out := none }) := by
      rw [LinkNdControl.next_spec]
      unfold LinkNdControl.takeOutput
      cases s1.out <;> simp [hs1e]
    have hdrive1 := feed_exact_drive ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
      consumed evs parser s1 hfeed1 hsd hso htot1
    rw [hsplit, List.foldl_append, hdrive1] at hfold
    have hlen1 : (CodecMeaning.pieceHeld id i1).length < k := by
      have hl := congrArg List.length hsplit
      rw [List.length_append] at hl
      have := hpos1 hemp
      omega
    have hmax1 : s1.total.val + (CodecMeaning.pieceHeld id i1).length ≤ 65535 := by
      have hl := congrArg List.length hsplit
      rw [List.length_append] at hl
      omega
    rcases hfeed_props with ⟨hs1d, hs1o | ⟨ev, hs1o⟩⟩ | ⟨hs1d, e, hs1o⟩
    · -- `s1.done = false`, `s1.out = none` → `i1` must be empty!
      have hi1_emp : CodecMeaning.pieceHeld id i1 = [] := by
        rcases hstop1 with h | h
        · exact h
        · rcases h with h | h
          · rw [hs1d] at h; cases h
          · rw [hs1o] at h; cases h
      have hpstep : ndwire.parse_step parser input got = ok (true, { s1 with out := none }, i1, got) := by
        simp [ndwire.parse_step, hstep_pull, hnext_eq, hs1o]
      rw [hpstep, Std.bind_ok]
      have hs1_eq : { s1 with out := none } = s1 := by cases s1; simp_all
      rw [hs1_eq]
      rw [hs1o] at hfold
      exact ih (CodecMeaning.pieceHeld id i1).length hlen1 s1 i1 got evs final (le_refl _)
        hv1 hrec1 hs1d hs1o hs1e hmax1 hgot hfold
    · -- `s1.done = false`, `s1.out = some (.Ok (.More ev))`
      have hpstep : ndwire.parse_step parser input got =
          ok (true, { s1 with out := none }, i1, gatherOne got ev) := by
        simp [ndwire.parse_step, hstep_pull, hnext_eq, hs1o, gather_eq]
      rw [hpstep, Std.bind_ok]
      rw [hs1o] at hfold
      have hgot' : gatherOne got ev =
          (evs ++ [ev]).foldl gatherOne { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hgot]
      exact ih (CodecMeaning.pieceHeld id i1).length hlen1 { s1 with out := none } i1
        (gatherOne got ev) (evs ++ [ev]) final (le_refl _) hv1 hrec1 hs1d rfl hs1e hmax1 hgot' hfold
    · -- `s1.done = true`, `s1.out = some (.Err e)`
      have hpstep : ndwire.parse_step parser input got =
          ok (false, { s1 with out := none }, i1, got) := by
        simp [ndwire.parse_step, hstep_pull, hnext_eq, hs1o]
      rw [hpstep, Std.bind_ok]
      rw [hs1o, LinkNdDrive.fold_error] at hfold
      have hfin : final = .error e := (ok_inj hfold).symm
      subst hfin
      obtain ⟨b, hb⟩ : ∃ b, fictionet_core.piece.Piece.is_empty
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 i1 = ok b :=
        ⟨_, rfl⟩
      refine ⟨(s1.envelope, s1.receiver, s1.sum, s1.total, s1.header, s1.fixed, s1.header_done,
        s1.option, s1.option_have, s1.option_size, s1.option_start, s1.option_fields, none,
        s1.done, s1.ended, s1.sending, got, false), ?_, rfl⟩
      simp
      rw [ndwire.read_with_mtu_loop, hb]
      simp

/-- `ndwire.read` refines `Link.Nd.Receives` against `q.nd.rx`, extracting the exact
header, `slla`, `tlla`, and valid Ethernet `mtu` from the accepted options. -/
theorem read_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (p : Slice U8) (env : ndwire.Envelope)
    (hstart : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (hsize : env.end.val - env.start.val ≤ 65535)
    (ownSl : Slice nd.Own) (hownSl : ownSl.val = s.nd.own.val.take s.nd.own_len.val)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    let ip : _root_.Link.Nd.IpFields :=
      { src := ip6Of env.source, dst := ip6Of env.destination,
        hopLimit := env.hop_limit.val,
        extensionHeaders := wireSlice p 40 env.start.val,
        securityOverhead := 0, checksumDestination := none }
    let icmp := wireSlice p env.start.val env.end.val
    ∃ res, ndwire.read p env ownSl s.nd.dests.to_slice s.nd.cache.to_slice s.nd.routers.to_slice = ok res ∧
      match res with
      | none => _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp .discard
      | some rd => ∃ os,
          _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp (.accept (LinkNdValidate.bodyView rd.header) os) ∧
          rd.slla.map macOf = _root_.Link.Calls.slla os ∧
          rd.tlla.map macOf = _root_.Link.Calls.tlla os ∧
          (∀ cur : Nat,
            (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) cur =
              if rd.mtu = 0#u32 then cur else rd.mtu.val) := by
  intro ip icmp
  obtain ⟨hcalls, hmtu_v, hmtu_rx, hwf⟩ := view_receiver_calls inv ownSl hownSl hlive
  let v : ndwire.View :=
    { max_mtu := nd.MAX_ETHERNET_MTU, own := ownSl, dests := s.nd.dests.to_slice,
      cache := s.nd.cache.to_slice, routers := s.nd.routers.to_slice }
  obtain ⟨ext_len, hext_ok, hext_v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := env.start) (y := 40#usize) (by scalar_tac))
  let codec : fictionet_proto_link.ndp.Envelope :=
    { source := env.source, destination := env.destination, hop_limit := env.hop_limit,
      extension_length := ext_len, security_overhead := 0#usize, checksum_destination := none }
  let icmpU8 : List U8 := (p.val.drop env.start.val).take (env.end.val - env.start.val)
  have hicmp_map : icmpU8.map _root_.Link.ofWire = icmp := by
    simp [icmp, icmpU8, wireSlice, List.map_take, List.map_drop]
  have hicmp_len : icmpU8.length = env.end.val - env.start.val := by
    simp [icmpU8]; omega
  have hmax_len : icmpU8.length ≤ LinkNdRun.MAX := by unfold LinkNdRun.MAX; omega
  have hsrc : ip.src = LinkWire.ip6 codec.source.val := by
    simp [ip, codec, ip6Of, bytes16, ← LinkRfc.ip6At_beBytes]
  have hdst : ip.dst = LinkWire.ip6 codec.destination.val := by
    simp [ip, codec, ip6Of, bytes16, ← LinkRfc.ip6At_beBytes]
  have hsource : Wire.beBytes 16 codec.source.val = ip.src.toList.map _root_.Link.toWire := by
    rw [hsrc, LinkWire.ip6_bytes]
  have hdestination : Wire.beBytes 16 (LinkNdChecksum.destination codec).val =
      ip.pseudoDestination.toList.map _root_.Link.toWire := by
    have hext_eq : ip.extensionHeaders.length = codec.extension_length.val := by
      have h40v : (40#usize).val = 40 := rfl
      simp [ip, codec, wireSlice_length p 40 env.start.val hstart (by omega)]; omega
    have hcd : ip.checksumDestination = codec.checksum_destination.map (fun x => _root_.Link.Nd.ip6At ((Wire.beBytes 16 x.val).map _root_.Link.ofWire) 0) := rfl
    exact (LinkRfc.envelope_fields codec ip rfl rfl hext_eq hcd).2.2.2
  -- The view's configured MTU is Ethernet's 1500; `q.nd.rx` has none, which allows the same outcomes.
  let rx' : _root_.Link.Nd.Receiver := { q.nd.rx s.now.val with configuredMtu := some 1500 }
  have hmtu_pair : ∃ m, ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView.configured_mtu v = ok m ∧
      m.map (fun x => x.val) = rx'.configuredMtu :=
    ⟨some nd.MAX_ETHERNET_MTU, hmtu_v, by simp [rx', nd.MAX_ETHERNET_MTU]⟩
  have hstd : ∀ c, rx'.configuredMtu = some c → c ≤ 1500 := by
    intro c h; simp only [rx', Option.some.injEq] at h; omega
  have hwf' : rx'.WellFormed := hwf
  have hcalls' : LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v rx' :=
    ⟨hcalls.role, hcalls.valid, hcalls.proxied, hcalls.tentative, hcalls.firstHop⟩
  obtain ⟨r, hr_drive, hrec⟩ := LinkNdReceive.received_receives
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView rx' hwf' v hcalls' hmtu_pair hstd
    codec ip hsrc hdst rfl hsource hdestination icmpU8 hmax_len
  replace hrec : match r with
      | .ok evs => ∃ (H : fictionet_proto_link.ndp.Header) (os : List fictionet_proto_link.ndp.NdOption),
          evs = .Header H :: os.map .Option ++ [.End] ∧
          _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
            (.accept (LinkNdValidate.bodyView H) (os.map (LinkNdOptionRead.meaning icmpU8)))
      | .error _ => _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp .discard := by
    rw [← hicmp_map]
    cases r with
    | ok evs =>
      obtain ⟨H, os, he, hr⟩ := hrec
      exact ⟨H, os, he, LinkLayerReceiveNd.receives_configured_max _ hmtu_rx _ _ _ hr⟩
    | error e => exact LinkLayerReceiveNd.receives_configured_max _ hmtu_rx _ _ _ hrec
  have hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some v) := by
    intro v' hv'; cases hv'; exact ⟨⟨_, hcalls.role⟩, ⟨_, hmtu_v⟩⟩
  unfold LinkNdDrive.received at hr_drive
  obtain ⟨r0, hr0, hr_after⟩ := bind_eq_ok_iff hr_drive
  unfold ndwire.read ndwire.read_with_mtu
  simp only [ndwire.IPV6_HEADER, hext_ok, Std.bind_ok]
  change ∃ res, (do
    let r' ← fictionet_proto_link.ndp.Message.receiving
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
    match r' with
    | .Ok m => _
    | .Err _ => ok none) = ok res ∧ _
  rw [hr0, Std.bind_ok]
  cases r0 with
  | Err e =>
    have hr_err : r = .error e := (ok_inj hr_after).symm
    subst hr_err
    exact ⟨none, rfl, hrec⟩
  | Ok m =>
    dsimp only
    -- Obtain `m` initial properties from `ndp.Message.receiving`
    have hm_props : m.receiver = some v ∧ m.done = false ∧ m.out = none ∧ m.ended = false ∧ m.total = 0#usize := by
      obtain ⟨sum0, _, hrecv_eq⟩ := LinkNdDriveHeader.receiving_spec
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
      rw [hrecv_eq] at hr0
      by_cases hop : codec.hop_limit.val = 255
      · simp only [hop, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hr0
        subst hr0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hop, ↓reduceIte, ok.injEq] at hr0; cases hr0
    obtain ⟨hm_rec, hm_done, hm_out, hm_end, hm_tot⟩ := hm_props
    obtain ⟨final, hfold, hclose⟩ := bind_eq_ok_iff hr_after
    -- Slice `p[env.start..env.end]`
    have hrange : env.start ≤ env.end ∧ env.end ≤ p.length := ⟨by scalar_tac, by scalar_tac⟩
    let sl : Slice U8 := Slice.from icmpU8 (by have := p.property; simp [icmpU8]; omega)
    have hsl_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := env.start, «end» := env.end } = ok sl := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        hrange, and_self, ↓reduceIte, ok.injEq]
      apply Slice.ext
      simp [sl, icmpU8, List.slice]
    have hpnew : fictionet_core.piece.Piece.new
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
        ok ⟨sl, 0#usize, Slice.len sl⟩ :=
      CodecMeaning.piece_new fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl sl rfl
    let inp : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed := ⟨sl, 0#usize, Slice.len sl⟩
    have hinp_held : CodecMeaning.pieceHeld id inp = icmpU8 := by
      simp [CodecMeaning.pieceHeld, inp, List.slice, sl]
    have hinp_valid : CodecMeaning.pieceValid id inp := ⟨Nat.zero_le _, le_refl _⟩
    obtain ⟨res_loop, hloop_eq, hloop_prop⟩ :=
      read_loop_eq_drive (q.nd.rx s.now.val) v hcalls hans icmpU8.length m inp
        { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } [] final
        (by rw [hinp_held]) hinp_valid hm_rec hm_done hm_out hm_end
        (by rw [hinp_held, hm_tot]; simp; omega) rfl (hinp_held.symm ▸ hfold)
    rw [hsl_idx, Std.bind_ok, hpnew, Std.bind_ok, hloop_eq, Std.bind_ok]
    rcases res_loop with ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3, got', valid'⟩
    dsimp only at hloop_prop
    cases final with
    | error err =>
      subst hloop_prop
      simp only [LinkNdDrive.close, ok.injEq] at hclose
      subst hclose
      refine ⟨none, ?_, hrec⟩
      simp
    | ok pair =>
      rcases pair with ⟨evs', pf⟩
      obtain ⟨rfl, hp_eq, hgot'⟩ := hloop_prop
      have hp_mk : (⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩ :
          fictionet_proto_link.ndp.Message ndwire.View) = pf := hp_eq
      unfold LinkNdDrive.close at hclose
      obtain ⟨⟨r1, parser'⟩, hend_eq, hclose2⟩ := bind_eq_ok_iff hclose
      cases r1 with
      | Err err =>
        have hr_err : r = .error err := (ok_inj hclose2).symm
        subst hr_err
        refine ⟨none, ?_, hrec⟩
        simp [hp_mk, hend_eq]
      | Ok _ =>
        obtain ⟨⟨o2, parser2⟩, hnext2, hclose3⟩ := bind_eq_ok_iff hclose2
        have hpf_out_done : pf.done = false ∧ pf.out = none ∧ pf.ended = false := by
          have hgen_ok : ∀ (xs : List U8) (ev0 : List fictionet_proto_link.ndp.Event)
              (u : fictionet_proto_link.ndp.Message ndwire.View)
              (ev1 : List fictionet_proto_link.ndp.Event)
              (w : fictionet_proto_link.ndp.Message ndwire.View),
              xs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
                (ok (.ok (ev0, u))) = ok (.ok (ev1, w)) →
              u.done = false → u.out = none → u.ended = false →
              w.done = false ∧ w.out = none ∧ w.ended = false := by
            intro xs
            induction xs with
            | nil =>
              intro ev0 u ev1 w hf hud huo hue
              simp only [List.foldl_nil, ok.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
              obtain ⟨-, rfl⟩ := hf; exact ⟨hud, huo, hue⟩
            | cons b ys ihys =>
              intro ev0 u ev1 w hf hud huo hue
              simp only [List.foldl_cons] at hf
              have hstep_ok' : ∃ a, LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
                  (ok (.ok (ev0, u))) b = ok a ∧
                  ys.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) (ok a) =
                    ok (.ok (ev1, w)) := by
                cases h1 : LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (ok (.ok (ev0, u))) b with
                | ret a => exact ⟨a, rfl, by rwa [h1] at hf⟩
                | vis _ _ =>
                  rw [h1] at hf
                  exfalso
                  have hprop : ∀ (zs : List U8) (e1 : Result _), (∀ x, e1 ≠ ok x) →
                      ∀ x, zs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) e1 ≠ ok x := by
                    intro zs; induction zs with
                    | nil => intro e1 hne x; exact hne x
                    | cons _ zt ihz =>
                      intro e1 hne x
                      apply ihz
                      intro y hst
                      unfold LinkNdDrive.step at hst
                      obtain ⟨_, hok, _⟩ := bind_eq_ok_iff hst
                      exact hne _ hok
                  exact hprop ys _ (fun x h => by simp at h) _ hf
                | div =>
                  rw [h1] at hf
                  exfalso
                  have hprop : ∀ (zs : List U8) (e1 : Result _), (∀ x, e1 ≠ ok x) →
                      ∀ x, zs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) e1 ≠ ok x := by
                    intro zs; induction zs with
                    | nil => intro e1 hne x; exact hne x
                    | cons _ zt ihz =>
                      intro e1 hne x
                      apply ihz
                      intro y hst
                      unfold LinkNdDrive.step at hst
                      obtain ⟨_, hok, _⟩ := bind_eq_ok_iff hst
                      exact hne _ hok
                  exact hprop ys _ (fun x h => by simp at h) _ hf
              obtain ⟨a, hst, hys⟩ := hstep_ok'
              unfold LinkNdDrive.step at hst
              rw [Std.bind_ok] at hst
              obtain ⟨m1, hm1, hst⟩ := bind_eq_ok_iff hst
              obtain ⟨hpm, hme⟩ := (mbyte_props _ u m1 b hm1).2.2.2 hud huo
              have hme' : m1.ended = false := hme.trans hue
              rw [LinkNdRun.full_spec, Std.bind_ok] at hst
              rcases hpm with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
              · simp only [hmd, hmo, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hst
                subst hst
                exact ihys ev0 m1 ev1 w hys hmd hmo hme'
              · simp only [hmd, hmo, Option.isSome_some, Bool.or_true, ↓reduceIte] at hst
                rw [LinkNdControl.next_spec, Std.bind_ok] at hst
                simp only [LinkNdControl.takeOutput, hmo, ok.injEq] at hst
                subst hst
                exact ihys (ev0 ++ [ev]) { m1 with out := none } ev1 w hys hmd rfl hme'
              · simp only [hmd, hmo, Option.isSome_some, Bool.or_true, ↓reduceIte] at hst
                rw [LinkNdControl.next_spec, Std.bind_ok] at hst
                simp only [LinkNdControl.takeOutput, hmo, ok.injEq] at hst
                subst hst
                rw [LinkNdDrive.fold_error] at hys
                simp only [ok.injEq] at hys; cases hys
          exact hgen_ok icmpU8 [] m evs' pf hfold hm_done hm_out hm_end
        have hend_call := hend_eq
        obtain ⟨v_cs, _, hend_spec⟩ := LinkNdControl.end_spec ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView pf
        rw [hend_spec] at hend_eq
        unfold LinkNdControl.finish at hend_eq
        simp only [hpf_out_done.1, Bool.false_eq_true, ↓reduceIte] at hend_eq
        have hparser'_eq : parser' = { pf with done := true, ended := true } := by
          cases hhd : pf.header_done
          · simp [hhd] at hend_eq
          · simp only [hhd, ↓reduceIte] at hend_eq
            by_cases hoh : (pf.option_have != 0#usize) = true
            · simp [hoh] at hend_eq
            · simp only [hoh, Bool.false_eq_true, ↓reduceIte] at hend_eq
              by_cases hcs : (pf.sending || (v_cs == 0#u16)) = true
              · simp only [hcs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hend_eq
                exact hend_eq.2.symm
              · simp [hcs] at hend_eq
        rw [LinkNdControl.next_spec] at hnext2
        obtain ⟨ho2_eq, -⟩ := ok_prod_inj hnext2
        rw [hparser'_eq, hpf_out_done.2.1] at ho2_eq
        simp only [↓reduceIte] at ho2_eq
        subst ho2_eq
        have hr_ok : r = .ok (evs' ++ [.End]) := (ok_inj hclose3).symm
        subst hr_ok
        obtain ⟨H, os, hevs_eq, hrec_acc⟩ := hrec
        have hevs' : evs' = .Header H :: os.map .Option := by
          have := List.append_cancel_right hevs_eq
          simpa using this
        rw [hevs'] at hgot'
        simp only [List.foldl_cons, gatherOne] at hgot'
        -- Every accepted option is one a host must not ignore, and one of the message's options.
        have hacc := LinkLayerReceiveNd.accept_options _ ip icmp _ _ hrec_acc rfl
        have hrange : ∀ x ∈ _root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmpU8)),
            1280 ≤ x ∧ x ≤ 1500 := by
          intro x hx
          unfold _root_.Link.Calls.mtus at hx
          obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
          have hign := (hacc o ho).1
          cases o with
          | mtu w =>
            simp only [Option.some.injEq] at hox
            subst hox
            have hrole : (q.nd.rx s.now.val).role = .host := rfl
            simp [_root_.Link.Nd.mustIgnore, hrole, hmtu_rx, _root_.Link.Nd.minLinkMtu,
              _root_.Link.Nd.maxEthernetMtu] at hign
            obtain ⟨h1, h2⟩ := hign
            have := of_decide_eq_false h1
            omega
          | _ => simp at hox
        have hfold_opt := gatherOne_fold_options os icmpU8 hrange
          { header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize,
            nonce_end := 0#usize }
        have hfold_nonce := gatherOne_fold_nonce os
          { header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize,
            nonce_end := 0#usize }
        rw [← hgot'] at hfold_opt hfold_nonce
        obtain ⟨hgh, hgs, hgt, hgm⟩ := hfold_opt
        -- The nonce's span, when it names six octets, lies in the message.
        obtain ⟨nonce, hnonce⟩ := LinkLayerReceiveNd.nonce_at_ok p env.start got'.nonce_start got'.nonce_end
          (by
            intro hnz hle h6
            rcases hfold_nonce with ⟨hs0, -⟩ | ⟨k, d, hd, hds, hde⟩
            · exact absurd (by rw [hs0]; rfl : got'.nonce_start.val = 0) hnz
            · have hmem : LinkNdOptionRead.meaning icmpU8 (.Unknown k d) ∈
                  os.map (LinkNdOptionRead.meaning icmpU8) := List.mem_map_of_mem hd
              obtain ⟨-, m, hv, hm⟩ := hacc _ hmem
              have hlen := LinkLayerReceiveNd.options_unrecognized_length _ ip icmp m hv _ _ hm
              simp only [LinkNdOptionRead.spanBytes, List.length_map, List.length_take,
                List.length_drop] at hlen
              rw [hicmp_len] at hlen
              rw [hds, hde] at h6 hle
              rw [hde]
              omega)
        refine ⟨some ⟨H, got'.slla, got'.tlla, got'.mtu, nonce⟩, ?_,
          os.map (LinkNdOptionRead.meaning icmpU8), hrec_acc, ?_, ?_, ?_⟩
        · simp [hp_mk, hend_call, LinkNdControl.next_spec, hparser'_eq, LinkNdControl.takeOutput,
            hpf_out_done.2.1, hgh, hnonce]
        · simpa using hgs
        · simpa using hgt
        · intro cur
          have hfold_mtu : ∀ (ms : List Nat) (acc : Option Nat) (base : Nat),
              ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) (acc.getD base) =
              (ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then some x else m) acc).getD base := by
            intro ms
            induction ms with
            | nil => intro acc base; rfl
            | cons x xs ihx =>
              intro acc base
              simp only [List.foldl_cons]
              split
              · exact ihx (some x) base
              · exact ihx acc base
          have h1 := hfold_mtu (_root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmpU8))) none cur
          simp only [Option.getD_none] at h1
          rw [h1]
          have hgm' : (_root_.Link.Calls.mtus (os.map (LinkNdOptionRead.meaning icmpU8))).foldl
              (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then some x else m) none =
              (if got'.mtu = 0#u32 then none else some got'.mtu.val) := by
            simpa using hgm.symm
          rw [hgm']
          split <;> rfl

private theorem arpFailure_elapsed {row : Neighbour} {now when : U64}
    (due : ArpFailureDue row now) (last : row.asked = .At when) : when.val + 1000 ≤ now.val := by
  have spacedAt := due.2.2
  rw [last] at spacedAt
  unfold spaced at spacedAt
  rw [when_elapsed_spec] at spacedAt
  have waited : when.val + RETRY_MS.val ≤ now.val :=
    of_decide_eq_true (Result.ok_injective spacedAt)
  have duration : RETRY_MS.val = 1000 := by unfold RETRY_MS; rfl
  simpa only [duration] using waited

private theorem arpFailure_unicast {a : U32}
    (ordinary : a ≠ core.num.U32.MAX ∧ a.val / 2 ^ 28 ≠ 14) :
    bytes4 a ≠ [255, 255, 255, 255] ∧ _root_.Link.byteAt (bytes4 a) 0 / 16 ≠ 14 := by
  refine ⟨?_, ?_⟩
  · intro bytes
    apply ordinary.1
    apply bytes4_inj
    rw [bytes]
    decide
  · rw [bytes4, byteAt_map]
    change (Wire.byte (a.val / 256 ^ 3)).val / 16 ≠ 14
    have bound : a.val < 2 ^ 32 := by
      have h := a.hBounds
      simpa [UScalarTy.numBits] using h
    rw [Wire.byte_val, Nat.mod_eq_of_lt (by omega)]
    have high : a.val / 256 ^ 3 / 16 = a.val / 2 ^ 28 := by omega
    rw [high]
    exact ordinary.2

/-- The cooled row lies below `neighbours_used` (it was unresolved), so the rows past it are
untouched. -/
private theorem arpFailure_beyond_used {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {now : U64} {index : Nat} {before after : ArrayLink} {row : Neighbour}
    (inv : StateInv c before q) (run : ArpFailureUpdate now index before after row) :
    ∀ i, before.neighbours_used.val ≤ i → ∀ r, after.neighbours.val[i]? = some r →
      r.kept = .Empty ∧ r.until = 0#u64 := by
  intro i hi r hr
  have inside := (List.getElem?_eq_some_iff.mp run.entry).1
  by_cases same : i = index
  · subst i
    have := (inv.beyond_used index hi row run.entry).1
    rw [run.due.1] at this
    cases this
  · rw [run.neighbours, List.getElem?_set_ne (Ne.symm same)] at hr
    exact inv.beyond_used i hi r hr

/-- The remembered neighbour names a resolved row, never the cooled one, which was unresolved. -/
private theorem arpFailure_hint_agrees {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {now : U64} {index : Nat} {before after : ArrayLink} {row : Neighbour}
    (inv : StateInv c before q) (run : ArpFailureUpdate now index before after row) :
    LinkStationSend.HintAgrees before after.neighbours.to_slice := by
  intro live
  obtain ⟨n, hn, resolved, rest⟩ := inv.hint_agrees live
  simp only [Array.val_to_slice] at hn ⊢
  by_cases same : before.neighbour_hint.at.val = index
  · rw [same, run.entry] at hn
    cases hn
    rw [run.due.1] at resolved
    cases resolved
  · refine ⟨n, ?_, resolved, rest⟩
    rw [run.neighbours, List.getElem?_set_ne (Ne.symm same)]
    exact hn

/-- One real failure scan update appends the IPv4 notice, cools exactly the
selected slot, and advances the RFC failure record for the same next hop. -/
theorem arpFailureUpdate_step {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {now : U64} {index : Nat} {before after : ArrayLink} {row : Neighbour}
    (inv : StateInv c before q) (run : ArpFailureUpdate now index before after row)
    (clock : before.now = now) (wanted : row.want = .Yes)
    (history : ArpFailureAttemptHistory q row)
    (table : ¬ ∃ ea ∈ q.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧ ea.1.spa = bytes4 row.address) :
    let target := bytes4 row.address
    let cooldown := min (2 ^ 64 - 1) (q.arp.clock + c.arpCooldown)
    let q' : _root_.Link.Calls.State := { q with
      failed4 := (target, cooldown) :: q.failed4.filter (fun entry => entry.1 != target)
      nd := { q.nd with owedUp := q.nd.owedUp ++ [.unreachable target] } }
    _root_.Link.Calls.Step c q (.arpResolutionFailed target) q' ∧
      StateInv c after q' ∧
      (∃ cooled, after.neighbours.val[index]? = some cooled ∧ cooled.address = row.address ∧
        cooled.kept = .Empty ∧ cooled.want = .No ∧ cooled.until.val = cooldown) ∧
      (∀ j, j ≠ index → after.neighbours.val[j]? = before.neighbours.val[j]?) := by
  intro target cooldown q'
  let cooled : Neighbour :=
    { row with kept := .Empty, «until» := core.num.U64.saturating_add now before.unreachable_ms, want := .No }
  have inside := (List.getElem?_eq_some_iff.mp run.entry).1
  have slot : after.neighbours.val[index]? = some cooled := by
    rw [run.neighbours, List.getElem?_set_self inside]
  have other j (different : j ≠ index) : after.neighbours.val[j]? = before.neighbours.val[j]? := by
    rw [run.neighbours, List.getElem?_set_ne (Ne.symm different)]
  have keptAt (j : Nat) (n : Neighbour) (read : after.neighbours.val[j]? = some n) (kept : n.kept ≠ .Empty) :
      before.neighbours.val[j]? = some n := by
    by_cases same : j = index
    · subst j
      rw [slot] at read
      have eq := Option.some.inj read
      subst n
      exact (kept rfl).elim
    · exact (other j same).symm.trans read
  have oldMember (n : Neighbour) (member : n ∈ after.neighbours.val) (live : n.kept ≠ .Empty) :
      n ∈ before.neighbours.val := by
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
    exact List.mem_of_getElem? (keptAt j n ((List.getElem?_eq_some_iff).2 ⟨hj, found⟩) live)
  have newMember (n : Neighbour) (member : n ∈ before.neighbours.val) (different : n ≠ row) :
      n ∈ after.neighbours.val := by
    obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
    have read : before.neighbours.val[j]? = some n := List.getElem?_eq_some_iff.mpr ⟨hj, found⟩
    have neIndex : j ≠ index := by
      intro same
      subst j
      exact different (Option.some.inj (read.symm.trans run.entry))
    exact List.mem_of_getElem? ((other j neIndex).trans read)
  have clockEq : q.arp.clock = now.val := inv.clock_eq.trans (congrArg UScalar.val clock)
  have queued : q'.nd.owedUp =
      (ringElems after.owed_up.val after.owed_up_start.val after.owed_up_len.val 32).map readOwedUp := by
    dsimp only [q']
    rw [run.queue, List.map_append, ← inv.owed_up_eq]
    rfl
  have length : q.nd.owedUp.length = before.owed_up_len.val := by
    rw [inv.owed_up_eq]
    simp [ringElems]
  obtain ⟨last, asked, latest, count, previous⟩ := history
  have elapsed := arpFailure_elapsed run.due asked
  have attempts : q.ArpRetriesExhausted target := by
    refine ⟨?_, last.val, latest, ?_⟩
    · have three : row.sent.val = 3 := by rw [run.due.2.1, ARP_ATTEMPTS]; rfl
      simpa only [target, three] using count
    · rwa [clockEq]
  have noCooldown : ¬ q.ArpCoolingDown target := by
    rintro ⟨expiry, found, live⟩
    have prior := previous expiry found
    omega
  obtain ⟨notBroadcast, notMulticast⟩ := arpFailure_unicast
    (inv.nb_want_unicast row (List.mem_of_getElem? run.entry) run.due.1 wanted)
  have event : _root_.Link.Calls.Step c q (.arpResolutionFailed target) q' := by
    refine ⟨inv.bareIp_false, bytes4_length _, notBroadcast, notMulticast, noCooldown, attempts, table, ?_, rfl⟩
    rw [inv.maxResolutionOwedUp_eq, length]
    simp [Nat.not_le_of_lt run.room]
  have bound : after.owed_up_len.val ≤ 32 := by rw [run.length]; have := run.room; omega
  have start : after.owed_up_start = before.owed_up_start := by
    conv_lhs => rw [run.fields]
  have cooldownValue : cooled.until.val = cooldown := by
    change (core.num.U64.saturating_add now before.unreachable_ms).val = cooldown
    -- Not proved: `arpResolutionFailed` (RfcFormLinkCalls) now cools the next hop for the
    -- configured `c.arpCooldown`, the native link for its `unreachable_ms`; `StateInv`
    -- (LinkLayerState) does not yet pin `c.arpCooldown = s.unreachable_ms.val`, nor does
    -- `linkCfg` set `arpCooldown` from `config.unreachable_ms`.
    -- NO RULING NEEDED (calls.md, 2026-12-03): config agreement / invariant work, not a native-vs-spec call.
    sorry
  have currentHistory (n : Neighbour) (different : bytes4 n.address ≠ target)
      (prior : ArpFailureAttemptHistory q n) : ArpFailureAttemptHistory q' n := by
    let sought := bytes4 n.address
    have retained : ∀ rows : List (_root_.Link.Bytes × Nat),
        (rows.filter (fun entry => entry.1 != target)).find? (fun entry => entry.1 == sought) =
          rows.find? (fun entry => entry.1 == sought) := by
      intro rows
      induction rows with
      | nil => rfl
      | cons entry rest ih =>
        by_cases keep : entry.1 = target
        · have miss : target ≠ sought := Ne.symm different
          simp [List.find?_cons, keep, miss, ih]
        · simp [List.find?_cons, keep, ih]
    have sameStart : q'.failed4.find? (fun entry => entry.1 == sought) =
        q.failed4.find? (fun entry => entry.1 == sought) := by
      change ((target, cooldown) :: q.failed4.filter _).find? (fun entry => entry.1 == sought) = _
      simpa [Ne.symm different, sought] using retained q.failed4
    change ArpFailureAttemptHistory q n at prior
    obtain ⟨t, askedAt, endAt, enough, previousAt⟩ := prior
    refine ⟨t, askedAt, ?_, ?_, ?_⟩
    · change ((q.arp.asked.filter fun entry => decide (entry.1 = sought ∧
        ((q'.failed4.find? fun prior => prior.1 == sought).map Prod.snd).getD 0 ≤ entry.2)).map Prod.snd).getLast? = _
      rw [sameStart]
      exact endAt
    · change n.sent.val ≤ ((q.arp.asked.filter fun entry => decide (entry.1 = sought ∧
        ((q'.failed4.find? fun prior => prior.1 == sought).map Prod.snd).getD 0 ≤ entry.2)).map Prod.snd).length
      rw [sameStart]
      exact enough
    · intro expiry member
      change (sought, expiry) ∈ (target, cooldown) :: q.failed4.filter _ at member
      rcases List.mem_cons.mp member with head | tail
      · exact False.elim (different (congrArg Prod.fst head))
      · exact previousAt expiry (List.mem_of_mem_filter tail)
  have otherWaiting (n : Neighbour) (member : n ∈ after.neighbours.val) (unresolved : n.kept = .Unresolved) :
      n ∈ before.neighbours.val ∧ bytes4 n.address ≠ target := by
    have kept : n.kept ≠ .Empty := by rw [unresolved]; intro same; cases same
    obtain ⟨index', within, found⟩ := List.getElem_of_mem member
    have read : after.neighbours.val[index']? = some n := List.getElem?_eq_some_iff.mpr ⟨within, found⟩
    have otherIndex : index' ≠ index := by
      intro same
      subst index'
      rw [slot] at read
      have identical := Option.some.inj read
      rw [← identical] at kept
      exact kept rfl
    have within' : index' < 8 := by
      change index' < after.neighbours.val.length at within
      rwa [show after.neighbours.val.length = 8 from after.neighbours.property] at within
    have indexWithin : index < 8 := by
      rwa [show before.neighbours.val.length = 8 from before.neighbours.property] at inside
    have distinct := inv.nb_nodup index' index within' indexWithin otherIndex n row
      (keptAt index' n read kept) run.entry kept (by rw [run.due.1]; intro same; cases same)
    exact ⟨oldMember n member kept, fun h => distinct (bytes4_inj h)⟩
  have preserved : StateInv c after q' := by
    rw [run.fields]
    refine { inv with
      nb_nodup := ?_
      nb_resolved_in_table := ?_
      table_in_nb := ?_
      asked_bound := ?_
      nb_asked_le := ?_
      arp_due_bound := ?_
      nb_want_unicast := ?_
      nb_arp_unresolved_wanted := fun row member unresolved =>
        inv.nb_arp_unresolved_wanted row (otherWaiting row member unresolved).1 unresolved
      nb_arp_attempts := ?_
      nb_arp_waiting := ?_
      nb_arp_cooldown := ?_
      owed_up_len_le := bound
      owed_up_eq := by rw [← start]; exact queued
      beyond_used := arpFailure_beyond_used (now := now) (index := index) (before := before)
        (after := after) (row := row) inv run
      hint_agrees := arpFailure_hint_agrees (now := now) (index := index) (before := before)
        (after := after) (row := row) inv run }
    · intro i j hi hj different n m nRead mRead nKept mKept
      exact inv.nb_nodup i j hi hj different n m
        (keptAt i n nRead nKept) (keptAt j m mRead mKept) nKept mKept
    · intro n mem resolved live
      have keeps : n.kept ≠ .Empty := by rw [resolved]; intro same; cases same
      exact inv.nb_resolved_in_table n (oldMember n mem keeps) resolved live
    · intro entry mem live
      rcases inv.table_in_nb entry mem live with ⟨n, hn, resolved, eq, bounded, untilEq⟩ | withheld
      · have different : n ≠ row := by
          intro same
          rw [same, run.due.1] at resolved
          cases resolved
        exact Or.inl ⟨n, newMember n hn different, resolved, eq, bounded, untilEq⟩
      · exact Or.inr withheld
    · intro old mem
      rcases inv.asked_bound old mem with ⟨n, hn, kept, addr, a, hasked, htime⟩ | expired
      · by_cases same : n = row
        · subst n
          right
          rw [asked] at hasked
          have eq : last = a := When.At.inj hasked
          subst a
          change old.2 + 1000 ≤ before.now.val
          rw [clock]
          omega
        · exact Or.inl ⟨n, newMember n hn same, kept, addr, a, hasked, htime⟩
      · exact Or.inr expired
    · intro n mem askedAt readTime
      rcases List.mem_or_eq_of_mem_set (by rwa [run.neighbours] at mem) with old | rfl
      · exact inv.nb_asked_le n old askedAt readTime
      · exact inv.nb_asked_le row (List.mem_of_getElem? run.entry) askedAt readTime
    · intro nonempty n mem unresolved want
      have keeps : n.kept ≠ .Empty := by rw [unresolved]; intro same; cases same
      exact inv.arp_due_bound nonempty n (oldMember n mem keeps) unresolved want
    · intro n mem unresolved want
      have keeps : n.kept ≠ .Empty := by rw [unresolved]; intro same; cases same
      exact inv.nb_want_unicast n (oldMember n mem keeps) unresolved want
    · intro n member unresolved
      obtain ⟨prior, different⟩ := otherWaiting n member unresolved
      obtain ⟨bound, history⟩ := inv.nb_arp_attempts n prior unresolved
      refine ⟨bound, fun positive => ?_⟩
      obtain ⟨want, traces⟩ := history positive
      exact ⟨want, currentHistory n different traces⟩
    · intro n member unresolved
      obtain ⟨prior, different⟩ := otherWaiting n member unresolved
      obtain ⟨noCooldown, table⟩ := inv.nb_arp_waiting n prior unresolved
      refine ⟨fun expiry found => ?_, table⟩
      change (bytes4 n.address, expiry) ∈ (target, cooldown) :: q.failed4.filter _ at found
      rcases List.mem_cons.mp found with head | tail
      · exact False.elim (different (congrArg Prod.fst head))
      · exact noCooldown expiry (List.mem_of_mem_filter tail)
    · intro address expiry active
      have cooledMember : cooled ∈ after.neighbours.val := List.mem_of_getElem? slot
      constructor
      · intro member
        change (bytes4 address, expiry) ∈ (target, cooldown) :: q.failed4.filter _ at member
        rcases List.mem_cons.mp member with head | tail
        · obtain ⟨addressEq, expiryEq⟩ := Prod.mk.inj head
          exact ⟨cooled, cooledMember, rfl, (bytes4_inj addressEq).symm, cooldownValue.trans expiryEq.symm⟩
        · obtain ⟨old, oldMember, empty, same, date⟩ :=
            (inv.nb_arp_cooldown address expiry active).mp (List.mem_of_mem_filter tail)
          have distinct : old ≠ row := by
            intro same
            rw [same, run.due.1] at empty
            cases empty
          exact ⟨old, newMember old oldMember distinct, empty, same, date⟩
      · rintro ⟨new, member, empty, same, date⟩
        change (bytes4 address, expiry) ∈ (target, cooldown) :: q.failed4.filter _
        rcases List.mem_or_eq_of_mem_set (by rwa [run.neighbours] at member) with old | rfl
        · have formal := (inv.nb_arp_cooldown address expiry active).mpr ⟨new, old, empty, same, date⟩
          have different : bytes4 address ≠ target := by
            intro eq
            apply noCooldown
            have live : q.arp.clock < expiry := by simpa only [inv.clock_eq] using active
            exact ⟨expiry, by simpa only [eq] using formal, live⟩
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨formal, by simpa using different⟩)
        · exact List.mem_cons.mpr (Or.inl (Prod.ext (congrArg bytes4 same.symm) (date.symm.trans cooldownValue)))
  exact ⟨event, preserved, ⟨cooled, slot, rfl, rfl, rfl, cooldownValue⟩, other⟩

#print axioms arpFailureUpdate_step

end LinkLayerReceive
