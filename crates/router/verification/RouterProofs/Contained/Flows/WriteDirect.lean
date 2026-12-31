import RouterAcceptance.Flows
import RouterProofs.Contained.Flows.UpperPorts
import RouterProofs.Effect.Flows.WriteAddresses
import RouterProofs.Effect.Flows.Write
import Library

/-! # Direct packet rewrite proofs for `flows`

Semantic specifications for `flows.write_addresses`, `flows.write_port`, and
`flows.write_direct`, establishing `RouterAccept.Readdressed` and
`RouterAccept.Says` using the RFC 1624 `SameSum` algebra from `OnesSum` and the
header classification specs from `UpperPorts`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Flows

/-! ## Slice, list, and checksum helpers -/

theorem list_setSlice_eq {α : Type} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    List.setSlice! l i s = l.take i ++ s ++ l.drop (i + s.length) := by
  apply List.ext_getElem?; intro k
  by_cases h1 : k < i
  · rw [List.setSlice!_getElem?_prefix l s i k h1, List.append_assoc,
      List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take_of_lt h1]
  · by_cases h2 : k < i + s.length
    · rw [List.setSlice!_getElem?_middle l s i k ⟨(by omega), (by omega), (by omega)⟩, List.append_assoc,
        List.getElem?_append_right (by simp only [List.length_take]; omega),
        List.length_take_of_le (by omega), List.getElem?_append_left (by omega)]
    · rw [List.setSlice!_getElem?_suffix l s i k (by omega),
        List.getElem?_append_right (by simp only [List.length_append, List.length_take]; omega),
        List.length_append, List.length_take_of_le (by omega), List.getElem?_drop]
      congr 1; omega

theorem list_split_part (l : Octets) (i n : Nat) : l = l.take i ++ part l i n ++ l.drop (i + n) := by
  unfold part; rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem part_append_adjacent (l : Octets) (i m n : Nat) : part l i m ++ part l (i + m) n = part l i (m + n) := by
  unfold part; rw [← List.drop_drop, ← List.take_add]

private theorem elem_eq_of_byte {a b : Octets} {i : Nat} (ha : i < a.length) (hb : i < b.length)
    (h : byte a i = byte b i) : a[i]'ha = b[i]'hb := by
  rw [byte_eq_getElem a i ha, byte_eq_getElem b i hb] at h; exact UScalar.eq_of_val_eq h

theorem drop_eq_of_bytes_eq {a b : Octets} {k : Nat} (hlen : a.length = b.length)
    (hsame : ∀ i < a.length, k ≤ i → byte a i = byte b i) : a.drop k = b.drop k := by
  apply List.ext_getElem (by simp only [List.length_drop, hlen])
  intro i h1 _; simp only [List.length_drop] at h1; rw [List.getElem_drop, List.getElem_drop]
  exact elem_eq_of_byte (by omega) (by omega) (hsame (k + i) (by omega) (by omega))

theorem take_eq_of_bytes_eq {a b : Octets} {k : Nat} (hlen : a.length = b.length)
    (hk : k ≤ a.length) (hsame : ∀ i < k, byte a i = byte b i) : a.take k = b.take k := by
  apply List.ext_getElem (by simp only [List.length_take, hlen])
  intro i h1 _; simp only [List.length_take] at h1; rw [List.getElem_take, List.getElem_take]
  exact elem_eq_of_byte (by omega) (by omega) (hsame i (by omega))

theorem part_eq_of_bytes_eq {a b : Octets} {i n : Nat} (hlen : a.length = b.length)
    (hin : i + n ≤ a.length) (hsame : ∀ k, i ≤ k → k < i + n → byte a k = byte b k) :
    part a i n = part b i n := by
  unfold part; apply List.ext_getElem (by simp only [List.length_take, List.length_drop, hlen])
  intro k h1 _; simp only [List.length_take, List.length_drop] at h1
  rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
  exact elem_eq_of_byte (by omega) (by omega) (hsame (i + k) (by omega) (by omega))

theorem pair_eq_of_bytes_eq {a b : Octets} {i : Nat} (hlen : a.length = b.length)
    (h0 : i < a.length → byte a i = byte b i)
    (h1 : i + 1 < a.length → byte a (i + 1) = byte b (i + 1)) : pair a i = pair b i := by
  have hb : ∀ j, (j < a.length → byte a j = byte b j) → byte a j = byte b j := fun j hj => by
    by_cases hlt : j < a.length
    · exact hj hlt
    · simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.length ≤ j),
        List.getElem?_eq_none (by omega : b.length ≤ j), Option.getD_none]
  unfold pair; rw [hb i h0, hb (i + 1) h1]

theorem addrs_eq_of_ge_start {a b : Octets} {k : Nat} (hlen : b.length = a.length)
    (hk_ge : if IsV4 a then 20 ≤ k else 40 ≤ k) (hk_le : k ≤ a.length)
    (hpre : ∀ i < k, byte b i = byte a i) :
    (IsV4 b ↔ IsV4 a) ∧ source b = source a ∧ destination b = destination a ∧
      headerLength b = headerLength a := by
  have hb0 : byte b 0 = byte a 0 := hpre 0 (by split at hk_ge <;> omega)
  have hv4 : IsV4 b ↔ IsV4 a := by unfold IsV4; rw [hb0]
  have hp : ∀ i n, i + n ≤ k → part b i n = part a i n := fun i n h =>
    part_eq_of_bytes_eq hlen (by omega) (fun j _ hj => hpre j (by omega))
  by_cases h4 : IsV4 a
  · rw [ite_eq_left h4] at hk_ge
    exact ⟨hv4,
      (by unfold source; rw [ite_eq_left (hv4.mpr h4), ite_eq_left h4]; exact hp 12 4 (by omega)),
      (by unfold destination; rw [ite_eq_left (hv4.mpr h4), ite_eq_left h4]; exact hp 16 4 (by omega)),
      (by unfold headerLength; rw [ite_eq_left (hv4.mpr h4), ite_eq_left h4, hb0])⟩
  · rw [ite_eq_right h4] at hk_ge; have h4b : ¬ IsV4 b := mt hv4.mp h4
    exact ⟨hv4,
      (by unfold source; rw [ite_eq_right h4b, ite_eq_right h4]; exact hp 8 16 (by omega)),
      (by unfold destination; rw [ite_eq_right h4b, ite_eq_right h4]; exact hp 24 16 (by omega)),
      (by unfold headerLength; rw [ite_eq_right h4b, ite_eq_right h4])⟩

theorem ite_isV4 {a b : Octets} {α : Sort*} {x y : α} (h : IsV4 b ↔ IsV4 a) :
    (if IsV4 b then x else y) = (if IsV4 a then x else y) := by
  by_cases hv : IsV4 a
  · rw [ite_eq_left (h.mpr hv), ite_eq_left hv]
  · rw [ite_eq_right (mt h.mp hv), ite_eq_right hv]

theorem source_dst_len_even {p : Octets} (hmin : if IsV4 p then 20 ≤ p.length else 40 ≤ p.length) :
    (source p ++ destination p).length % 2 = 0 := by
  unfold source destination
  by_cases hv4 : IsV4 p <;> simp only [hv4, ↓reduceIte, List.length_append, part, List.length_take, List.length_drop] at hmin ⊢ <;> omega

theorem checksumAt_even (pr start : Nat) (h : start % 2 = 0) : checksumAt pr start % 2 = 0 := by
  unfold checksumAt; split <;> [omega; split <;> omega]

theorem pair_drop {l : Octets} {start k : Nat} (h : start + k + 1 < l.length) : pair (l.drop start) k = pair l (start + k) := by
  rw [pair_eq_getElem (l.drop start) k (by simp only [List.length_drop]; omega), pair_eq_getElem l (start + k) h]
  simp only [List.getElem_drop, Nat.add_assoc]

theorem drop_pair_set_eq {a b : Octets} {start at_ : Nat} (hlen : b.length = a.length)
    (hle : start ≤ at_) (hat : at_ + 1 < a.length)
    (hsame : ∀ i < a.length, i ≠ at_ → i ≠ at_ + 1 → byte b i = byte a i) :
    b.drop start = ((a.drop start).set (at_ - start) (b[at_]'(by omega))).set (at_ - start + 1)
        (b[at_ + 1]'(by omega)) := by
  apply List.ext_getElem (by simp only [List.length_set, List.length_drop, hlen])
  intro k h1 _; simp only [List.length_drop] at h1; rw [List.getElem_drop]
  by_cases hk0 : k = at_ - start
  · subst hk0; rw [List.getElem_set_ne (by omega),
      List.getElem_set_self (by simp only [List.length_set, List.length_drop]; omega)]; congr 1; omega
  · by_cases hk1 : k = at_ - start + 1
    · subst hk1; rw [List.getElem_set_self (by simp only [List.length_set, List.length_drop]; omega)]; congr 1; omega
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_drop]
      exact elem_eq_of_byte (by omega) (by omega) (hsame (start + k) (by omega) (by omega) (by omega))

private theorem drop_onesSum_pair_change {a b : Octets} {start at_ : Nat}
    (hlen : b.length = a.length) (hstart : start % 2 = 0) (hle : start ≤ at_)
    (heven : at_ % 2 = 0) (hat : at_ + 1 < a.length)
    (hsame : ∀ i < a.length, i ≠ at_ → i ≠ at_ + 1 → byte b i = byte a i) :
    (Wire.onesSum (b.drop start) + pair a at_) % 65535 =
    (Wire.onesSum (a.drop start) + pair b at_) % 65535 := by
  have hos := onesSum_set_pair (a.drop start) (at_ - start) (b[at_]'(by omega)) (b[at_ + 1]'(by omega))
    (by omega) (by simp only [List.length_drop]; omega)
  rw [← drop_pair_set_eq hlen hle hat hsame, pair_drop (by omega),
    show start + (at_ - start) = at_ by omega, ← pair_eq_getElem b at_ (by omega)] at hos
  exact hos

theorem put_drop_onesSum {p out : Slice U8} {at_ : Usize} {val : U16} {start : Nat}
    (hstart : start % 2 = 0) (hle : start ≤ at_.val) (heven : at_.val % 2 = 0)
    (hat : at_.val + 1 < p.length) (hput : flows.put p at_ val = ok out) :
    (Wire.onesSum (out.val.drop start) + pair p.val at_.val) % 65535 =
    (Wire.onesSum (p.val.drop start) + val.val) % 65535 := by
  have : p.val.length = p.length := rfl
  obtain ⟨out', hok, hlen, _, hpair, hsame⟩ := Library.ok_of_spec (put_exact_spec p at_ val hat)
  obtain rfl := Library.ok_inj (hput.symm.trans hok)
  rw [← hpair]; exact drop_onesSum_pair_change hlen hstart hle heven (by omega) hsame

theorem amend_drop_onesSum {p out : Slice U8} {cs : Usize} {old new : U16} {start : Nat}
    (hstart : start % 2 = 0) (hle : start ≤ cs.val) (heven : cs.val % 2 = 0)
    (hcs : cs.val + 1 < p.length) (ham : flows.amend p cs old new = ok out) :
    (Wire.onesSum (out.val.drop start) + new.val) % 65535 =
    (Wire.onesSum (p.val.drop start) + old.val) % 65535 := by
  have : p.val.length = p.length := rfl
  obtain ⟨out', hok, hlen, hsame, hpair⟩ := Library.ok_of_spec (amend_exact_spec p cs old new hcs)
  obtain rfl := Library.ok_inj (ham.symm.trans hok)
  have hos := drop_onesSum_pair_change hlen hstart hle heven (by omega) hsame; omega

theorem upper_here_header_ge (hlen : RouterProofs.Flows.HeaderLenSpec) {p : Slice U8}
    {pr : U8} {at_ : Usize} (hup : flows.upper p = ok (.Here pr at_)) :
    (IsV4 p.val → 20 ≤ at_.val) ∧ (¬ IsV4 p.val → 40 ≤ at_.val) := by
  have : p.val.length = p.length := rfl
  obtain ⟨u', hu', hval⟩ := Library.ok_of_spec (RouterProofs.Flows.upper_spec hlen p)
  obtain rfl := Library.ok_inj (hup.symm.trans hu')
  rcases hval with ⟨h20, hge, _, hv4⟩ | ⟨h40, hge, _, hv6⟩
  · have his4 : IsV4 p.val := by unfold IsV4; rw [byte_eq_getElem! p.val 0 (by omega)]; exact hv4
    exact ⟨fun _ => hge, fun h => absurd his4 h⟩
  · have hnot4 : ¬ IsV4 p.val := by unfold IsV4; rw [byte_eq_getElem! p.val 0 (by omega)]; omega
    exact ⟨fun h => absurd h hnot4, fun _ => hge⟩

private theorem upper_here_v4_hl {p : Slice U8} {pr : U8} {at_ : Usize}
    (hu : UpperHerePost p pr at_) (hv4 : IsV4 p.val) : headerLength p.val = at_.val := by
  rcases hu.version with ⟨_, _, hat_hl, _, _⟩ | ⟨hnot4, _, _, _⟩
  · exact hat_hl.symm
  · exact absurd hv4 hnot4

/-! ## `flows.write_addresses` specification -/

/-- Exact byte and checksum postcondition of `flows.write_addresses`. -/
structure WriteAddressesPost (p : Slice U8) (src dst : fictionet_core.addresses.Address)
    (old new : U16) (out : Slice U8) : Prop where
  length : out.length = p.length
  source_eq : source out.val = octetsOf src
  dest_eq : destination out.val = octetsOf dst
  is_v4 : IsV4 out.val ↔ IsV4 p.val
  header_len : headerLength out.val = headerLength p.val
  same : ∀ i < p.length,
    ¬ (if IsV4 p.val then 10 ≤ i ∧ i < 20 else 8 ≤ i ∧ i < 40) →
    byte out.val i = byte p.val i
  old_eq : old.val = Wire.onesSum (source p.val ++ destination p.val)
  new_eq : new.val = Wire.onesSum (octetsOf src ++ octetsOf dst)
  header_sum : IsV4 p.val → 20 ≤ headerLength p.val → headerLength p.val ≤ p.length →
    SameSum (p.val.take (headerLength p.val)) (out.val.take (headerLength p.val))

private theorem splice_parts (l a b : Octets) (i : Nat) (h : i + a.length + b.length ≤ l.length) :
    let q := l.take i ++ a ++ b ++ l.drop (i + a.length + b.length)
    q.length = l.length ∧ part q i a.length = a ∧ part q (i + a.length) b.length = b ∧
    (∀ k < l.length, ¬ (i ≤ k ∧ k < i + a.length + b.length) → byte q k = byte l k) := by
  intro q
  have hpart : ∀ pre mid suf : Octets, part (pre ++ mid ++ suf) pre.length mid.length = mid :=
    fun pre mid suf => by
      unfold part; rw [List.append_assoc, List.drop_left, List.take_left]
  refine ⟨(by simp only [q, List.length_append, List.length_take, List.length_drop]; omega), ?_, ?_, ?_⟩
  · have := hpart (l.take i) a (b ++ l.drop (i + a.length + b.length))
    rw [List.length_take_of_le (by omega)] at this; simpa only [q, List.append_assoc] using this
  · have := hpart (l.take i ++ a) b (l.drop (i + a.length + b.length))
    rw [List.length_append, List.length_take_of_le (by omega)] at this; exact this
  · intro k _ hout; simp only [byte, List.getD_eq_getElem?_getD]; congr 2
    by_cases hlt : k < i
    · simp only [q, List.append_assoc]
      rw [List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take_of_lt hlt]
    · simp only [q]
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_take]; omega),
        List.length_append, List.length_append, List.length_take_of_le (by omega : i ≤ l.length),
        List.getElem?_drop, show i + a.length + b.length + (k - (i + a.length + b.length)) = k by omega]

private theorem write_addresses_v4_post (p p2 p3 : Slice U8) (src4 dst4 : Array U8 4#usize)
    (old new : U16) (hv4 : IsV4 p.val) (h20 : 20 ≤ p.length)
    (hp2 : p2.val = p.val.take 12 ++ src4.val ++ dst4.val ++ p.val.drop 20)
    (hold : old.val = Wire.onesSum (part p.val 12 8))
    (hnew : new.val = Wire.onesSum (part p2.val 12 8))
    (ham : flows.amend p2 10#usize old new = ok p3) :
    WriteAddressesPost p (.V4 src4) (.V4 dst4) old new p3 := by
  have : p.val.length = p.length := rfl; have : p2.val.length = p2.length := rfl
  have : p3.val.length = p3.length := rfl; have h10 : (10#usize : Usize).val = 10 := rfl
  have hs4 : src4.val.length = 4 := src4.property; have hd4 : dst4.val.length = 4 := dst4.property
  have ⟨hp2_len, hpart_src, hpart_dst, hp2_same⟩ := splice_parts p.val src4.val dst4.val 12 (by omega)
  rw [hs4, hd4, ← hp2] at hp2_len hpart_src hpart_dst hp2_same
  obtain ⟨p3', hok, hp3_len, hp3_same, hp3_pair⟩ := Library.ok_of_spec (amend_exact_spec p2 10#usize old new (by omega))
  obtain rfl := Library.ok_inj (ham.symm.trans hok)
  rw [h10] at hp3_same hp3_pair
  have hsame : ∀ i < p.length, ¬ (if IsV4 p.val then 10 ≤ i ∧ i < 20 else 8 ≤ i ∧ i < 40) →
      byte p3.val i = byte p.val i := fun i hi hout => by
    rw [ite_eq_left hv4] at hout; exact (hp3_same i (by omega) (by omega) (by omega)).trans (hp2_same i (by omega) (by omega))
  have hb0 : byte p3.val 0 = byte p.val 0 := hsame 0 (by omega) (by rw [ite_eq_left hv4]; omega)
  have hv4_3 : IsV4 p3.val := by unfold IsV4; rw [hb0]; exact hv4
  have hnew' : new.val = Wire.onesSum (src4.val ++ dst4.val) := by
    rw [← part_append_adjacent p2.val 12 4 4, hpart_src, hpart_dst] at hnew; exact hnew
  refine ⟨hp3_len.trans hp2_len,
    (by unfold source; rw [ite_eq_left hv4_3, part_eq_of_bytes_eq hp3_len (by omega)
        (fun k _ _ => hp3_same k (by omega) (by omega) (by omega))]; exact hpart_src),
    (by unfold destination; rw [ite_eq_left hv4_3, part_eq_of_bytes_eq hp3_len (by omega)
        (fun k _ _ => hp3_same k (by omega) (by omega) (by omega))]; exact hpart_dst),
    ⟨fun _ => hv4, fun _ => hv4_3⟩,
    (by unfold headerLength; rw [ite_eq_left hv4_3, ite_eq_left hv4, hb0]), hsame,
    (by unfold source destination; rw [ite_eq_left hv4, ite_eq_left hv4, part_append_adjacent]; exact hold),
    hnew', ?_⟩
  intro _ hhl20 hhl_le; set hl := headerLength p.val
  have hp2_take : p2.val.take hl =
      (p.val.take hl).take 12 ++ (src4.val ++ dst4.val) ++ (p.val.take hl).drop 20 := by
    rw [hp2, List.append_assoc (p.val.take 12) src4.val dst4.val, List.take_append,
      List.length_append, List.length_take_of_le (by omega : 12 ≤ p.length), List.length_append, hs4, hd4,
      List.take_of_length_le (by simp only [List.length_append, List.length_take, hs4, hd4]; omega),
      List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  have hplen8 : (part p.val 12 8).length = 8 := by simp only [part, List.length_take, List.length_drop]; omega
  have hshift := onesSum_replace_even (p.val.take hl) (part p.val 12 8) (src4.val ++ dst4.val) 12
    (by decide) (by simp only [List.length_take]; omega)
    (by simp only [List.length_append, hs4, hd4]; omega)
    (Or.inl (by omega))
    (by rw [hplen8, ← show part (p.val.take hl) 12 8 = part p.val 12 8 by
          unfold part; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]]
        exact list_split_part (p.val.take hl) 12 8)
  rw [show 12 + (part p.val 12 8).length = 20 by omega, ← hp2_take, ← hold, ← hnew'] at hshift
  have hpair_take : ∀ q : Octets, hl ≤ q.length → pair (q.take hl) 10 = pair q 10 := fun q hq => by
    rw [pair_eq_getElem (q.take hl) 10 (by simp only [List.length_take]; omega),
      pair_eq_getElem q 10 (by omega), List.getElem_take, List.getElem_take]
  have hos := drop_onesSum_pair_change (a := p2.val.take hl) (b := p3.val.take hl) (start := 0) (at_ := 10)
    (by simp only [List.length_take, hp3_len]) (by decide) (by decide) (by decide)
    (by simp only [List.length_take]; omega) (fun i hi h0 h1 => by
      simp only [List.length_take] at hi
      rw [byte_eq_getElem _ i (by simp only [List.length_take]; omega),
        byte_eq_getElem _ i (by simp only [List.length_take]; omega), List.getElem_take, List.getElem_take,
        ← byte_eq_getElem p3.val i (by omega), ← byte_eq_getElem p2.val i (by omega)]
      exact hp3_same i (by omega) h0 h1)
  simp only [List.drop_zero] at hos
  rw [hpair_take p2.val (by omega), hpair_take p3.val (by omega)] at hos
  unfold SameSum; omega

private theorem write_addresses_v6_post (p p2 : Slice U8) (src6 dst6 : Array U8 16#usize)
    (old new : U16) (hnot4 : ¬ IsV4 p.val) (h40 : 40 ≤ p.length)
    (hp2 : p2.val = p.val.take 8 ++ src6.val ++ dst6.val ++ p.val.drop 40)
    (hold : old.val = Wire.onesSum (part p.val 8 32))
    (hnew : new.val = Wire.onesSum (part p2.val 8 32)) :
    WriteAddressesPost p (.V6 src6) (.V6 dst6) old new p2 := by
  have : p.val.length = p.length := rfl; have : p2.val.length = p2.length := rfl
  have hs6 : src6.val.length = 16 := src6.property; have hd6 : dst6.val.length = 16 := dst6.property
  have ⟨hp2_len, hpart_src, hpart_dst, hp2_same⟩ := splice_parts p.val src6.val dst6.val 8 (by omega)
  rw [hs6, hd6, ← hp2] at hp2_len hpart_src hpart_dst hp2_same
  have hsame : ∀ i < p.length, ¬ (if IsV4 p.val then 10 ≤ i ∧ i < 20 else 8 ≤ i ∧ i < 40) →
      byte p2.val i = byte p.val i := fun i hi hout => by rw [ite_eq_right hnot4] at hout; exact hp2_same i (by omega) (by omega)
  have hnot4_2 : ¬ IsV4 p2.val := by
    unfold IsV4; rw [hsame 0 (by omega) (by rw [ite_eq_right hnot4]; omega)]; exact hnot4
  exact ⟨hp2_len, (by unfold source; rw [ite_eq_right hnot4_2]; exact hpart_src),
    (by unfold destination; rw [ite_eq_right hnot4_2]; exact hpart_dst),
    ⟨fun h => absurd h hnot4_2, fun h => absurd h hnot4⟩,
    (by unfold headerLength; rw [ite_eq_right hnot4_2, ite_eq_right hnot4]), hsame,
    (by unfold source destination; rw [ite_eq_right hnot4, ite_eq_right hnot4, part_append_adjacent]; exact hold),
    (by rw [← part_append_adjacent p2.val 8 16 16, hpart_src, hpart_dst] at hnew; exact hnew),
    fun h => absurd h hnot4⟩

private theorem setSlice_pair_eq {N : Usize} (p : Slice U8) (a b : Array U8 N) (i0 i1 i2 : Usize)
    (hi1 : i1.val = i0.val + N.val) (hi2 : i2.val = i1.val + N.val) (hfit : i2.val ≤ p.length) :
    (p.val.setSlice! i0.val a.val).setSlice! i1.val b.val =
      p.val.take i0.val ++ a.val ++ b.val ++ p.val.drop i2.val := by
  have : p.val.length = p.length := rfl
  have hlen1 : (List.setSlice! p.val i0.val a.val).length = p.length := List.length_setSlice! p.val i0.val a.val
  have hprelen : (p.val.take i0.val ++ a.val).length = i1.val := by
    simp only [List.length_append, List.length_take, a.property]; omega
  rw [list_setSlice_eq _ b.val i1.val (by rw [b.property]; omega),
    list_setSlice_eq p.val a.val i0.val (by rw [a.property]; omega),
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, List.drop_eq_nil_of_le (by rw [b.property]; omega), List.nil_append,
    hprelen, a.property, b.property, List.drop_drop]
  congr 1; congr 1; omega

theorem write_addresses_exact_spec (p : Slice U8) (src dst : fictionet_core.addresses.Address)
    (h4 : IsV4 p.val → 20 ≤ p.length ∧
      (octetsOf src).length = 4 ∧ (octetsOf dst).length = 4)
    (h6 : ¬ IsV4 p.val → 40 ≤ p.length ∧
      (octetsOf src).length = 16 ∧ (octetsOf dst).length = 16) :
    flows.write_addresses p src dst ⦃ res =>
      WriteAddressesPost p src dst res.1.1 res.1.2 res.2 ⦄ := by
  unfold flows.write_addresses
  cases src with
  | V4 src4 =>
    have hv4 : IsV4 p.val := by
      by_contra hnot4; have ⟨_, hs16, _⟩ := h6 hnot4; rw [octetsOf_len_v4] at hs16; omega
    have ⟨h20, _, hd4⟩ := h4 hv4
    cases dst with
    | V6 dst6 => rw [octetsOf_len_v6] at hd4; omega
    | V4 dst4 =>
      step as ⟨s, hs, _⟩; step with sum_val_spec s as ⟨old, hold⟩
      rw [show s.val = part p.val 12 8 by rw [hs]; simp only [List.slice, part]] at hold
      step as ⟨s1, back, hs1, _, hback⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩
      have hp1 : (back s3).length = p.length := by rw [hback s3]; simp [Slice.length]
      step as ⟨s4, back1, hs4, _, hback1⟩; step as ⟨s5, hs5⟩; step as ⟨s6, hs6⟩
      have hp2 : (back1 s6).length = p.length := by rw [hback1 s6]; simp [Slice.length, hp1]
      step as ⟨s7, hs7, _⟩; step with sum_val_spec s7 as ⟨new, hnew⟩
      rw [show s7.val = part (back1 s6).val 12 8 by rw [hs7]; simp only [List.slice, part]] at hnew
      have hp2v : (back1 s6).val = p.val.take 12 ++ src4.val ++ dst4.val ++ p.val.drop 20 := by
        rw [hback1 s6, Slice.setSlice!_val, hback s3, Slice.setSlice!_val, hs3, hs2, hs6, hs5,
          Array.val_to_slice, Array.val_to_slice]
        exact setSlice_pair_eq p src4 dst4 12#usize 16#usize 20#usize (by decide) (by decide) (by scalar_tac)
      obtain ⟨p3, hp3_ok, _⟩ := Library.ok_of_spec (amend_exact_spec (back1 s6) 10#usize old new (by scalar_tac))
      rw [hp3_ok, bind_ok, WP.spec_ok]
      exact write_addresses_v4_post p (back1 s6) p3 src4 dst4 old new hv4 h20 hp2v hold hnew hp3_ok
  | V6 src6 =>
    have hnot4 : ¬ IsV4 p.val := by
      intro hv4; have ⟨_, hs4, _⟩ := h4 hv4; rw [octetsOf_len_v6] at hs4; omega
    have ⟨h40, _, hd6⟩ := h6 hnot4
    cases dst with
    | V4 dst4 => rw [octetsOf_len_v4] at hd6; omega
    | V6 dst6 =>
      step as ⟨s, hs, _⟩; step with sum_val_spec s as ⟨old, hold⟩
      rw [show s.val = part p.val 8 32 by rw [hs]; simp only [List.slice, part]] at hold
      step as ⟨s1, back, hs1, _, hback⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩
      have hp1 : (back s3).length = p.length := by rw [hback s3]; simp [Slice.length]
      step as ⟨s4, back1, hs4, _, hback1⟩; step as ⟨s5, hs5⟩; step as ⟨s6, hs6⟩
      have hp2 : (back1 s6).length = p.length := by rw [hback1 s6]; simp [Slice.length, hp1]
      step as ⟨s7, hs7, _⟩; step with sum_val_spec s7 as ⟨new, hnew⟩
      rw [show s7.val = part (back1 s6).val 8 32 by rw [hs7]; simp only [List.slice, part]] at hnew
      have hp2v : (back1 s6).val = p.val.take 8 ++ src6.val ++ dst6.val ++ p.val.drop 40 := by
        rw [hback1 s6, Slice.setSlice!_val, hback s3, Slice.setSlice!_val, hs3, hs2, hs6, hs5,
          Array.val_to_slice, Array.val_to_slice]
        exact setSlice_pair_eq p src6 dst6 8#usize 24#usize 40#usize (by decide) (by decide) (by scalar_tac)
      exact write_addresses_v6_post p (back1 s6) src6 dst6 old new hnot4 h40 hp2v hold hnew

/-! ## `flows.write_port` specification -/

/-- Exact byte and checksum postcondition of `flows.write_port`. -/
structure WritePortPost (p : Slice U8) (at_ : Usize) (port : U16) (is_summed : Bool)
    (cs : Usize) (out : Slice U8) : Prop where
  length : out.length = p.length
  port_eq : pair out.val at_.val = port.val
  same : ∀ i < p.length, i ≠ at_.val → i ≠ at_.val + 1 →
    (is_summed = true → i ≠ cs.val ∧ i ≠ cs.val + 1) → byte out.val i = byte p.val i
  drop_sum : ∀ start, start % 2 = 0 → start ≤ at_.val → start ≤ cs.val →
    is_summed = true → SameSum (p.val.drop start) (out.val.drop start)

theorem write_port_exact_spec (p : Slice U8) (at_ : Usize) (port : U16) (is_summed : Bool)
    (cs : Usize) (hat : at_.val + 1 < p.length) (hat_even : at_.val % 2 = 0)
    (hcs : is_summed = true → cs.val + 1 < p.length ∧ cs.val % 2 = 0)
    (hdisj : is_summed = true → at_.val + 1 < cs.val ∨ cs.val + 1 < at_.val) :
    flows.write_port p at_ port is_summed cs ⦃ out =>
      WritePortPost p at_ port is_summed cs out ⦄ := by
  unfold flows.write_port
  step with port_at_val_spec p at_ hat as ⟨old, hold⟩
  obtain ⟨p1, hp1_ok, hp1_len, _, hp1_pair, hp1_same⟩ := Library.ok_of_spec (put_exact_spec p at_ port hat)
  rw [hp1_ok, bind_ok]
  cases is_summed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨hp1_len, hp1_pair, fun i hi h0 h1 _ => hp1_same i hi h0 h1, fun _ _ _ _ hc => by cases hc⟩
  | true =>
    simp only [↓reduceIte]
    have ⟨hcs_lt, hcs_even⟩ := hcs rfl; have hdisj' := hdisj rfl
    obtain ⟨out, hout_ok, hout_len, hout_same, _⟩ :=
      Library.ok_of_spec (amend_exact_spec p1 cs old port (by omega))
    have : p1.val.length = p1.length := rfl; have : out.val.length = out.length := rfl
    rw [hout_ok, WP.spec_ok]
    refine ⟨hout_len.trans hp1_len,
      (by
        rw [← hp1_pair]
        exact pair_eq_of_bytes_eq hout_len
          (fun _ => hout_same at_.val (by omega) (by omega) (by omega))
          (fun _ => hout_same (at_.val + 1) (by omega) (by omega) (by omega))),
      fun i hi h0 h1 hc => (hout_same i (by omega) (hc rfl).1 (hc rfl).2).trans (hp1_same i hi h0 h1),
      fun start hst hle_at hle_cs _ => by
        have h1 := put_drop_onesSum hst hle_at hat_even hat hp1_ok
        have h2 := amend_drop_onesSum hst hle_cs hcs_even (by omega) hout_ok
        rw [← hold] at h1; unfold SameSum; omega⟩

/-! ## `flows.write_direct` -> `RouterAccept.Readdressed` and `RouterAccept.Says` -/

private theorem spec_bind {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop} (hm : m ⦃ P ⦄) (hf : ∀ a, P a → f a ⦃ Q ⦄) :
    (Std.bind m f) ⦃ Q ⦄ := by
  obtain ⟨a, ha, hpa⟩ := Library.ok_of_spec hm; rw [ha, bind_ok]; exact hf a hpa

private theorem ports_disj_cs {p : Slice U8} {pr : U8} {at_ : Usize} {ports : flows.Ports}
    (hpost : PortsOfHerePost p pr at_ ports) :
    ∀ a, ((portOffsets ports).1 = some a ∨ (portOffsets ports).2 = some a) →
      a + 1 < checksumAt pr.val at_.val ∨ checksumAt pr.val at_.val + 1 < a := by
  intro a ha
  have hicmp_cs : ∀ x y, (pr.val, byte p.val at_.val) = (if IsV4 p.val then (1, x) else (58, y)) →
      checksumAt pr.val at_.val = at_.val + 2 := fun x y hkind => by
    have hpr : pr.val = 1 ∨ pr.val = 58 := by
      by_cases hv4 : IsV4 p.val
      · rw [ite_eq_left hv4] at hkind; exact Or.inl (congrArg Prod.fst hkind)
      · rw [ite_eq_right hv4] at hkind; exact Or.inr (congrArg Prod.fst hkind)
    unfold checksumAt; rcases hpr with h1 | h58 <;> rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hdet := hpost.detail
  cases ports with
  | Both b =>
    obtain ⟨rfl, _, _, htu⟩ := hdet; simp only [portOffsets, Option.some.injEq] at ha; unfold checksumAt
    rcases htu with h6 | h17
    · rw [ite_eq_left h6]; omega
    · rw [ite_eq_right (by omega), ite_eq_left h17]; omega
  | Source b =>
    obtain ⟨hb, _, _, hkind⟩ := hdet; simp only [portOffsets, Option.some.injEq, reduceCtorEq, or_false] at ha
    rw [hicmp_cs 8 128 hkind]; omega
  | Destination b =>
    obtain ⟨hb, _, _, hkind⟩ := hdet; simp only [portOffsets, Option.some.injEq, reduceCtorEq, false_or] at ha
    rw [hicmp_cs 0 129 hkind]; omega

theorem covered_onesSum_of_same_addrs {p q : Octets} {pr start : Nat}
    (hsrc : source q = source p) (hdst : destination q = destination p)
    (hsrc_len : (source p ++ destination p).length % 2 = 0)
    (hdrop : SameSum (p.drop start) (q.drop start)) :
    SameSum (covered pr start p) (covered pr start q) := by
  unfold covered
  by_cases h1 : pr = 1
  · simp only [h1, ↓reduceIte, List.nil_append]; exact hdrop
  · simp only [h1, ↓reduceIte, hsrc, hdst]; apply sameSum_of_append hsrc_len hsrc_len
    unfold SameSum at hdrop; omega

private theorem is_summed_step {p p1 : Slice U8} {src dst : fictionet_core.addresses.Address}
    {old new : U16} {pr : U8} {at_ cs cs2 : Usize}
    (hwa : WriteAddressesPost p src dst old new p1)
    (hat_ge : if IsV4 p.val then 20 ≤ at_.val else 40 ≤ at_.val)
    (hcs_eq : cs.val = checksumAt pr.val at_.val) (hcs_ge : at_.val + 2 ≤ cs.val)
    (hcs2 : cs2.val = cs.val + 2) :
    ∃ is_summed,
      (if Slice.len p1 >= cs2 then do
        let i2 ← flows.port_at p1 cs
        ok (¬ ((pr = fictionet_proto_ip.ip.protocol.UDP) && (i2 = 0#u16)))
      else ok false) = ok is_summed ∧
      (is_summed = true ↔
        checksumAt pr.val at_.val + 2 ≤ p.length ∧
        ¬ (pr.val = 17 ∧ pair p.val (checksumAt pr.val at_.val) = 0)) := by
  have : p.val.length = p.length := rfl; have : p1.val.length = p1.length := rfl
  have hp1_len := hwa.length
  have hudp_v : fictionet_proto_ip.ip.protocol.UDP = 17#u8 := by unfold fictionet_proto_ip.ip.protocol.UDP; rfl
  by_cases hge_cs : Slice.len p1 >= cs2
  · rw [ite_eq_left hge_cs]
    have hge_v : cs2.val ≤ p1.length := by scalar_tac
    obtain ⟨v, hv_ok, hvv⟩ := Library.ok_of_spec (port_at_val_spec p1 cs (by omega))
    rw [hv_ok, bind_ok]
    have hcs_out : ∀ k, k = cs.val ∨ k = cs.val + 1 →
        ¬ (if IsV4 p.val then 10 ≤ k ∧ k < 20 else 8 ≤ k ∧ k < 40) := fun k hk => by
      by_cases hv4 : IsV4 p.val
      · rw [ite_eq_left hv4] at hat_ge ⊢; omega
      · rw [ite_eq_right hv4] at hat_ge ⊢; omega
    have hp1_cs : pair p1.val cs.val = pair p.val cs.val :=
      pair_eq_of_bytes_eq hp1_len (fun _ => hwa.same cs.val (by omega) (hcs_out _ (Or.inl rfl)))
        (fun _ => hwa.same (cs.val + 1) (by omega) (hcs_out _ (Or.inr rfl)))
    refine ⟨_, rfl, ?_⟩; rw [hudp_v, ← hcs_eq]
    have h17_iff : pr = 17#u8 ↔ pr.val = 17 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    have hv0_iff : v = 0#u16 ↔ pair p.val cs.val = 0 :=
      ⟨fun h => by rw [← hp1_cs, ← hvv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hvv, hp1_cs, h]; rfl)⟩
    simp only [decide_eq_true_eq, Bool.and_eq_true, h17_iff, hv0_iff]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hge_cs]
    exact ⟨false, rfl, (fun hc => by cases hc), (fun ⟨hle, _⟩ => absurd (by scalar_tac) hge_cs)⟩

private theorem addr_amend_step {p p1 : Slice U8} {src dst : fictionet_core.addresses.Address}
    {old new : U16} {pr : U8} {at_ cs : Usize} {is_summed : Bool}
    (hwa : WriteAddressesPost p src dst old new p1) (hu : UpperHerePost p pr at_)
    (hat_ge : if IsV4 p.val then 20 ≤ at_.val else 40 ≤ at_.val)
    (hcs_eq : cs.val = checksumAt pr.val at_.val) (hcs_ge : at_.val + 2 ≤ cs.val)
    (hcs_fit : is_summed = true → cs.val + 1 < p.length) :
    ∃ p2,
      (if is_summed && (pr != fictionet_proto_ip.ip.protocol.ICMP)
        then flows.amend p1 cs old new else ok p1) = ok p2 ∧
      p2.length = p.length ∧ source p2.val = octetsOf src ∧
      destination p2.val = octetsOf dst ∧ (IsV4 p2.val ↔ IsV4 p.val) ∧
      (∀ i < p.length, ¬ (if IsV4 p.val then 10 ≤ i ∧ i < 20 else 8 ≤ i ∧ i < 40) →
        (is_summed = true → i ≠ cs.val ∧ i ≠ cs.val + 1) → byte p2.val i = byte p.val i) ∧
      (IsV4 p.val → SameSum (p.val.take (headerLength p.val)) (p2.val.take (headerLength p.val))) ∧
      (is_summed = true → SameSum (covered pr.val at_.val p.val) (covered pr.val at_.val p2.val)) := by
  have : p.val.length = p.length := rfl; have : p1.val.length = p1.length := rfl
  have hp1_len := hwa.length
  have hp1_drop : p1.val.drop at_.val = p.val.drop at_.val :=
    drop_eq_of_bytes_eq hp1_len fun i hi hge => hwa.same i (by omega) (by
      by_cases hv4 : IsV4 p.val
      · rw [ite_eq_left hv4] at hat_ge ⊢; omega
      · rw [ite_eq_right hv4] at hat_ge ⊢; omega)
  have h1_hdr : IsV4 p.val → SameSum (p.val.take (headerLength p.val)) (p1.val.take (headerLength p.val)) := fun hv4 => by
    have hhl := upper_here_v4_hl hu hv4; rw [ite_eq_left hv4] at hat_ge
    exact hwa.header_sum hv4 (by omega) (by rw [hhl]; exact hu.at_le)
  cases is_summed with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨p1, rfl, hp1_len, hwa.source_eq, hwa.dest_eq, hwa.is_v4, fun i hi hout _ => hwa.same i hi hout, h1_hdr, fun hc => by cases hc⟩
  | true =>
    have hcs_lt := hcs_fit rfl
    have hicmp_v : fictionet_proto_ip.ip.protocol.ICMP = 1#u8 := by unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
    simp only [Bool.true_and, hicmp_v]
    by_cases hpr1 : pr = 1#u8
    · rw [show (pr != 1#u8) = false by rw [hpr1]; rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨p1, rfl, hp1_len, hwa.source_eq, hwa.dest_eq, hwa.is_v4, fun i hi hout _ => hwa.same i hi hout, h1_hdr,
        fun _ => by unfold covered; simp only [show pr.val = 1 by rw [hpr1]; rfl, ↓reduceIte, List.nil_append, hp1_drop]; rfl⟩
    · rw [bne_iff_ne.mpr hpr1]; simp only [↓reduceIte]
      have hcs_even : cs.val % 2 = 0 := by rw [hcs_eq]; exact checksumAt_even _ _ hu.at_even
      obtain ⟨p2, hp2_ok, hp2_len, hp2_same, _⟩ := Library.ok_of_spec (amend_exact_spec p1 cs old new (by omega))
      have : p2.val.length = p2.length := rfl
      have hat1_ge : if IsV4 p1.val then 20 ≤ cs.val else 40 ≤ cs.val := by
        rw [ite_isV4 hwa.is_v4]; by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hat_ge ⊢ <;> omega
      have ⟨hv4_12, hsrc12, hdst12, _⟩ := addrs_eq_of_ge_start hp2_len hat1_ge (by omega) (fun i hi => hp2_same i (by omega) (by omega) (by omega))
      refine ⟨p2, hp2_ok, hp2_len.trans hp1_len, hsrc12.trans hwa.source_eq, hdst12.trans hwa.dest_eq, hv4_12.trans hwa.is_v4,
        fun i hi hout hne => (hp2_same i (by omega) (hne trivial).1 (hne trivial).2).trans (hwa.same i hi hout),
        fun hv4 => by
          have hhl := upper_here_v4_hl hu hv4; have := hu.at_le
          rw [take_eq_of_bytes_eq hp2_len (by omega) (fun i hi => hp2_same i (by omega) (by omega) (by omega))]
          exact h1_hdr hv4,
        fun _ => by
          have hsd_even := source_dst_len_even (p := p.val) (by
            by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hat_ge ⊢ <;> (have := hu.at_le; omega))
          have hsd1_even : (octetsOf src ++ octetsOf dst).length % 2 = 0 := by
            have h1 := octetsOf_len_eq src; have h2 := octetsOf_len_eq dst; simp only [List.length_append]; omega
          have hne1 : pr.val ≠ 1 := fun h => hpr1 (UScalar.eq_of_val_eq h)
          unfold covered; simp only [hne1, ↓reduceIte, hsrc12.trans hwa.source_eq, hdst12.trans hwa.dest_eq]
          apply sameSum_of_append hsd_even hsd1_even
          have ham_d := amend_drop_onesSum hu.at_even (by omega) hcs_even (by omega) hp2_ok
          rw [hp1_drop, hwa.old_eq, hwa.new_eq] at ham_d; omega⟩

private theorem write_ports_step {p p2 : Slice U8} {pr : U8} {at_ cs : Usize} {ports : flows.Ports}
    {flow : flows.Flow} {is_summed : Bool}
    (hpost : PortsOfHerePost p pr at_ ports) (hat_even : at_.val % 2 = 0)
    (hp2_len : p2.length = p.length) (hcs_eq : cs.val = checksumAt pr.val at_.val)
    (hcs_ge : at_.val + 2 ≤ cs.val)
    (hcs_ok : is_summed = true → cs.val + 1 < p.length ∧ cs.val % 2 = 0)
    (hside : match ports with
      | .Both _ => True | .Source _ => flow.destination.port = 0#u16
      | .Destination _ => flow.source.port = 0#u16) :
    let free : Nat → Prop := fun i =>
      ∃ a, ((portOffsets ports).1 = some a ∨ (portOffsets ports).2 = some a) ∧ (i = a ∨ i = a + 1)
    ∃ p3,
      (match ports with
        | .Both a => do let p4 ← flows.write_port p2 a flow.source.port is_summed cs; let i2 ← a + 2#usize
                        flows.write_port p4 i2 flow.destination.port is_summed cs
        | .Source a => flows.write_port p2 a flow.source.port is_summed cs
        | .Destination a => flows.write_port p2 a flow.destination.port is_summed cs) = ok p3 ∧
      p3.length = p.length ∧ PortIs p3.val (portOffsets ports).1 flow.source.port ∧
      PortIs p3.val (portOffsets ports).2 flow.destination.port ∧
      (∀ i < p.length, ¬ free i → (is_summed = true → i ≠ cs.val ∧ i ≠ cs.val + 1) → byte p3.val i = byte p2.val i) ∧
      (∀ i < at_.val, byte p3.val i = byte p2.val i) ∧
      (is_summed = true → SameSum (p2.val.drop at_.val) (p3.val.drop at_.val)) := by
  intro free; have hdisj := ports_disj_cs hpost; have hdet := hpost.detail
  have hcs_p2 : is_summed = true → cs.val + 1 < p2.length ∧ cs.val % 2 = 0 :=
    fun h => ⟨(by have := (hcs_ok h).1; omega), (hcs_ok h).2⟩
  cases ports with
  | Both a =>
    obtain ⟨ha_eq, ha_even, ha4, _⟩ := hdet; subst a
    obtain ⟨p4, hp4_ok, hp4⟩ := Library.ok_of_spec (write_port_exact_spec p2 at_ flow.source.port is_summed cs
      (by omega) ha_even hcs_p2 (fun _ => by rw [hcs_eq]; exact hdisj at_.val (Or.inl rfl)))
    have hp4_len := hp4.length
    obtain ⟨a2, ha2_ok, ha2v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
    have ha2e : a2.val = at_.val + 2 := by scalar_tac
    obtain ⟨p3, hp3_ok, hp3⟩ := Library.ok_of_spec (write_port_exact_spec p4 a2 flow.destination.port is_summed cs
      (by omega) (by omega) (fun h => ⟨(by have := (hcs_ok h).1; omega), (hcs_ok h).2⟩)
      (fun _ => by rw [ha2e, hcs_eq]; exact hdisj (at_.val + 2) (Or.inr rfl)))
    have : p4.val.length = p4.length := rfl; have : p3.val.length = p3.length := rfl
    have hp3_len := hp3.length
    have hd1 : at_.val + 1 < cs.val ∨ cs.val + 1 < at_.val := by rw [hcs_eq]; exact hdisj at_.val (Or.inl rfl)
    refine ⟨p3, by dsimp only; rw [hp4_ok, bind_ok, ha2_ok, bind_ok, hp3_ok],
      hp3_len.trans (hp4_len.trans hp2_len),
      portIs_some_of_pair _ _ _ (by
        rw [← hp4.port_eq]
        exact pair_eq_of_bytes_eq hp3_len
          (fun _ => hp3.same at_.val (by omega) (by omega) (by omega) (fun _ => by omega))
          (fun _ => hp3.same (at_.val + 1) (by omega) (by omega) (by omega) (fun _ => by omega))),
      portIs_some_of_pair _ _ _ (by rw [← ha2e]; exact hp3.port_eq),
      fun i hi hnf hcs_ne => (hp3.same i (by omega)
          (fun h => hnf ⟨at_.val + 2, Or.inr rfl, Or.inl (h.trans ha2e)⟩)
          (fun h => hnf ⟨at_.val + 2, Or.inr rfl, Or.inr (by omega)⟩) hcs_ne).trans
        (hp4.same i (by omega) (fun h => hnf ⟨at_.val, Or.inl rfl, Or.inl h⟩)
          (fun h => hnf ⟨at_.val, Or.inl rfl, Or.inr h⟩) hcs_ne),
      fun i hi => (hp3.same i (by omega) (by omega) (by omega) (fun _ => by omega)).trans
        (hp4.same i (by omega) (by omega) (by omega) (fun _ => by omega)),
      fun hsm => sameSum_trans (hp4.drop_sum at_.val hat_even (Nat.le_refl _) (by omega) hsm)
        (hp3.drop_sum at_.val hat_even (by omega) (by omega) hsm)⟩
  | Source a =>
    obtain ⟨ha_eq, ha_even, ha8, _⟩ := hdet
    obtain ⟨p3, hp3_ok, hp3⟩ := Library.ok_of_spec (write_port_exact_spec p2 a flow.source.port is_summed cs
      (by omega) ha_even hcs_p2 (fun _ => by rw [hcs_eq]; exact hdisj a.val (Or.inl rfl)))
    exact ⟨p3, by dsimp only; exact hp3_ok, hp3.length.trans hp2_len,
      portIs_some_of_pair p3.val a.val flow.source.port hp3.port_eq,
      (by rw [hside]; exact portIs_none p3.val),
      fun i hi hnf hcs_ne => hp3.same i (by omega) (fun h => hnf ⟨a.val, Or.inl rfl, Or.inl h⟩)
        (fun h => hnf ⟨a.val, Or.inl rfl, Or.inr h⟩) hcs_ne,
      fun i hi => hp3.same i (by omega) (by omega) (by omega) (fun _ => by omega),
      fun hsm => hp3.drop_sum at_.val hat_even (by omega) (by omega) hsm⟩
  | Destination a =>
    obtain ⟨ha_eq, ha_even, ha8, _⟩ := hdet
    obtain ⟨p3, hp3_ok, hp3⟩ := Library.ok_of_spec (write_port_exact_spec p2 a flow.destination.port is_summed cs
      (by omega) ha_even hcs_p2 (fun _ => by rw [hcs_eq]; exact hdisj a.val (Or.inr rfl)))
    exact ⟨p3, by dsimp only; exact hp3_ok, hp3.length.trans hp2_len,
      (by rw [hside]; exact portIs_none p3.val),
      portIs_some_of_pair p3.val a.val flow.destination.port hp3.port_eq,
      fun i hi hnf hcs_ne => hp3.same i (by omega) (fun h => hnf ⟨a.val, Or.inr rfl, Or.inl h⟩)
        (fun h => hnf ⟨a.val, Or.inr rfl, Or.inr h⟩) hcs_ne,
      fun i hi => hp3.same i (by omega) (by omega) (by omega) (fun _ => by omega),
      fun hsm => hp3.drop_sum at_.val hat_even (by omega) (by omega) hsm⟩

private theorem udp_zero_fixup_says {p p3 p4 : Slice U8} {pr : U8} {at_ cs : Usize}
    {ports : flows.Ports} {flow : flows.Flow}
    (hu : UpperHerePost p pr at_) (hpost : PortsOfHerePost p pr at_ ports)
    (hat_ge : if IsV4 p.val then 20 ≤ at_.val else 40 ≤ at_.val)
    (hcs_eq : cs.val = checksumAt pr.val at_.val) (hcs_ge : at_.val + 2 ≤ cs.val)
    (hcond : checksumAt pr.val at_.val + 2 ≤ p.length ∧
      ¬ (pr.val = 17 ∧ pair p.val (checksumAt pr.val at_.val) = 0))
    (hp3_ps : PortIs p3.val (portOffsets ports).1 flow.source.port)
    (hp3_pd : PortIs p3.val (portOffsets ports).2 flow.destination.port)
    (hp3_readdr : Readdressed pr.val at_.val
      (fun i => ∃ a, ((portOffsets ports).1 = some a ∨ (portOffsets ports).2 = some a) ∧ (i = a ∨ i = a + 1))
      (octetsOf flow.source.address) (octetsOf flow.destination.address) p.val p3.val)
    (hp3_v4 : IsV4 p3.val ↔ IsV4 p.val) (hz : pair p3.val cs.val = 0)
    (hput : flows.put p3 cs 65535#u16 = ok p4) : Says flow p.val p4.val := by
  have : p.val.length = p.length := rfl; have : p3.val.length = p3.length := rfl; have hlen3 := hp3_readdr.length
  obtain ⟨p4', hok, hp4_len, _, _, hp4_same⟩ := Library.ok_of_spec (put_exact_spec p3 cs 65535#u16 (by omega))
  obtain rfl := Library.ok_inj (hput.symm.trans hok)
  have : p4.val.length = p4.length := rfl; have hdisj := ports_disj_cs hpost
  have hcs3_ge : if IsV4 p3.val then 20 ≤ cs.val else 40 ≤ cs.val := by
    rw [ite_isV4 hp3_v4]; by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hat_ge ⊢ <;> omega
  have ⟨_, hsrc34, hdst34, _⟩ :=
    addrs_eq_of_ge_start hp4_len hcs3_ge (by omega) (fun i hi => hp4_same i (by omega) (by omega) (by omega))
  have hport_pres : ∀ (o : Option Nat) (port : U16), (∀ a, o = some a → a + 1 < cs.val ∨ cs.val + 1 < a) →
      PortIs p3.val o port → PortIs p4.val o port := fun o port hd hpi => by
    cases o with
    | none => simp only [PortIs, Option.map_none, Option.getD_none] at hpi ⊢; exact hpi
    | some a =>
      have := hd a rfl; simp only [PortIs, Option.map_some, Option.getD_some] at hpi ⊢
      rw [pair_eq_of_bytes_eq hp4_len (fun _ => hp4_same a (by omega) (by omega) (by omega))
        (fun _ => hp4_same (a + 1) (by omega) (by omega) (by omega))]; exact hpi
  refine ⟨pr.val, at_.val, (portOffsets ports).1, (portOffsets ports).2, hu.upper_eq, hpost.ports_at,
    hport_pres _ _ (fun a ha => by rw [hcs_eq]; exact hdisj a (Or.inl ha)) hp3_ps,
    hport_pres _ _ (fun a ha => by rw [hcs_eq]; exact hdisj a (Or.inr ha)) hp3_pd,
    hp4_len.trans hlen3, hsrc34.trans hp3_readdr.source, hdst34.trans hp3_readdr.destination,
    fun i hi hnf hout hc0 hc1 =>
      (hp4_same i (by omega) (by omega) (by omega)).trans (hp3_readdr.same i hi hnf hout hc0 hc1),
    fun hv4 => by
      have hhl := upper_here_v4_hl hu hv4; have := hu.at_le
      rw [take_eq_of_bytes_eq hp4_len (by omega) (fun i hi => hp4_same i (by omega) (by omega) (by omega))]; exact hp3_readdr.header hv4, ?_⟩
  rw [ite_eq_left hcond]; have h3cs := hp3_readdr.checksum; rw [ite_eq_left hcond] at h3cs
  have hdrop34 : SameSum (p3.val.drop at_.val) (p4.val.drop at_.val) := by
    have h1 := put_drop_onesSum hu.at_even (by omega) (by rw [hcs_eq]; exact checksumAt_even _ _ hu.at_even) (by omega) hput
    rw [hz, show (65535#u16 : U16).val = 65535 from rfl] at h1; unfold SameSum; omega
  have hsd3_even := source_dst_len_even (p := p3.val) (by
    rw [ite_isV4 hp3_v4]; by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hat_ge ⊢ <;> (have := hu.at_le; omega))
  exact sameSum_trans h3cs (covered_onesSum_of_same_addrs hsrc34 hdst34 hsd3_even hdrop34)

theorem write_direct_says_spec (hlen : RouterProofs.Flows.HeaderLenSpec)
    (p : Slice U8) (pr : U8) (at_ : Usize) (ports : flows.Ports) (flow : flows.Flow)
    (hup : flows.upper p = ok (.Here pr at_))
    (hpo : flows.ports_of p (.Here pr at_) = ok (.Ok (some ports)))
    (hmax : p.length + 18 ≤ Usize.max)
    (hfam_s : IsV4 p.val ↔ (octetsOf flow.source.address).length = 4)
    (hfam_d : IsV4 p.val ↔ (octetsOf flow.destination.address).length = 4)
    (hside : match ports with
      | .Both _ => True | .Source _ => flow.destination.port = 0#u16
      | .Destination _ => flow.source.port = 0#u16) :
    flows.write_direct p (.Here pr at_) flow ⦃ res => res.1 = .Ok () ∧ Says flow p.val res.2.val ⦄ := by
  have : p.val.length = p.length := rfl; have hu := upper_here_spec hlen hup
  have hge := upper_here_header_ge hlen hup; have hpost := ports_of_here_spec hlen hup hpo
  have hat_ge : if IsV4 p.val then 20 ≤ at_.val else 40 ≤ at_.val := by
    by_cases hv4 : IsV4 p.val <;> [rw [ite_eq_left hv4]; rw [ite_eq_right hv4]]
    · exact hge.1 hv4
    · exact hge.2 hv4
  unfold flows.write_direct; rw [hpo, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have h16 : ∀ a : fictionet_core.addresses.Address,
      ¬ IsV4 p.val → (IsV4 p.val ↔ (octetsOf a).length = 4) → (octetsOf a).length = 16 :=
    fun a hnot4 hiff => (octetsOf_len_eq a).elim (fun h4 => absurd (hiff.mpr h4) hnot4) id
  obtain ⟨⟨⟨old, new⟩, p1⟩, hwa_ok, hwa⟩ := Library.ok_of_spec
    (write_addresses_exact_spec p flow.source.address flow.destination.address
      (fun hv4 => ⟨(by have := hge.1 hv4; have := hu.at_le; omega), hfam_s.mp hv4, hfam_d.mp hv4⟩)
      (fun hnot4 => ⟨(by have := hge.2 hnot4; have := hu.at_le; omega), h16 _ hnot4 hfam_s, h16 _ hnot4 hfam_d⟩))
  dsimp only at hwa; simp only [hwa_ok, bind_ok, uncurry_apply_pair]
  refine spec_bind (P := fun cs => cs.val = checksumAt pr.val at_.val ∧ at_.val + 2 ≤ cs.val ∧ cs.val ≤ at_.val + 16) ?_ ?_
  · split
    · apply WP.spec_mono (Usize.add_spec (x := at_) (y := 16#usize) (by have := hu.at_le; scalar_tac))
      intro cs hcs; rw [show checksumAt (6#8#uscalar : U8).val at_.val = at_.val + 16 from rfl]; scalar_tac
    · apply WP.spec_mono (Usize.add_spec (x := at_) (y := 6#usize) (by have := hu.at_le; scalar_tac))
      intro cs hcs; rw [show checksumAt (17#8#uscalar : U8).val at_.val = at_.val + 6 from rfl]; scalar_tac
    · rename_i h6 h17
      apply WP.spec_mono (Usize.add_spec (x := at_) (y := 2#usize) (by have := hu.at_le; scalar_tac))
      intro cs hcs
      rw [show checksumAt pr.val at_.val = at_.val + 2 by
        unfold checksumAt
        rw [ite_eq_right (show pr.val ≠ 6 from fun h => h6 (UScalar.eq_of_val_eq h)),
          ite_eq_right (show pr.val ≠ 17 from fun h => h17 (UScalar.eq_of_val_eq h))]]
      scalar_tac
  · intro cs ⟨hcs_eq, hcs_ge, _⟩
    have hcs_even : cs.val % 2 = 0 := by rw [hcs_eq]; exact checksumAt_even _ _ hu.at_even
    have := hu.at_le; step as ⟨cs2, hcs2⟩
    obtain ⟨is_summed, hsm_ok, hsm_iff⟩ := is_summed_step hwa hat_ge hcs_eq hcs_ge hcs2
    rw [hsm_ok, bind_ok]
    obtain ⟨p2, hp2_ok, hp2_len, hp2_src, hp2_dst, hp2_v4, hp2_same, hp2_hdr, hp2_cov⟩ :=
      addr_amend_step hwa hu hat_ge hcs_eq hcs_ge (fun h => by have := (hsm_iff.mp h).1; omega)
    rw [hp2_ok, bind_ok]
    refine spec_bind (P := fun p3 =>
      p3.length = p.length ∧ PortIs p3.val (portOffsets ports).1 flow.source.port ∧
      PortIs p3.val (portOffsets ports).2 flow.destination.port ∧
      (∀ i < p.length, ¬ (∃ a, ((portOffsets ports).1 = some a ∨ (portOffsets ports).2 = some a) ∧ (i = a ∨ i = a + 1)) →
        (is_summed = true → i ≠ cs.val ∧ i ≠ cs.val + 1) → byte p3.val i = byte p2.val i) ∧
      (∀ i < at_.val, byte p3.val i = byte p2.val i) ∧
      (is_summed = true → SameSum (p2.val.drop at_.val) (p3.val.drop at_.val))) ?_ ?_
    · obtain ⟨p3, hp3_ok, hrest⟩ := write_ports_step (flow := flow) hpost hu.at_even hp2_len hcs_eq hcs_ge
        (fun h => ⟨(by have := (hsm_iff.mp h).1; omega), hcs_even⟩) (by cases ports <;> exact hside)
      cases ports <;> (dsimp only at hp3_ok ⊢; rw [hp3_ok, WP.spec_ok]; exact hrest)
    · intro p3 ⟨hp3_len, hp3_ps, hp3_pd, hp3_same, hp3_pre, hp3_drop⟩
      have : p2.val.length = p2.length := rfl; have : p3.val.length = p3.length := rfl
      have ⟨hp3_v4_2, hp3_src_2, hp3_dst_2, _⟩ :=
        addrs_eq_of_ge_start (by omega) (by rw [ite_isV4 hp2_v4]; exact hat_ge) (by omega) hp3_pre
      have hp3_v4 : IsV4 p3.val ↔ IsV4 p.val := hp3_v4_2.trans hp2_v4
      have hp3_readdr : Readdressed pr.val at_.val
          (fun i => ∃ a, ((portOffsets ports).1 = some a ∨ (portOffsets ports).2 = some a) ∧ (i = a ∨ i = a + 1))
          (octetsOf flow.source.address) (octetsOf flow.destination.address) p.val p3.val := by
        refine ⟨hp3_len, hp3_src_2.trans hp2_src, hp3_dst_2.trans hp2_dst,
          fun i hi hnf hout hc0 hc1 => (hp3_same i hi hnf (fun _ => ⟨(by omega), (by omega)⟩)).trans
            (hp2_same i hi hout (fun _ => ⟨(by omega), (by omega)⟩)),
          fun hv4 => by
            have hhl := upper_here_v4_hl hu hv4
            rw [take_eq_of_bytes_eq (by omega) (by omega) (fun i hi => hp3_pre i (by omega))]; exact hp2_hdr hv4, ?_⟩
        by_cases hcond : checksumAt pr.val at_.val + 2 ≤ p.length ∧ ¬ (pr.val = 17 ∧ pair p.val (checksumAt pr.val at_.val) = 0)
        · rw [ite_eq_left hcond]; have hsm := hsm_iff.mpr hcond
          have hsd2_even := source_dst_len_even (p := p2.val) (by
            rw [ite_isV4 hp2_v4]; by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hat_ge ⊢ <;> omega)
          exact sameSum_trans (hp2_cov hsm) (covered_onesSum_of_same_addrs hp3_src_2 hp3_dst_2 hsd2_even (hp3_drop hsm))
        · rw [ite_eq_right hcond]
          have hsm : is_summed = false := by
            cases hb : is_summed with | false => rfl | true => exact absurd (hsm_iff.mp hb) hcond
          have hdisj := ports_disj_cs hpost
          have hcs_byte : ∀ j, j = cs.val ∨ j = cs.val + 1 → j < p.length → byte p3.val j = byte p.val j :=
            fun j hj hlt => (hp3_same j hlt (fun ⟨a, ha, _⟩ => by have := hdisj a ha; omega) (by rw [hsm]; intro hc; cases hc)).trans
              (hp2_same j hlt (by by_cases hv4 : IsV4 p.val <;> simp only [hv4, ↓reduceIte] at hat_ge ⊢ <;> omega) (by rw [hsm]; intro hc; cases hc))
          rw [← hcs_eq]
          exact pair_eq_of_bytes_eq hp3_len (fun _ => hcs_byte cs.val (Or.inl rfl) (by omega))
            (fun _ => hcs_byte (cs.val + 1) (Or.inr rfl) (by omega))
      by_cases hudp : (is_summed && decide (pr = fictionet_proto_ip.ip.protocol.UDP)) = true
      · rw [ite_eq_left hudp]; have hcond := hsm_iff.mp ((Bool.and_eq_true _ _).mp hudp).1
        step with port_at_val_spec p3 cs (by have := hcond.1; omega) as ⟨z, hz⟩
        by_cases hz0 : z = 0#u16
        · rw [ite_eq_left hz0]
          obtain ⟨p4, hp4_ok, _⟩ := Library.ok_of_spec (put_exact_spec p3 cs 65535#u16 (by have := hcond.1; omega))
          rw [hp4_ok, bind_ok, WP.spec_ok]
          exact ⟨rfl, udp_zero_fixup_says hu hpost hat_ge hcs_eq hcs_ge hcond hp3_ps hp3_pd hp3_readdr
            hp3_v4 (by rw [← hz, hz0]; rfl) hp4_ok⟩
        · rw [ite_eq_right hz0, WP.spec_ok]
          exact ⟨rfl, pr.val, at_.val, _, _, hu.upper_eq, hpost.ports_at, hp3_ps, hp3_pd, hp3_readdr⟩
      · rw [ite_eq_right hudp, WP.spec_ok]
        exact ⟨rfl, pr.val, at_.val, _, _, hu.upper_eq, hpost.ports_at, hp3_ps, hp3_pd, hp3_readdr⟩

end RouterProofs.Contained.Flows
