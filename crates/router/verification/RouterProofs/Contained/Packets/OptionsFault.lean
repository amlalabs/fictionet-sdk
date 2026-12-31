import FictionetRouter.Groups.options_fault_loop
import Ipv4Options
import RouterAcceptance.Packets
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.OnceBit
import RouterProofs.Effect.Options.FaultIn
import Library

/-! # IPv4 option fault reporting and at-most-once uniqueness

`options.fault` returns `some i` only when `WrongAtArea` holds at `i`, and
`none` only when framing succeeds, `ipv4OptionErrors` is empty for every item,
and Record Route / Timestamp / Source Route each appear at most once. -/

open Aeneas Aeneas.Std Result
open fictionet_router FictionetSpec.Ip

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## At-most-once uniqueness and fault predicate -/

/-- At most one Record Route, Timestamp, and Source Route appear among `items`. -/
def NoDupOnceItems (items : List (Nat × RawOption)) : Prop :=
  ∀ (i j : Nat) (pi pj : Nat) (ri rj : RawOption), i < j →
    items[i]? = some (pi, ri) → items[j]? = some (pj, rj) →
    ¬ ((decodeIpv4Option ri).onceKind = some 7 ∧ (decodeIpv4Option rj).onceKind = some 7) ∧
    ¬ ((decodeIpv4Option ri).onceKind = some 68 ∧ (decodeIpv4Option rj).onceKind = some 68) ∧
    ¬ ((decodeIpv4Option ri).isSourceRoute = true ∧ (decodeIpv4Option rj).isSourceRoute = true)

/-- The options area has no duplicate Record Route, Timestamp, or Source Route. -/
def NoDupOnce (opts : RouterAccept.Octets) : Prop :=
  NoDupOnceItems (frameIpv4Options 20 (RouterAccept.spec opts)).items

theorem NoDupOnceItems.tail {x : Nat × RawOption} {rest : List (Nat × RawOption)}
    (h : NoDupOnceItems (x :: rest)) : NoDupOnceItems rest :=
  fun i j pi pj ri rj hij hi hj => h (i + 1) (j + 1) pi pj ri rj (by omega) hi hj

theorem NoDupOnceItems.no_later_route {p : Nat} {r : RawOption} {rest : List (Nat × RawOption)}
    (h : NoDupOnceItems ((p, r) :: rest)) (hr : (decodeIpv4Option r).isSourceRoute = true) :
    ∀ q r', (q, r') ∈ rest → (decodeIpv4Option r').isSourceRoute = false := by
  intro q r' hm; obtain ⟨k, hg⟩ := List.mem_iff_getElem?.mp hm
  have h1 := (h 0 (k + 1) p q r r' (by omega) rfl hg).2.2
  cases hs : (decodeIpv4Option r').isSourceRoute with | false => rfl | true => exact False.elim (h1 ⟨hr, hs⟩)

/-- Parameter-problem fault predicate stated directly on an IPv4 options area. -/
def WrongAtArea (area : Bytes) (i : Nat) : Prop :=
  ∃ e, Ipv4OptionsError area e ∧
    (e.report = .parameterProblem 0 i ∨
      ((frameIpv4Options 20 area).error = some e ∧ e = .optionBadLength (i + 1)))

theorem wrongAtArea_to_wrongAt (p area : RouterAccept.Octets) (i : Nat)
    (harea : area = RouterAccept.part p 20 (RouterAccept.headerLength p - 20))
    (h : WrongAtArea (RouterAccept.spec area) i) : RouterAccept.WrongAt p i := by
  unfold RouterAccept.WrongAt RouterAccept.framing; rw [← harea]; exact h

/-! ## Framing composition and small utilities -/

private theorem u8_cast_val (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x : U8).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt h

private theorem frameIpv4Options_append_no_eol (A : Bytes) :
    ∀ (p0 p1 : Nat) (pref : List (Nat × RawOption)) (B : Bytes),
      frameIpv4Options p0 A = { items := pref, padStart := p1, padding := [], error := none } →
      (∀ q r, (q, r) ∈ pref → r ≠ .single 0) →
      frameIpv4Options p0 (A ++ B) =
        { frameIpv4Options p1 B with items := pref ++ (frameIpv4Options p1 B).items } := by
  generalize hk : A.length = k
  induction k using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    subst hk; intro p0 p1 pref B hfr hno0
    match A with
    | [] => simp only [frameIpv4Options, OptionFraming.mk.injEq] at hfr; obtain ⟨rfl, rfl, _, _⟩ := hfr; simp
    | t :: rest =>
      rw [frameIpv4Options.eq_def] at hfr; rw [List.cons_append, frameIpv4Options.eq_def]
      by_cases ht0 : t.toNat = 0
      · simp only [ht0, ↓reduceIte, OptionFraming.mk.injEq] at hfr
        obtain ⟨rfl, _, _, _⟩ := hfr; exact absurd rfl (hno0 p0 (.single 0) (by simp))
      · simp only [ht0, ↓reduceIte] at hfr ⊢
        by_cases ht1 : t.toNat = 1
        · simp only [ht1, ↓reduceIte] at hfr ⊢
          cases hr : frameIpv4Options (p0 + 1) rest with
          | mk its ps pad err =>
            rw [hr] at hfr; simp only [OptionFraming.mk.injEq] at hfr; obtain ⟨rfl, rfl, rfl, rfl⟩ := hfr
            rw [ih rest.length (by simp) rest rfl (p0 + 1) ps its B hr (fun q r hm => hno0 q r (List.mem_cons_of_mem _ hm)), List.cons_append]
        · simp only [ht1, ↓reduceIte] at hfr ⊢
          match rest with
          | [] => simp at hfr
          | len :: data =>
            rw [List.cons_append]
            by_cases hbad : len.toNat < 2 ∨ len.toNat - 2 > data.length
            · simp only [hbad, ↓reduceIte, OptionFraming.mk.injEq] at hfr; cases hfr.2.2.2
            · have hbadB : ¬ (len.toNat < 2 ∨ len.toNat - 2 > (data ++ B).length) := by simp only [List.length_append]; omega
              simp only [hbad, ↓reduceIte] at hfr; simp only [hbadB, ↓reduceIte]
              rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
              cases hr : frameIpv4Options (p0 + len.toNat) (data.drop (len.toNat - 2)) with
              | mk its ps pad err =>
                rw [hr] at hfr; simp only [OptionFraming.mk.injEq] at hfr; obtain ⟨rfl, rfl, rfl, rfl⟩ := hfr
                rw [ih (data.drop (len.toNat - 2)).length (by simp; omega) (data.drop (len.toNat - 2)) rfl
                  (p0 + len.toNat) ps its B hr (fun q r hm => hno0 q r (List.mem_cons_of_mem _ hm)), List.cons_append]

private theorem split_drop20_frame (l : List U8) (a e : Nat) (pref : List (Nat × RawOption))
    (ha : 20 ≤ a) (hae : a ≤ e)
    (hfr : frameIpv4Options 20 (RouterAccept.spec ((l.take a).drop 20)) =
      { items := pref, padStart := a, padding := [], error := none })
    (hno0 : ∀ q r, (q, r) ∈ pref → r ≠ .single 0) :
    frameIpv4Options 20 (RouterAccept.spec ((l.take e).drop 20)) =
      { frameIpv4Options a (RouterAccept.spec ((l.take e).drop a)) with
        items := pref ++ (frameIpv4Options a (RouterAccept.spec ((l.take e).drop a))).items } := by
  have hcat : RouterAccept.spec ((l.take e).drop 20) =
      RouterAccept.spec ((l.take a).drop 20) ++ RouterAccept.spec ((l.take e).drop a) := by
    unfold RouterAccept.spec; rw [← List.map_append]; congr 1
    conv_lhs => rw [← List.take_append_drop (a - 20) ((l.take e).drop 20)]
    rw [List.take_drop, List.take_take, Nat.add_sub_cancel' ha, Nat.min_eq_left hae, List.drop_drop, Nat.add_sub_cancel' ha]
  rw [hcat]; exact frameIpv4Options_append_no_eol _ 20 a pref _ hfr hno0

private theorem hb_drop20_eq (header : Slice U8) (copy : Array U8 60#usize) (k : Nat)
    (hk : k ≤ header.length) (h60 : header.length ≤ 60)
    (hcopy : ∀ idx, idx < header.length → copy.val[idx]! = header.val[idx]!) :
    (Ipv4Options.hb copy k).drop 20 = RouterAccept.spec ((header.val.take k).drop 20) := by
  have hcopy_len : copy.val.length = 60 := by simp
  have htake : copy.val.take k = header.val.take k := by
    apply List.ext_getElem
    · simp only [List.length_take, hcopy_len]; show min k 60 = min k header.length; omega
    · intro i _ hi2; simp only [List.length_take] at hi2
      have hi_h : i < header.length := by show i < header.val.length; omega
      have hi_c : i < copy.val.length := by rw [hcopy_len]; omega
      simp only [List.getElem_take]
      have hc := hcopy i hi_h; rw [getElem!_pos copy.val i hi_c, getElem!_pos header.val i hi_h] at hc; exact hc
  unfold Ipv4Options.hb RouterAccept.spec; rw [← List.map_take, htake, List.map_drop]

private theorem slice_index_from_eq (header : Slice U8) (j : Usize) (hj : j.val ≤ header.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := j } header = ok (header.drop j) := by
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · rfl
  · rename_i hn; exact absurd (by scalar_tac) hn

private theorem frame_tlv_exact (pos : Nat) (b len : U8) (d : Bytes)
    (h0 : b.val ≠ 0) (h1 : b.val ≠ 1) (h2 : 2 ≤ len.val) (hd : d.length = len.val - 2) :
    frameIpv4Options pos ((⟨b.bv⟩ : UInt8) :: (⟨len.bv⟩ : UInt8) :: d) =
      { items := [(pos, .tlv b.val len.val d)], padStart := pos + len.val, padding := [], error := none } := by
  have h0' : (⟨b.bv⟩ : UInt8).toNat ≠ 0 := h0; have h1' : (⟨b.bv⟩ : UInt8).toNat ≠ 1 := h1
  have hl' : (⟨len.bv⟩ : UInt8).toNat = len.val := rfl
  rw [frameIpv4Options]; simp only [h0', h1', hl', show ¬ (len.val < 2 ∨ len.val - 2 > d.length) by omega, ↓reduceIte]
  rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]; simp [frameIpv4Options]

private theorem frame_single0 (pos : Nat) (rest : List U8) :
    frameIpv4Options pos (RouterAccept.spec (0#u8 :: rest)) =
      { items := [(pos, .single 0)], padStart := pos + 1, padding := RouterAccept.spec rest, error := none } := by
  rw [RouterAccept.spec, List.map_cons, frameIpv4Options.eq_def]; simp only [show (⟨(0#u8 : U8).bv⟩ : UInt8).toNat = 0 by decide, ↓reduceIte]; rfl

private theorem frame_single1 (pos : Nat) :
    frameIpv4Options pos (RouterAccept.spec [1#u8]) =
      { items := [(pos, .single 1)], padStart := pos + 1, padding := [], error := none } := by
  rw [RouterAccept.spec, List.map_cons, List.map_nil, frameIpv4Options.eq_def]
  simp only [show (⟨(1#u8 : U8).bv⟩ : UInt8).toNat ≠ 0 by decide, ↓reduceIte]
  simp only [show (⟨(1#u8 : U8).bv⟩ : UInt8).toNat = 1 by decide, ↓reduceIte, frameIpv4Options]

private theorem frame_tlv_head (pos : Nat) (b len : U8) (tail : List U8)
    (h0 : b.val ≠ 0) (h1 : b.val ≠ 1) (h2 : 2 ≤ len.val) (hfit : len.val - 2 ≤ tail.length) :
    ∃ restItems, (frameIpv4Options pos (RouterAccept.spec (b :: len :: tail))).items =
      (pos, .tlv b.val len.val ((RouterAccept.spec tail).take (len.val - 2))) :: restItems := by
  have h0' : (⟨b.bv⟩ : UInt8).toNat ≠ 0 := h0; have h1' : (⟨b.bv⟩ : UInt8).toNat ≠ 1 := h1
  have hl' : (⟨len.bv⟩ : UInt8).toNat = len.val := rfl
  exact ⟨_, by simp only [RouterAccept.spec, List.map_cons, frameIpv4Options, h0', h1', hl', List.length_map,
    show ¬ (len.val < 2 ∨ len.val - 2 > tail.length) by omega, ↓reduceIte]; rfl⟩

/-! ## `options.fault_in` matches `ipv4OptionErrors` -/

theorem fault_in_short (rest : Slice U8) (h : rest.length < 2) :
    options.fault_in rest = ok 0#usize := by unfold options.fault_in; simp [show Slice.len rest < 2#usize by scalar_tac]

theorem fault_in_bad_len (rest : Slice U8) (h2 : 2 ≤ rest.length)
    (hbad : rest.val[1]!.val < 2 ∨ rest.val[1]!.val > rest.length) : options.fault_in rest = ok 0#usize := by
  have h : options.fault_in rest ⦃ r => r = 0#usize ⦄ := by
    unfold options.fault_in; simp only [show ¬ (Slice.len rest < 2#usize) by scalar_tac, ↓reduceIte]
    step as ⟨b1, hb1⟩
    have hb1_eq : b1 = rest.val[1]! := by rw [hb1, getElem!_pos rest.val 1 (by show 1 < rest.length; omega)]
    simp only [lift, bind_ok]
    have hcast : (UScalar.cast .Usize b1 : Usize).val = b1.val := U8.cast_Usize_val_eq b1
    have hcond : ((b1 < 2#u8) || (UScalar.cast .Usize b1 > Slice.len rest)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; rw [← hb1_eq] at hbad
      rcases hbad with _ | _
      · left; scalar_tac
      · right; scalar_tac
    simp only [hcond, ↓reduceIte, WP.spec_ok]
  obtain ⟨r, hr, rfl⟩ := Library.ok_of_spec h; exact hr

private theorem byteAt_spec_take (rest : Slice U8) (len i : Nat) (hi : i < len - 2) (hfit : 2 + i < rest.length) :
    byteAt ((RouterAccept.spec (rest.val.drop 2)).take (len - 2)) i = rest.val[2 + i]!.val := by
  unfold byteAt RouterAccept.spec
  rw [List.getElem?_take_of_lt hi, List.getElem?_map, List.getElem?_drop,
    List.getElem?_eq_getElem (by show 2 + i < rest.length; exact hfit),
    getElem!_pos rest.val (2 + i) (by show 2 + i < rest.length; exact hfit)]; rfl

private theorem route_err_at2 (pos len : Nat) (d : Bytes) (k : Nat)
    (hk : k = 131 ∨ k = 137 ∨ k = 7) (h3 : 3 ≤ len) (hmod : (len - 3) % 4 = 0)
    (hne : ipv4OptionErrors pos (.tlv k len d) ≠ []) :
    ∃ e ∈ ipv4OptionErrors pos (.tlv k len d), e.report = .parameterProblem 0 (pos + 2) := by
  unfold ipv4OptionErrors at hne ⊢
  simp only [show k ≠ 68 by omega, hk, show ¬ len < 3 by omega, hmod, ↓reduceIte] at hne ⊢
  by_cases hp4 : byteAt d 0 < 4
  · exact ⟨.optionBadPointer (pos + 2), by simp [hp4], rfl⟩
  · simp only [hp4, ↓reduceIte] at hne ⊢
    by_cases hpm : byteAt d 0 ≥ 4 ∧ byteAt d 0 ≤ len ∧ byteAt d 0 % 4 ≠ 0
    · exact ⟨.optionBadPointer (pos + 2), by simp [hpm], rfl⟩
    · simp only [hpm, ↓reduceIte] at hne ⊢
      by_cases hpr : byteAt d 0 ≥ 4 ∧ byteAt d 0 ≤ len ∧ byteAt d 0 + 3 > len
      · exact ⟨.optionNoRoom (pos + 2), by simp [hpr], rfl⟩
      · simp [hpr] at hne

private theorem ts_err_at2 (pos len : Nat) (d : Bytes) (h4 : 4 ≤ len)
    (hfk : byteAt d 1 % 16 = 0 ∨ byteAt d 1 % 16 = 1 ∨ byteAt d 1 % 16 = 3)
    (hle : byteAt d 0 ≤ len) (hne : ipv4OptionErrors pos (.tlv 68 len d) ≠ []) :
    ∃ e ∈ ipv4OptionErrors pos (.tlv 68 len d), e.report = .parameterProblem 0 (pos + 2) := by
  unfold ipv4OptionErrors at hne ⊢
  simp only [show ¬ len < 4 by omega, hfk, show ¬ len < byteAt d 0 by omega,
    false_and, and_false, ↓reduceIte, List.append_nil] at hne ⊢
  by_cases hp5 : byteAt d 0 < 5
  · exact ⟨.optionBadPointer (pos + 2), by simp [hp5], rfl⟩
  · simp only [hp5, ↓reduceIte, List.nil_append] at hne ⊢
    by_cases ha : byteAt d 0 ≥ 5 ∧ byteAt d 0 ≤ len ∧ (byteAt d 0 - 5) % (if byteAt d 1 % 16 = 0 then 4 else 8) ≠ 0
    · exact ⟨.optionBadPointer (pos + 2), by simp [ha], rfl⟩
    · simp only [ha] at hne ⊢
      by_cases hr : byteAt d 0 ≥ 5 ∧ byteAt d 0 ≤ len ∧ byteAt d 0 + (if byteAt d 1 % 16 = 0 then 4 else 8) - 1 > len
      · exact ⟨.optionNoRoom (pos + 2), by simp [hr], rfl⟩
      · simp [hr] at hne

private theorem ts_err_at3 (pos len : Nat) (d : Bytes) (h4 : 4 ≤ len)
    (hcond : ¬ (byteAt d 1 % 16 = 0 ∨ byteAt d 1 % 16 = 1 ∨ byteAt d 1 % 16 = 3) ∨ len < byteAt d 0)
    (hne : ipv4OptionErrors pos (.tlv 68 len d) ≠ []) :
    .optionBadFlag (pos + 3) ∈ ipv4OptionErrors pos (.tlv 68 len d) := by
  unfold ipv4OptionErrors at hne ⊢
  simp only [show ¬ len < 4 by omega, ↓reduceIte] at hne ⊢
  by_cases hfk : byteAt d 1 % 16 = 0 ∨ byteAt d 1 % 16 = 1 ∨ byteAt d 1 % 16 = 3
  · have hlt : len < byteAt d 0 := hcond.resolve_left (not_not.mpr hfk)
    simp only [hfk, show ¬ byteAt d 0 < 5 by omega, show ¬ byteAt d 0 ≤ len by omega,
      and_false, false_and, ↓reduceIte, List.nil_append, List.append_nil] at hne ⊢
    by_cases hovf : byteAt d 1 / 16 = 15
    · simp [hlt, hovf]
    · simp [hlt, hovf] at hne
  · simp [hfk]

private theorem fault_in_flag_spec (b3 : U8) :
    (match b3 &&& 15#u8 with
     | 0#uscalar => (ok true : Result Bool)
     | 1#uscalar => ok true
     | 3#uscalar => ok true
     | _ => ok false) ⦃ fl =>
      fl = decide (b3.val % 16 = 0 ∨ b3.val % 16 = 1 ∨ b3.val % 16 = 3) ⦄ := by
  have ha15 := Ipv4Options.and15 b3
  split
  · rename_i h; rw [WP.spec_ok]; simp [show b3.val % 16 = 0 from (by rw [← ha15, h]; rfl)]
  · rename_i h; rw [WP.spec_ok]; simp [show b3.val % 16 = 1 from (by rw [← ha15, h]; rfl)]
  · rename_i h; rw [WP.spec_ok]; simp [show b3.val % 16 = 3 from (by rw [← ha15, h]; rfl)]
  · rename_i n0 n1 n3
    rw [WP.spec_ok]
    simp [show b3.val % 16 ≠ 0 from fun h => n0 (UScalar.eq_of_val_eq (by rw [ha15, h]; rfl)),
      show b3.val % 16 ≠ 1 from fun h => n1 (UScalar.eq_of_val_eq (by rw [ha15, h]; rfl)),
      show b3.val % 16 ≠ 3 from fun h => n3 (UScalar.eq_of_val_eq (by rw [ha15, h]; rfl))]

/-- On a framed option whose `ipv4OptionErrors` list is nonempty, `options.fault_in`
returns an offset pointing to an error in that list. -/
theorem fault_in_spec_err (rest : Slice U8) (pos : Nat)
    (h2 : 2 ≤ rest.length) (hlen_lo : 2 ≤ rest.val[1]!.val) (hlen_hi : rest.val[1]!.val ≤ rest.length)
    (hne : ipv4OptionErrors pos (.tlv rest.val[0]!.val rest.val[1]!.val
      ((RouterAccept.spec (rest.val.drop 2)).take (rest.val[1]!.val - 2))) ≠ []) :
    options.fault_in rest ⦃ off =>
      off.val ≤ 3 ∧
      ∃ e ∈ ipv4OptionErrors pos (.tlv rest.val[0]!.val rest.val[1]!.val
        ((RouterAccept.spec (rest.val.drop 2)).take (rest.val[1]!.val - 2))),
        e.report = .parameterProblem 0 (pos + off.val) ⦄ := by
  set d : Bytes := (RouterAccept.spec (rest.val.drop 2)).take (rest.val[1]!.val - 2)
  have hTS : options.TIMESTAMP.val = 68 := by unfold options.TIMESTAMP; decide
  have hAL : options.ALERT.val = 148 := by unfold options.ALERT; decide
  unfold options.fault_in
  simp only [show ¬ (Slice.len rest < 2#usize) by scalar_tac, ↓reduceIte]
  step as ⟨b1, hb1⟩
  have hb1_eq : b1 = rest.val[1]! := by rw [hb1, getElem!_pos rest.val 1 (by show 1 < rest.length; omega)]
  simp only [lift, bind_ok]
  have hok_len : ¬ ((b1 < 2#u8) || (UScalar.cast .Usize b1 > Slice.len rest)) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    have hcast : (UScalar.cast .Usize b1 : Usize).val = b1.val := U8.cast_Usize_val_eq b1
    rw [hb1_eq] at hcast ⊢; exact ⟨by scalar_tac, by scalar_tac⟩
  simp only [hok_len, Bool.false_eq_true, ↓reduceIte]
  step as ⟨b0, hb0⟩
  have hb0_eq : b0 = rest.val[0]! := by rw [hb0, getElem!_pos rest.val 0 (by show 0 < rest.length; omega)]
  have hleast : (if (b0 = options.TIMESTAMP) || (b0 = options.ALERT)
      then (ok 4#u8 : Result U8) else ok 3#u8) ⦃ l => l.val = if b0.val = 68 ∨ b0.val = 148 then 4 else 3 ⦄ := by
    split
    · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      have h68_148 : b0.val = 68 ∨ b0.val = 148 :=
        hc.elim (fun h => Or.inl (by rw [h]; exact hTS)) (fun h => Or.inr (by rw [h]; exact hAL))
      rw [WP.spec_ok]; simp [h68_148]
    · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      simp [WP.spec_ok, show b0.val ≠ 68 from fun h => hc.1 (UScalar.eq_of_val_eq (by omega)),
        show b0.val ≠ 148 from fun h => hc.2 (UScalar.eq_of_val_eq (by omega))]
  step with hleast as ⟨least, hleastVal⟩
  by_cases hshort : (b1 < least) || (b0 = options.ALERT)
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    refine ⟨by decide, .optionBadLength (pos + 1), ?_, rfl⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hshort
    rw [← hb0_eq, ← hb1_eq] at hne ⊢; unfold ipv4OptionErrors at hne ⊢
    by_cases h68 : b0.val = 68
    · have hl4 : least.val = 4 := by simp [hleastVal, h68]
      simp [h68, show b1.val < 4 from hshort.elim (fun _ => by scalar_tac) (fun h => by have := congrArg UScalar.val h; omega)]
    · by_cases hrt : b0.val = 131 ∨ b0.val = 137 ∨ b0.val = 7
      · have hl3 : least.val = 3 := by simp [hleastVal, show ¬ (b0.val = 68 ∨ b0.val = 148) by omega]
        simp [h68, hrt, show b1.val < 3 from hshort.elim (fun _ => by scalar_tac) (fun h => by have := congrArg UScalar.val h; omega)]
      · by_cases h148 : b0.val = 148
        · simp [h148, show b1.val ≠ 4 from fun he4 => by simp [h148, he4] at hne]
        · simp [h68, hrt, h148] at hne
  · simp only [hshort, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hshort
    have hn148 : b0.val ≠ 148 := fun h => hshort.2 (UScalar.eq_of_val_eq (by omega))
    have hge_least : least.val ≤ b1.val := by scalar_tac
    by_cases hnts : b0 != options.TIMESTAMP
    · simp only [hnts, ↓reduceIte]
      have hn68 : b0.val ≠ 68 := fun h => by
        have : b0 = options.TIMESTAMP := UScalar.eq_of_val_eq (by omega); simp [this] at hnts
      have hrt : b0.val = 131 ∨ b0.val = 137 ∨ b0.val = 7 := by
        rw [← hb0_eq, ← hb1_eq] at hne; unfold ipv4OptionErrors at hne
        by_contra hnr; simp [hn68, hnr, hn148] at hne
      have hl3 : least.val = 3 := by simp [hleastVal, hn68, hn148]
      have h3 : 3 ≤ b1.val := by omega
      step as ⟨rem4, hrem4⟩
      rw [← hb0_eq, ← hb1_eq] at hne ⊢
      by_cases hm3 : rem4 = 3#u8
      · simp only [hm3, ↓reduceIte, WP.spec_ok]
        have hrem3 : rem4.val = 3 := by rw [hm3]; decide
        exact ⟨by decide, route_err_at2 pos b1.val d b0.val hrt h3 (by omega) hne⟩
      · simp only [hm3, ↓reduceIte, WP.spec_ok]
        have h3v : (3#u8 : U8).val = 3 := by decide
        have hmodne : (b1.val - 3) % 4 ≠ 0 := fun h0 => hm3 (UScalar.eq_of_val_eq (by omega))
        exact ⟨by decide, .optionBadLength (pos + 1), by unfold ipv4OptionErrors; simp [hn68, hrt, show ¬ b1.val < 3 by omega, hmodne], rfl⟩
    · simp only [hnts, Bool.false_eq_true, ↓reduceIte]
      have h68 : b0.val = 68 := by
        rw [show b0 = options.TIMESTAMP by simp only [bne_iff_ne, ne_eq, not_not] at hnts; exact hnts]; exact hTS
      have hl4 : least.val = 4 := by simp [hleastVal, h68]
      have h4 : 4 ≤ b1.val := by omega
      have h4len : 4 ≤ rest.length := by rw [hb1_eq] at h4; omega
      step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
      have hd0 : byteAt d 0 = b2.val := by
        rw [hb2, ← getElem!_pos rest.val 2 (by show 2 < rest.length; omega)]
        exact byteAt_spec_take rest rest.val[1]!.val 0 (by rw [← hb1_eq]; omega) (by omega)
      have hd1 : byteAt d 1 = b3.val := by
        rw [hb3, ← getElem!_pos rest.val 3 (by show 3 < rest.length; omega)]
        exact byteAt_spec_take rest rest.val[1]!.val 1 (by rw [← hb1_eq]; omega) (by omega)
      apply WP.spec_bind (fault_in_flag_spec b3); intro flOk hflOk
      rw [← hb0_eq, ← hb1_eq, h68] at hne ⊢
      by_cases h3arm : ((b2 > b1) && (b2 > 4#u8)) || (¬ flOk)
      · simp only [h3arm, ↓reduceIte, WP.spec_ok]
        have hcond : ¬ (byteAt d 1 % 16 = 0 ∨ byteAt d 1 % 16 = 1 ∨ byteAt d 1 % 16 = 3) ∨ b1.val < byteAt d 0 := by
          rw [hd0, hd1]
          by_cases hfk : b3.val % 16 = 0 ∨ b3.val % 16 = 1 ∨ b3.val % 16 = 3
          · right; have hfl_t : flOk = true := by simp [hflOk, hfk]
            rw [hfl_t] at h3arm
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3arm
            rcases h3arm with ⟨_, _⟩ | hbad
            · scalar_tac
            · exact absurd trivial hbad
          · exact .inl hfk
        exact ⟨by decide, .optionBadFlag (pos + 3), ts_err_at3 pos b1.val d h4 hcond hne, rfl⟩
      · simp only [h3arm, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at h3arm
        have hfl_t : flOk = true := by cases flOk with | true => rfl | false => exact absurd (by intro h; cases h) h3arm.2
        have hfk : byteAt d 1 % 16 = 0 ∨ byteAt d 1 % 16 = 1 ∨ byteAt d 1 % 16 = 3 := by
          rw [hd1]; rw [hflOk, decide_eq_true_iff] at hfl_t; exact hfl_t
        have hptr_le : byteAt d 0 ≤ b1.val := by rw [hd0]; by_contra hgt; exact h3arm.1 (by scalar_tac) (by scalar_tac)
        exact ⟨by decide, ts_err_at2 pos b1.val d h4 hfk hptr_le hne⟩

/-! ## Bitmask invariant and duplicate/step helpers -/

private structure SeenInv (seen : U8) (pref : List (Nat × RawOption)) : Prop where
  lt8 : seen.val < 8
  bit1 : (seen.val &&& 1 ≠ 0) ↔ ∃ p r, (p, r) ∈ pref ∧ (decodeIpv4Option r).onceKind = some 7
  bit2 : (seen.val &&& 2 ≠ 0) ↔ ∃ p r, (p, r) ∈ pref ∧ (decodeIpv4Option r).onceKind = some 68
  bit4 : (seen.val &&& 4 ≠ 0) ↔ ∃ p r, (p, r) ∈ pref ∧ (decodeIpv4Option r).isSourceRoute = true

private theorem nat_or_bits (s o : Nat) (hs : s < 8) (ho : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 4) :
    (s ||| o) < 8 ∧ ((s ||| o) &&& 1 ≠ 0 ↔ s &&& 1 ≠ 0 ∨ o = 1) ∧
    ((s ||| o) &&& 2 ≠ 0 ↔ s &&& 2 ≠ 0 ∨ o = 2) ∧ ((s ||| o) &&& 4 ≠ 0 ↔ s &&& 4 ≠ 0 ∨ o = 4) := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> decide

private theorem decode_tlv_once7 (t len : Nat) (d : Bytes) :
    (decodeIpv4Option (.tlv t len d)).onceKind = some 7 ↔ t = 7 := by dsimp only [decodeIpv4Option]; split_ifs <;> simp [Ipv4Option.onceKind] <;> omega
private theorem decode_tlv_once68 (t len : Nat) (d : Bytes) :
    (decodeIpv4Option (.tlv t len d)).onceKind = some 68 ↔ t = 68 := by dsimp only [decodeIpv4Option]; split_ifs <;> simp [Ipv4Option.onceKind] <;> omega
private theorem decode_tlv_isSR (t len : Nat) (d : Bytes) :
    (decodeIpv4Option (.tlv t len d)).isSourceRoute = true ↔ (t = 131 ∨ t = 137) := by dsimp only [decodeIpv4Option]; split_ifs <;> simp [Ipv4Option.isSourceRoute] <;> omega

private theorem noDupOnce_append_one {pref : List (Nat × RawOption)} {p : Nat} {r : RawOption}
    (hpref : NoDupOnceItems pref)
    (h7 : (decodeIpv4Option r).onceKind = some 7 → ¬ ∃ q r', (q, r') ∈ pref ∧ (decodeIpv4Option r').onceKind = some 7)
    (h68 : (decodeIpv4Option r).onceKind = some 68 → ¬ ∃ q r', (q, r') ∈ pref ∧ (decodeIpv4Option r').onceKind = some 68)
    (hsr : (decodeIpv4Option r).isSourceRoute = true → ¬ ∃ q r', (q, r') ∈ pref ∧ (decodeIpv4Option r').isSourceRoute = true) :
    NoDupOnceItems (pref ++ [(p, r)]) := by
  intro i j pi pj ri rj hij hi hj
  by_cases hlt : j < pref.length
  · rw [List.getElem?_append_left (by omega)] at hi; rw [List.getElem?_append_left hlt] at hj
    exact hpref i j pi pj ri rj hij hi hj
  · have hj_eq : j = pref.length := by by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    subst hj_eq; rw [List.getElem?_append_left hij] at hi; rw [List.getElem?_append_right (Nat.le_refl _)] at hj
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj; have hm : (pi, ri) ∈ pref := List.mem_of_getElem? hi
    exact ⟨fun ⟨a, b⟩ => h7 b ⟨pi, ri, hm, a⟩, fun ⟨a, b⟩ => h68 b ⟨pi, ri, hm, a⟩, fun ⟨a, b⟩ => hsr b ⟨pi, ri, hm, a⟩⟩

private theorem mem_append_one_ex {P : RawOption → Prop} {pref : List (Nat × RawOption)} {p : Nat} {r : RawOption} :
    ((∃ q r', (q, r') ∈ pref ∧ P r') ∨ P r) ↔ ∃ q r', (q, r') ∈ pref ++ [(p, r)] ∧ P r' := by
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
  exact ⟨fun | .inl ⟨q, r', hm, h⟩ => ⟨q, r', .inl hm, h⟩ | .inr h => ⟨p, r, .inr ⟨rfl, rfl⟩, h⟩,
    fun | ⟨q, r', .inl hm, h⟩ => .inl ⟨q, r', hm, h⟩ | ⟨_, _, .inr ⟨rfl, rfl⟩, h⟩ => .inr h⟩

private theorem mem_prefix_idx {α : Type} {l rest : List α} {x : α} (hm : x ∈ l) :
    ∃ i < l.length, (l ++ rest)[i]? = some x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hlt : i < l.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  exact ⟨i, hlt, by rw [List.getElem?_append_left hlt]; exact hi⟩

private theorem seenInv_append_single {seen : U8} {pref : List (Nat × RawOption)} {p tag : Nat}
    (hseen : SeenInv seen pref) (hnodup : NoDupOnceItems pref) :
    SeenInv seen (pref ++ [(p, .single tag)]) ∧ NoDupOnceItems (pref ++ [(p, .single tag)]) := by
  have hk : (decodeIpv4Option (.single tag)).onceKind = none := by cases tag <;> simp [decodeIpv4Option, Ipv4Option.onceKind]
  have hsr : (decodeIpv4Option (.single tag)).isSourceRoute = false := by cases tag <;> simp [decodeIpv4Option, Ipv4Option.isSourceRoute]
  exact ⟨⟨hseen.lt8, by rw [hseen.bit1, ← mem_append_one_ex]; simp [hk],
    by rw [hseen.bit2, ← mem_append_one_ex]; simp [hk], by rw [hseen.bit4, ← mem_append_one_ex]; simp [hsr]⟩,
    noDupOnce_append_one hnodup (by simp [hk]) (by simp [hk]) (by simp [hsr])⟩

private theorem seenInv_append_tlv {seen once b : U8} {pref : List (Nat × RawOption)} {p len : Nat} {d : Bytes}
    (hseen : SeenInv seen pref) (hnodup : NoDupOnceItems pref)
    (honce : once = if b = 7#u8 then 1#u8 else if b = 68#u8 then 2#u8
      else if b = 131#u8 ∨ b = 137#u8 then 4#u8 else 0#u8)
    (hand_z : seen.val &&& once.val = 0) :
    SeenInv (seen ||| once) (pref ++ [(p, .tlv b.val len d)]) ∧ NoDupOnceItems (pref ++ [(p, .tlv b.val len d)]) := by
  set rnew : RawOption := .tlv b.val len d
  have hc : (b = 7#u8 ∧ once.val = 1) ∨ (b = 68#u8 ∧ once.val = 2) ∨ ((b = 131#u8 ∨ b = 137#u8) ∧ once.val = 4) ∨
      (b ≠ 7#u8 ∧ b ≠ 68#u8 ∧ b ≠ 131#u8 ∧ b ≠ 137#u8 ∧ once.val = 0) := by
    by_cases h7 : b = 7#u8
    · exact .inl ⟨h7, by rw [honce, h7]; decide⟩
    · by_cases h68 : b = 68#u8
      · exact .inr (.inl ⟨h68, by rw [honce]; simp only [h68, ↓reduceIte]; decide⟩)
      · by_cases hsr : b = 131#u8 ∨ b = 137#u8
        · exact .inr (.inr (.inl ⟨hsr, by rw [honce]; simp only [h7, h68, hsr, ↓reduceIte]; decide⟩))
        · simp only [not_or] at hsr
          exact .inr (.inr (.inr ⟨h7, h68, hsr.1, hsr.2, by rw [honce]; simp only [h7, h68, hsr.1, hsr.2, or_self, ↓reduceIte]; decide⟩))
  have hbits := nat_or_bits seen.val once.val hseen.lt8
    (by rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> omega)
  have hiff : ((decodeIpv4Option rnew).onceKind = some 7 ↔ once.val = 1) ∧
      ((decodeIpv4Option rnew).onceKind = some 68 ↔ once.val = 2) ∧
      ((decodeIpv4Option rnew).isSourceRoute = true ↔ once.val = 4) := by
    rw [decode_tlv_once7, decode_tlv_once68, decode_tlv_isSR]
    rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩ | ⟨h7, h68, h131, h137, h⟩
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · have hb7 : b.val ≠ 7 := fun hv => h7 (UScalar.eq_of_val_eq hv)
      have hb68 : b.val ≠ 68 := fun hv => h68 (UScalar.eq_of_val_eq hv)
      have hb131 : b.val ≠ 131 := fun hv => h131 (UScalar.eq_of_val_eq hv)
      have hb137 : b.val ≠ 137 := fun hv => h137 (UScalar.eq_of_val_eq hv)
      simp [h, hb7, hb68, hb131, hb137]
  have hor : (seen ||| once).val = seen.val ||| once.val := UScalar.val_or seen once
  refine ⟨⟨by rw [hor]; exact hbits.1,
    by rw [hor, hbits.2.1, hseen.bit1, ← hiff.1]; exact mem_append_one_ex,
    by rw [hor, hbits.2.2.1, hseen.bit2, ← hiff.2.1]; exact mem_append_one_ex,
    by rw [hor, hbits.2.2.2, hseen.bit4, ← hiff.2.2]; exact mem_append_one_ex⟩,
    noDupOnce_append_one hnodup
      (fun h7 => by rw [← hseen.bit1]; intro hne; apply hne; rw [← hiff.1.mp h7]; exact hand_z)
      (fun h68 => by rw [← hseen.bit2]; intro hne; apply hne; rw [← hiff.2.1.mp h68]; exact hand_z)
      (fun hsr => by rw [← hseen.bit4]; intro hne; apply hne; rw [← hiff.2.2.mp hsr]; exact hand_z)⟩

private theorem wrongAt_of_dup_framed {area : Bytes} {pref restItems : List (Nat × RawOption)}
    {seen once b : U8} {pos len : Nat} {d : Bytes}
    (hitems : (frameIpv4Options 20 area).items = pref ++ (pos, .tlv b.val len d) :: restItems)
    (hseen : SeenInv seen pref)
    (honce : once = if b = 7#u8 then 1#u8 else if b = 68#u8 then 2#u8
      else if b = 131#u8 ∨ b = 137#u8 then 4#u8 else 0#u8)
    (hand_nz : seen.val &&& once.val ≠ 0) : WrongAtArea area pos := by
  set rj : RawOption := .tlv b.val len d
  have hget_j : (frameIpv4Options 20 area).items[pref.length]? = some (pos, rj) := by
    rw [hitems, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hb_mem : b = 7#u8 ∨ b = 68#u8 ∨ b = 131#u8 ∨ b = 137#u8 := by
    by_contra hnot; simp only [not_or] at hnot
    have : once.val = 0 := by rw [show once = 0#u8 by simp [honce, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]]; rfl
    rw [this, Nat.and_zero] at hand_nz; exact hand_nz rfl
  have dup_once : ∀ (k : Nat), k ≠ 136 → (decodeIpv4Option rj).onceKind = some k →
      (∃ pi ri, (pi, ri) ∈ pref ∧ (decodeIpv4Option ri).onceKind = some k) → WrongAtArea area pos := by
    intro k hk136 hrj ⟨pi, ri, hm, hri⟩
    obtain ⟨i, hi_lt, hi_get⟩ := mem_prefix_idx (rest := (pos, rj) :: restItems) hm; rw [← hitems] at hi_get
    exact ⟨.optionDuplicate pos, .inr (.inr (.inl
      ⟨i, pref.length, pi, pos, ri, rj, k, hi_lt, hi_get, hget_j, hri, hrj, .inl hk136, rfl⟩)), .inl rfl⟩
  have dup_sr : ∀ (k : Nat), k ≠ 136 → (decodeIpv4Option rj).onceKind = some k →
      (decodeIpv4Option rj).isSourceRoute = true → seen.val &&& 4 ≠ 0 → WrongAtArea area pos := by
    intro k hk136 hk hsr h4; obtain ⟨pi, ri, hm, hri⟩ := hseen.bit4.mp h4
    by_cases hsame : (decodeIpv4Option ri).onceKind = some k
    · exact dup_once k hk136 hk ⟨pi, ri, hm, hsame⟩
    · obtain ⟨i, hi_lt, hi_get⟩ := mem_prefix_idx (rest := (pos, rj) :: restItems) hm; rw [← hitems] at hi_get
      exact ⟨.twoSourceRoutes pos, .inr (.inr (.inr (.inl
        ⟨i, pref.length, pi, pos, ri, rj, hi_lt, hi_get, hget_j, hri, hsr, by rw [hk]; exact hsame, rfl⟩))), .inl rfl⟩
  rcases hb_mem with rfl | rfl | rfl | rfl
  · exact dup_once 7 (by decide) ((decode_tlv_once7 7 len d).mpr rfl)
      (hseen.bit1.mp (by rwa [show once.val = 1 by rw [honce]; decide] at hand_nz))
  · exact dup_once 68 (by decide) ((decode_tlv_once68 68 len d).mpr rfl)
      (hseen.bit2.mp (by rwa [show once.val = 2 by rw [honce]; decide] at hand_nz))
  · exact dup_sr 131 (by decide) (by simp [rj, decodeIpv4Option, Ipv4Option.onceKind])
      ((decode_tlv_isSR 131 len d).mpr (.inl rfl)) (by rwa [show once.val = 4 by rw [honce]; decide] at hand_nz)
  · exact dup_sr 137 (by decide) (by simp [rj, decodeIpv4Option, Ipv4Option.onceKind])
      ((decode_tlv_isSR 137 len d).mpr (.inr rfl)) (by rwa [show once.val = 4 by rw [honce]; decide] at hand_nz)

private theorem wrongAt_of_bad_frame {area : Bytes} {pref : List (Nat × RawOption)} {pos : Nat} {b : U8} {tail : List U8}
    (hsplit : frameIpv4Options 20 area =
      { frameIpv4Options pos (RouterAccept.spec (b :: tail)) with
        items := pref ++ (frameIpv4Options pos (RouterAccept.spec (b :: tail))).items })
    (h0 : b.val ≠ 0) (h1 : b.val ≠ 1)
    (hbad : match tail with | [] => True | len :: rest => len.val < 2 ∨ len.val - 2 > rest.length) :
    WrongAtArea area pos := by
  have h0' : (⟨b.bv⟩ : UInt8).toNat ≠ 0 := h0; have h1' : (⟨b.bv⟩ : UInt8).toNat ≠ 1 := h1
  cases tail with
  | nil =>
    exact ⟨.optionNoLength pos, .inl (by rw [hsplit]; simp [RouterAccept.spec, frameIpv4Options, h0, h1]), .inl rfl⟩
  | cons len rest =>
    dsimp only at hbad
    have hl' : (⟨len.bv⟩ : UInt8).toNat = len.val := rfl
    have herr : (frameIpv4Options 20 area).error = some (.optionBadLength (pos + 1)) := by
      rw [hsplit]; simp only [RouterAccept.spec, List.map_cons, frameIpv4Options, h0', h1', hl', List.length_map, hbad, ↓reduceIte]
    exact ⟨.optionBadLength (pos + 1), .inl herr, .inr ⟨herr, rfl⟩⟩

private theorem mem_append_one_prop {P : Nat → RawOption → Prop} {pref : List (Nat × RawOption)} {p : Nat} {r : RawOption}
    (hp : ∀ q r', (q, r') ∈ pref → P q r') (hr : P p r) :
    ∀ q r', (q, r') ∈ pref ++ [(p, r)] → P q r' := fun q r' hm => by
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hm
  match hm with | .inl hm => exact hp q r' hm | .inr ⟨rfl, rfl⟩ => exact hr

private theorem tlv_frame_ok_bounds {b : U8} {l : List U8} {a e : Nat}
    (hb0 : b.val ≠ 0) (hb1 : b.val ≠ 1) (ha : a < e) (he : e ≤ l.length) (hb : l[a]! = b)
    (herr : (frameIpv4Options a (RouterAccept.spec ((l.take e).drop a))).error = none) :
    a + 1 < l.length ∧ 2 ≤ l[a + 1]!.val ∧ a + l[a + 1]!.val ≤ l.length := by
  have h0' : (⟨b.bv⟩ : UInt8).toNat ≠ 0 := hb0; have h1' : (⟨b.bv⟩ : UInt8).toNat ≠ 1 := hb1
  have hdt0 : (l.take e).drop a = b :: (l.take e).drop (a + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_take, ← getElem!_pos l a (by omega), hb]
  have h1lt_e : a + 1 < e := by
    by_contra hge; rw [hdt0, List.drop_eq_nil_of_le (by simp; omega)] at herr
    simp [RouterAccept.spec, frameIpv4Options, hb0, hb1] at herr
  refine ⟨by omega, ?_⟩; by_contra hbad
  have hdt1 : (l.take e).drop (a + 1) = l[a + 1]! :: (l.take e).drop (a + 2) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_take, getElem!_pos l (a + 1) (by omega)]
  rw [hdt0, hdt1] at herr
  have hl' : (⟨l[a + 1]!.bv⟩ : UInt8).toNat = l[a + 1]!.val := rfl
  have hlen_map : (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) ((l.take e).drop (a + 2))).length = e - (a + 2) := by
    simp; omega
  simp only [RouterAccept.spec, List.map_cons, frameIpv4Options, h0', h1', hl', hlen_map,
    show l[a + 1]!.val < 2 ∨ l[a + 1]!.val - 2 > e - (a + 2) by omega, ↓reduceIte] at herr
  cases herr

/-! ## Main loop and top-level specification for `options.fault` -/

private theorem fault_loop_contained_spec (header : Slice U8) (copy : Array U8 60#usize)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hcopy : ∀ idx, idx < header.length → copy.val[idx]! = header.val[idx]!) :
    ∀ (k : Nat) (seen : U8) (at_ : Usize) (pref : List (Nat × RawOption)),
      header.length - at_.val = k → 20 ≤ at_.val → at_.val ≤ header.length →
      frameIpv4Options 20 (RouterAccept.spec ((header.val.take at_.val).drop 20)) =
        { items := pref, padStart := at_.val, padding := [], error := none } →
      (∀ p r, (p, r) ∈ pref → r ≠ .single 0) → (∀ p r, (p, r) ∈ pref → ipv4OptionErrors p r = []) →
      SeenInv seen pref → NoDupOnceItems pref →
      options.fault_loop header copy seen at_ ⦃ r =>
        match r with
        | none =>
          let f := frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20))
          f.error = none ∧ Ipv4Options.AllOk f ∧ NoDupOnceItems f.items
        | some i => WrongAtArea (RouterAccept.spec (header.val.drop 20)) i.val ⦄ := by
  have hfit : header.length + 256 ≤ Usize.max := by scalar_tac
  have hlen_val : header.val.length = header.length := rfl
  have htk_all : header.val.take header.length = header.val := List.take_of_length_le (by rw [hlen_val])
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro seen at_ pref hk hat_lo hat_hi hpref_fr hno0 hpref_ok hseen hnodup; subst hk
    have hfull_split : frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20)) =
        { frameIpv4Options at_.val (RouterAccept.spec (header.val.drop at_.val)) with
          items := pref ++ (frameIpv4Options at_.val (RouterAccept.spec (header.val.drop at_.val))).items } := by
      have hsp := split_drop20_frame header.val at_.val header.length pref hat_lo hat_hi hpref_fr hno0; rw [htk_all] at hsp; exact hsp
    rw [options.fault_loop]
    by_cases hlt : at_ < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at_.val < header.length := by scalar_tac
      step as ⟨b, hb⟩
      have hb_eq : b = header.val[at_.val]! := by rw [hb, getElem!_pos header.val at_.val hat_lt]
      step with RouterProofs.Effect.Options.once_bit_spec b as ⟨once, honce⟩
      simp only [lift, bind_ok]
      have hdrop_at : header.val.drop at_.val = b :: header.val.drop (at_.val + 1) := by rw [List.drop_eq_getElem_cons hat_lt, ← hb]
      by_cases hdup : (seen &&& once) != 0#u8
      · simp only [hdup, ↓reduceIte, WP.spec_ok, u8_cast_val at_ (by omega)]
        have hand_nz : seen.val &&& once.val ≠ 0 := fun hz => by
          have : seen &&& once = 0#u8 := UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact hz); simp [this] at hdup
        have hb_n0 : b.val ≠ 0 := fun h0 => by
          have : once.val = 0 := by rw [honce, show b = 0#u8 from UScalar.eq_of_val_eq h0]; decide
          rw [this, Nat.and_zero] at hand_nz; exact hand_nz rfl
        have hb_n1 : b.val ≠ 1 := fun h1 => by
          have : once.val = 0 := by rw [honce, show b = 1#u8 from UScalar.eq_of_val_eq h1]; decide
          rw [this, Nat.and_zero] at hand_nz; exact hand_nz rfl
        rw [hdrop_at] at hfull_split
        cases htail : header.val.drop (at_.val + 1) with
        | nil => rw [htail] at hfull_split; exact wrongAt_of_bad_frame hfull_split hb_n0 hb_n1 trivial
        | cons len tail =>
          rw [htail] at hfull_split
          by_cases hbad : len.val < 2 ∨ len.val - 2 > tail.length
          · exact wrongAt_of_bad_frame hfull_split hb_n0 hb_n1 hbad
          · obtain ⟨_, hrem⟩ := frame_tlv_head at_.val b len tail hb_n0 hb_n1 (by omega) (by omega)
            exact wrongAt_of_dup_framed (by rw [hfull_split, hrem]) hseen honce hand_nz
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        have hand_z : seen.val &&& once.val = 0 := by
          have : seen &&& once = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hdup; exact hdup
          have := congrArg UScalar.val this; rw [UScalar.val_and] at this; exact this
        step with RouterProofs.Effect.Options.end_of_spec header at_ hat_lt hfit as ⟨end_, hgt, hle, hend0, hend1, hendN⟩
        have hstep_split : frameIpv4Options 20 ((Ipv4Options.hb copy end_.val).drop 20) =
            { frameIpv4Options at_.val (RouterAccept.spec ((header.val.take end_.val).drop at_.val)) with
              items := pref ++ (frameIpv4Options at_.val (RouterAccept.spec ((header.val.take end_.val).drop at_.val))).items } := by
          rw [hb_drop20_eq header copy end_.val hle h60 hcopy]; exact split_drop20_frame header.val at_.val end_.val pref hat_lo (by omega) hpref_fr hno0
        obtain ⟨cr, hcr_eq, _⟩ := Library.ok_of_spec (Ipv4Options.contents_total copy end_ .Receive (by omega))
        rw [hcr_eq, bind_ok]
        cases cr with
        | Ok _ =>
          have hstep_noerr : (frameIpv4Options 20 ((Ipv4Options.hb copy end_.val).drop 20)).error = none := by
            have h20v : (20#usize : Usize).val = 20 := by decide
            have hlf := Ipv4Options.loop_frames copy end_ .Receive (by omega) (end_.val - 20) 20#usize 0#u8 (by scalar_tac) (by scalar_tac)
            change fictionet_proto_ip.ip.check_v4_option_contents copy end_ .Receive ⦃ _ ⦄ at hlf
            rw [hcr_eq, WP.spec_ok, h20v] at hlf; exact hlf rfl
          have hstep_allok : Ipv4Options.AllOk (frameIpv4Options 20 ((Ipv4Options.hb copy end_.val).drop 20)) := by
            have hcs := Ipv4Options.contents_spec copy end_ (by omega) (by omega) hstep_noerr
            rw [hcr_eq, WP.spec_ok] at hcs; exact hcs.2.mp rfl
          by_cases hb0 : b = 0#u8
          · have hend_eq : end_.val = header.length := hend0 (hb_eq.symm.trans hb0)
            rw [options.fault_loop]; simp only [show ¬ (end_ < Slice.len header) by scalar_tac, ↓reduceIte, WP.spec_ok]
            rw [show frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20)) = frameIpv4Options 20 ((Ipv4Options.hb copy end_.val).drop 20) by
              rw [hb_drop20_eq header copy end_.val hle h60 hcopy, hend_eq, htk_all]]
            refine ⟨hstep_noerr, hstep_allok, ?_⟩
            rw [hstep_split, hend_eq, htk_all, hdrop_at, hb0, frame_single0]
            exact (seenInv_append_single (p := at_.val) (tag := 0) hseen hnodup).2
          · by_cases hb1 : b = 1#u8
            · have hend_eq : end_.val = at_.val + 1 := hend1 (hb_eq.symm.trans hb1)
              have hseen1 : (seen ||| once) = seen := UScalar.eq_of_val_eq (by
                rw [show once = 0#u8 by rw [honce, hb1]; decide, UScalar.val_or]; exact Nat.or_zero seen.val)
              have hslice1 : (header.val.take end_.val).drop at_.val = [1#u8] := by
                rw [hend_eq, List.drop_take, show at_.val + 1 - at_.val = 1 by omega, hdrop_at, hb1]; rfl
              have hnew_fr : frameIpv4Options 20 (RouterAccept.spec ((header.val.take end_.val).drop 20)) =
                  { items := pref ++ [(at_.val, .single 1)], padStart := end_.val, padding := [], error := none } := by
                rw [← hb_drop20_eq header copy end_.val hle h60 hcopy, hstep_split, hslice1, frame_single1, hend_eq]
              obtain ⟨hnew_seen, hnew_nodup⟩ := seenInv_append_single (p := at_.val) (tag := 1) hseen hnodup
              exact ih (header.length - end_.val) (by omega) (seen ||| once) end_ (pref ++ [(at_.val, .single 1)]) rfl (by omega) hle hnew_fr
                (mem_append_one_prop hno0 (by intro h; cases h)) (mem_append_one_prop hpref_ok rfl) (by rw [hseen1]; exact hnew_seen) hnew_nodup
            · have hb_n0 : b.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq h)
              have hb_n1 : b.val ≠ 1 := fun h => hb1 (UScalar.eq_of_val_eq h)
              obtain ⟨h1lt, hlen2, hlen_fit⟩ := tlv_frame_ok_bounds hb_n0 hb_n1 hgt hle hb_eq.symm
                (by rw [hstep_split] at hstep_noerr; exact hstep_noerr)
              set len := header.val[at_.val + 1]!
              have hend_eq : end_.val = at_.val + len.val :=
                hendN (by rw [← hb_eq]; exact hb0) (by rw [← hb_eq]; exact hb1) h1lt hlen2 hlen_fit
              set d : Bytes := RouterAccept.spec ((header.val.take end_.val).drop (at_.val + 2))
              have hstep_val : frameIpv4Options at_.val (RouterAccept.spec ((header.val.take end_.val).drop at_.val)) =
                  { items := [(at_.val, .tlv b.val len.val d)], padStart := end_.val, padding := [], error := none } := by
                have hdt : (header.val.take end_.val).drop at_.val = b :: len :: (header.val.take end_.val).drop (at_.val + 2) := by
                  rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
                  simp only [List.getElem_take, hb, len, getElem!_pos header.val (at_.val + 1) h1lt]
                rw [hdt, RouterAccept.spec, List.map_cons, List.map_cons]
                change frameIpv4Options at_.val ((⟨b.bv⟩ : UInt8) :: (⟨len.bv⟩ : UInt8) :: d) = _; rw [hend_eq]
                exact frame_tlv_exact at_.val b len d hb_n0 hb_n1 hlen2
                  (by simp only [d, RouterAccept.spec, List.length_map, List.length_drop, List.length_take]; omega)
              have hnew_fr : frameIpv4Options 20 (RouterAccept.spec ((header.val.take end_.val).drop 20)) =
                  { items := pref ++ [(at_.val, .tlv b.val len.val d)], padStart := end_.val, padding := [], error := none } := by
                rw [← hb_drop20_eq header copy end_.val hle h60 hcopy, hstep_split, hstep_val]
              obtain ⟨hnew_seen, hnew_nodup⟩ := seenInv_append_tlv (p := at_.val) (len := len.val) (d := d) hseen hnodup honce hand_z
              exact ih (header.length - end_.val) (by omega) (seen ||| once) end_ (pref ++ [(at_.val, .tlv b.val len.val d)]) rfl (by omega) hle hnew_fr
                (mem_append_one_prop hno0 (by intro h; cases h))
                (fun p r hm => hstep_allok p r (by rw [hstep_split, hstep_val]; exact hm)) hnew_seen hnew_nodup
        | Err _ =>
          dsimp only
          rw [slice_index_from_eq header at_ hat_hi, bind_ok]
          set rest := header.drop at_
          have hrest_val : rest.val = header.val.drop at_.val := by dsimp only [rest]; simp [Slice.drop]
          have hrest_len : rest.length = header.length - at_.val := by
            show rest.val.length = header.length - at_.val; rw [hrest_val, List.length_drop]
          have hno_err_one : ∀ (r : RawOption),
              (frameIpv4Options at_.val (RouterAccept.spec ((header.val.take end_.val).drop at_.val))).error = none →
              (frameIpv4Options at_.val (RouterAccept.spec ((header.val.take end_.val).drop at_.val))).items = [(at_.val, r)] →
              ipv4OptionErrors at_.val r = [] → False := fun r herr hit hrok => by
            have hcs := Ipv4Options.contents_spec copy end_ (by omega) (by omega) (by rw [hstep_split]; exact herr)
            rw [hcr_eq, WP.spec_ok] at hcs; cases hcs.2.mpr (by rw [hstep_split, hit]; exact mem_append_one_prop hpref_ok hrok)
          have hbn0 : b ≠ 0#u8 := fun hb0 => by
            have he := hend0 (hb_eq.symm.trans hb0)
            have hfr0 : (header.val.take end_.val).drop at_.val = 0#u8 :: header.val.drop (at_.val + 1) := by rw [he, htk_all, hdrop_at, hb0]
            exact hno_err_one (.single 0) (by rw [hfr0, frame_single0]) (by rw [hfr0, frame_single0]) rfl
          have hbn1 : b ≠ 1#u8 := fun hb1 => by
            have he := hend1 (hb_eq.symm.trans hb1)
            have hs1 : (header.val.take end_.val).drop at_.val = [1#u8] := by
              rw [he, List.drop_take, show at_.val + 1 - at_.val = 1 by omega, hdrop_at, hb1]; rfl
            exact hno_err_one (.single 1) (by rw [hs1, frame_single1]) (by rw [hs1, frame_single1]) rfl
          have hb_n0 : b.val ≠ 0 := fun h => hbn0 (UScalar.eq_of_val_eq h)
          have hb_n1 : b.val ≠ 1 := fun h => hbn1 (UScalar.eq_of_val_eq h)
          rw [hdrop_at] at hfull_split
          by_cases hshort : rest.length < 2
          · rw [fault_in_short rest hshort, bind_ok]; step as ⟨i4, hi4⟩
            rw [u8_cast_val i4 (by scalar_tac), show i4.val = at_.val by scalar_tac]
            have hdrop_nil : header.val.drop (at_.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop_nil] at hfull_split
            exact wrongAt_of_bad_frame hfull_split hb_n0 hb_n1 trivial
          · have h2 : 2 ≤ rest.length := by omega
            have h1lt : at_.val + 1 < header.length := by omega
            have hdrop1 : header.val.drop (at_.val + 1) = header.val[at_.val + 1]! :: header.val.drop (at_.val + 2) := by
              rw [List.drop_eq_getElem_cons h1lt, getElem!_pos header.val (at_.val + 1) h1lt]
            have hr0 : rest.val[0]! = b := by rw [hrest_val, hdrop_at]; rfl
            have hr1 : rest.val[1]! = header.val[at_.val + 1]! := by rw [hrest_val, hdrop_at, hdrop1]; rfl
            by_cases hbad : rest.val[1]!.val < 2 ∨ rest.val[1]!.val > rest.length
            · rw [fault_in_bad_len rest h2 hbad, bind_ok]; step as ⟨i4, hi4⟩
              rw [u8_cast_val i4 (by scalar_tac), show i4.val = at_.val by scalar_tac]
              rw [hdrop1] at hfull_split
              exact wrongAt_of_bad_frame hfull_split hb_n0 hb_n1 (by dsimp only; rw [← hr1]; simp only [List.length_drop]; omega)
            · have hlen_lo : 2 ≤ rest.val[1]!.val := by omega
              have hlen_hi : rest.val[1]!.val ≤ rest.length := by omega
              set len := rest.val[1]!
              have hend_eq : end_.val = at_.val + len.val := by
                rw [hr1]
                exact hendN (by rw [← hb_eq]; exact hbn0) (by rw [← hb_eq]; exact hbn1) h1lt (by rw [← hr1]; exact hlen_lo) (by rw [← hr1]; omega)
              set d : Bytes := (RouterAccept.spec (rest.val.drop 2)).take (len.val - 2)
              have hrest_drop2 : rest.val.drop 2 = header.val.drop (at_.val + 2) := by rw [hrest_val, List.drop_drop]
              have hd_take_eq : RouterAccept.spec ((header.val.take end_.val).drop (at_.val + 2)) = d := by
                dsimp only [d]; rw [hrest_drop2, List.drop_take]; unfold RouterAccept.spec
                rw [List.map_take, show end_.val - (at_.val + 2) = len.val - 2 by omega]
              have hstep_val : frameIpv4Options at_.val (RouterAccept.spec ((header.val.take end_.val).drop at_.val)) =
                  { items := [(at_.val, .tlv b.val len.val d)], padStart := end_.val, padding := [], error := none } := by
                have hdt0 : (header.val.take end_.val).drop at_.val = b :: len :: (header.val.take end_.val).drop (at_.val + 2) := by
                  rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
                  simp only [List.getElem_take, hb, len, hr1, getElem!_pos header.val (at_.val + 1) h1lt]
                rw [hdt0, RouterAccept.spec, List.map_cons, List.map_cons]
                change frameIpv4Options at_.val ((⟨b.bv⟩ : UInt8) :: (⟨len.bv⟩ : UInt8) :: RouterAccept.spec ((header.val.take end_.val).drop (at_.val + 2))) = _
                rw [hd_take_eq, hend_eq]
                exact frame_tlv_exact at_.val b len d hb_n0 hb_n1 hlen_lo
                  (by simp only [d, hrest_drop2, RouterAccept.spec, List.length_take, List.length_map, List.length_drop]; omega)
              have hne : ipv4OptionErrors at_.val (.tlv rest.val[0]!.val rest.val[1]!.val d) ≠ [] :=
                fun hemp => hno_err_one (.tlv b.val len.val d) (by rw [hstep_val]) (by rw [hstep_val]) (by rwa [hr0] at hemp)
              have hmem_full : (at_.val, .tlv b.val len.val d) ∈ (frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20))).items := by
                obtain ⟨_, hrem⟩ := frame_tlv_head at_.val b len (header.val.drop (at_.val + 2)) hb_n0 hb_n1 hlen_lo (by simp only [List.length_drop]; omega)
                have hd_eq : d = (RouterAccept.spec (header.val.drop (at_.val + 2))).take (len.val - 2) := by simp only [d, hrest_drop2]
                rw [hfull_split, hdrop1, ← hr1, hrem, hd_eq]; simp
              step with fault_in_spec_err rest at_.val h2 hlen_lo hlen_hi hne as ⟨off, hoff_le, e, he_mem, he_rep⟩
              step as ⟨i4, hi4⟩
              rw [u8_cast_val i4 (by scalar_tac), show i4.val = at_.val + off.val by scalar_tac]; rw [hr0] at he_mem
              exact ⟨e, .inr (.inl ⟨at_.val, .tlv b.val len.val d, hmem_full, he_mem⟩), .inl he_rep⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← List.take_of_length_le (show header.val.length ≤ at_.val by rw [hlen_val]; scalar_tac), hpref_fr]
      exact ⟨rfl, hpref_ok, hnodup⟩

/-- Full specification of `options.fault` on an IPv4 header of 20..60 octets. -/
theorem fault_contained_spec (header : Slice U8) (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60) :
    options.fault header ⦃ r =>
      match r with
      | none => let f := frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20)); f.error = none ∧ Ipv4Options.AllOk f ∧ NoDupOnce (header.val.drop 20)
      | some i => WrongAtArea (RouterAccept.spec (header.val.drop 20)) i.val ⦄ := by
  unfold options.fault; step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s header (by simp [hsl, Slice.length]) as ⟨s1, hs1⟩
  have hcopy : ∀ idx, idx < header.length → (back s1).val[idx]! = header.val[idx]! := fun idx hidx => by
    have h60a : (Array.repeat 60#usize 0#u8).val.length = 60 := (Array.repeat 60#usize 0#u8).property
    have hhl : header.val.length = header.length := rfl
    rw [hback, hs1]; simp only [List.getElem!_eq_getElem?_getD,
      List.setSlice!_getElem?_middle (Array.repeat 60#usize 0#u8).val header.val 0 idx ⟨Nat.zero_le idx, by omega, by omega⟩, Nat.sub_zero]
  have hz : (0#u8 : U8).val = 0 := by decide
  exact fault_loop_contained_spec header (back s1) h20 h60 hcopy (header.length - 20) 0#u8 20#usize []
    (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by rw [List.drop_eq_nil_of_le (by simp only [List.length_take]; scalar_tac), show (20#usize : Usize).val = 20 by decide]; simp only [RouterAccept.spec, List.map_nil, frameIpv4Options])
    (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
    ⟨by decide, by simp [hz], by simp [hz], by simp [hz]⟩ (fun _ _ _ _ _ _ _ hi _ => by cases hi)

/-- Corollary yielding `RouterAccept.WrongAt p i.val` directly when `options.fault header = ok (some i)`. -/
theorem fault_wrongAt_of_some (header : Slice U8) (p : RouterAccept.Octets) (i : U8)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (harea : header.val.drop 20 = RouterAccept.part p 20 (RouterAccept.headerLength p - 20))
    (hfault : options.fault header = ok (some i)) : RouterAccept.WrongAt p i.val := by
  have h := fault_contained_spec header h20 h60; rw [hfault, WP.spec_ok] at h
  exact wrongAtArea_to_wrongAt p (header.val.drop 20) i.val harea h

end RouterProofs.Contained.Packets
