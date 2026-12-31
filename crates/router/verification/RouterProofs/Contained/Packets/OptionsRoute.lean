import FictionetRouter.Groups.options_LOOSE
import FictionetRouter.Groups.options_has_route
import FictionetRouter.Groups.options_is_strict
import FictionetRouter.Groups.options_follow_one
import FictionetRouter.Groups.options_follow_route_loop
import RouterAcceptance.Packets
import RouterAcceptance.Ways
import RouterProofs.Contained.Packets.OptionsFault
import RouterProofs.Contained.Packets.Header
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.FollowOne
import RouterProofs.Effect.Options.Quad
import RouterProofs.Effect.Options.Valid
import Library

/-! # Scanning and following IPv4 source routes

Semantic specifications for `options.{route_of,has_route,is_strict,follow_one,
follow_route}` against `RouterAccept.{HasRoute,Follows,Options}`, plus slot
helpers, retargeting, and determinism of the final source-route destination. -/

open Aeneas Aeneas.Std Result
open fictionet_router FictionetSpec.Ip

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## Ownership contract and option-slice helpers -/

/-- Exact ownership contract for `interface.owns` on IPv4 addresses. -/
def OwnsV4Spec {D : Type} (ports : Slice (interface.Port D)) (orig : rules.Origin)
    (mine : RouterAccept.Octets → Prop) : Prop :=
  ∀ a : Array U8 4#usize,
    interface.owns ports orig (fictionet_core.addresses.Address.V4 a) ⦃ b => b = true ↔ mine a.val ⦄

/-- Presence of a source route of type `kind` in an options area. -/
def HasRouteArea (opts : RouterAccept.Octets) (kind : Nat) : Prop :=
  ∃ at_ size data, (at_, .tlv kind size data) ∈ (frameIpv4Options 20 (RouterAccept.spec opts)).items

theorem hasRouteArea_to_hasRoute (p opts : RouterAccept.Octets) (kind : Nat)
    (hopts : opts = RouterAccept.part p 20 (RouterAccept.headerLength p - 20)) :
    HasRouteArea opts kind ↔ RouterAccept.HasRoute p kind := by
  unfold HasRouteArea RouterAccept.HasRoute RouterAccept.framing; rw [hopts]

/-- The option slice starting at `j` whose length byte sits at `j + 1`. -/
def optAt (l : List U8) (j : Nat) : RouterAccept.Octets := (l.drop j).take l[j + 1]!.val

theorem setSlice_eq' (l w : List U8) (a : Nat) (h : a + w.length ≤ l.length) :
    l.setSlice! a w = l.take a ++ w ++ l.drop (a + w.length) := by
  simp [List.setSlice!, Nat.min_eq_left (by omega : w.length ≤ l.length - a)]

theorem optByte_eq_getElem! (l : List U8) (i : Nat) (hi : i < l.length) :
    RouterAccept.byte l i = l[i]!.val := by
  unfold RouterAccept.byte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, getElem!_pos l i hi]; rfl

theorem byte_append_left (o rest : RouterAccept.Octets) (i : Nat) (hi : i < o.length) :
    RouterAccept.byte (o ++ rest) i = RouterAccept.byte o i := by
  rw [optByte_eq_getElem! _ i (by simp; omega), optByte_eq_getElem! o i hi,
    List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

theorem u8_eq_wire_byte (x : U8) (n : Nat) (hx : x.val = n) (hn : n < 256) :
    x = Wire.byte n :=
  UScalar.eq_of_val_eq (by rw [Wire.byte_val, Nat.mod_eq_of_lt hn]; exact hx)

theorem part_eq_quad (l : List U8) (j : Nat) (hj : j + 4 ≤ l.length) :
    RouterAccept.part l j 4 = [l[j]!, l[j + 1]!, l[j + 2]!, l[j + 3]!] := by
  apply List.ext_getElem
  · simp [RouterAccept.part]; omega
  · intro i _ hi2; simp only [List.length_cons, List.length_nil] at hi2
    simp only [RouterAccept.part, List.getElem_take, List.getElem_drop]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [getElem!_pos l j (by omega)]; rfl
    · rw [getElem!_pos l (j + 1) (by omega)]; rfl
    · rw [getElem!_pos l (j + 2) (by omega)]; rfl
    · rw [getElem!_pos l (j + 3) (by omega)]; rfl

theorem setSlice_set2_eq_writeSlot (o new : List U8)
    (h4 : 4 ≤ RouterAccept.byte o 2) (hfit : RouterAccept.byte o 2 - 1 + new.length ≤ o.length) :
    (o.setSlice! (RouterAccept.byte o 2 - 1) new).set 2
      (Wire.byte (RouterAccept.byte o 2 + new.length)) = RouterAccept.writeSlot o new := by
  set ptr := RouterAccept.byte o 2
  have htake_split : o.take (ptr - 1) =
      o.take 2 ++ [o[2]'(by omega)] ++ RouterAccept.part o 3 (ptr - 4) := by
    rw [← List.take_succ_eq_append_getElem (by omega : 2 < o.length)]
    unfold RouterAccept.part
    conv_lhs => rw [← List.take_append_drop 3 (o.take (ptr - 1))]
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, show ptr - 1 - 3 = ptr - 4 by omega]
  rw [setSlice_eq' o new (ptr - 1) hfit, htake_split]; unfold RouterAccept.writeSlot; simp only [List.append_assoc]
  have ht2 : (o.take 2).length = 2 := by simp; omega
  rw [List.set_append_right _ _ (by omega), ht2, Nat.sub_self]
  simp only [List.cons_append, List.nil_append, List.set_cons_zero]; rfl

theorem writeSlot_length (o new : List U8)
    (h4 : 4 ≤ RouterAccept.byte o 2) (hfit : RouterAccept.byte o 2 - 1 + new.length ≤ o.length) :
    (RouterAccept.writeSlot o new).length = o.length := by
  rw [← setSlice_set2_eq_writeSlot o new h4 hfit, List.length_set, List.length_setSlice!]

theorem writeSlot_byte2 (o new : List U8)
    (h4 : 4 ≤ RouterAccept.byte o 2) (hfit : RouterAccept.byte o 2 - 1 + new.length ≤ o.length)
    (hlt : RouterAccept.byte o 2 + new.length < 256) :
    RouterAccept.byte (RouterAccept.writeSlot o new) 2 = RouterAccept.byte o 2 + new.length := by
  rw [← setSlice_set2_eq_writeSlot o new h4 hfit,
    optByte_eq_getElem! _ 2 (by rw [List.length_set, List.length_setSlice!]; omega),
    List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_setSlice!]; omega)]
  simp [Wire.byte_val, Nat.mod_eq_of_lt hlt]

theorem writeSlot_drop (o new : List U8)
    (h4 : 4 ≤ RouterAccept.byte o 2) (hfit : RouterAccept.byte o 2 - 1 + new.length ≤ o.length) :
    (RouterAccept.writeSlot o new).drop (RouterAccept.byte o 2 - 1 + new.length) =
      o.drop (RouterAccept.byte o 2 - 1 + new.length) := by
  unfold RouterAccept.writeSlot; set ptr := RouterAccept.byte o 2
  have hlen : (o.take 2 ++ [Wire.byte (ptr + new.length)] ++
      RouterAccept.part o 3 (ptr - 4) ++ new).length = ptr - 1 + new.length := by simp [RouterAccept.part]; omega
  rw [List.drop_append_of_le_length (by omega), ← hlen, List.drop_length, List.nil_append]

theorem header_writeSlot_at (header : List U8) (j sz : Nat) (new : List U8)
    (hj : j + sz ≤ header.length) (h4 : 4 ≤ header[j + 2]!.val)
    (hfit : header[j + 2]!.val - 1 + new.length ≤ sz) :
    let o := (header.drop j).take sz
    let h1 := (header.setSlice! (j + header[j + 2]!.val - 1) new).set (j + 2)
      (Wire.byte (header[j + 2]!.val + new.length))
    h1.length = header.length ∧ h1.take j = header.take j ∧
    h1.drop (j + sz) = header.drop (j + sz) ∧ (h1.drop j).take sz = RouterAccept.writeSlot o new := by
  set ptr := header[j + 2]!.val; set slot := j + ptr - 1
  set o := (header.drop j).take sz
  set h1 := (header.setSlice! slot new).set (j + 2) (Wire.byte (ptr + new.length))
  have ho_len : o.length = sz := by simp [o]; omega
  have ho2 : RouterAccept.byte o 2 = ptr := by
    rw [optByte_eq_getElem! o 2 (by omega), List.getElem!_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : j + 2 < header.length), ← getElem!_pos header (j + 2) (by omega)]; rfl
  have h1len : h1.length = header.length := by simp [h1, List.length_setSlice!]
  refine ⟨h1len, ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [h1len]
    · intro i _ hi2; have hlt : i < j := by simp at hi2; omega
      rw [List.getElem_take, List.getElem_take, ← Option.some.injEq,
        ← List.getElem?_eq_getElem (by omega : i < h1.length), ← List.getElem?_eq_getElem (by omega : i < header.length)]
      simp only [h1, List.getElem?_set_ne (by omega : j + 2 ≠ i)]
      exact List.setSlice!_getElem?_prefix header new slot i (by omega)
  · apply List.ext_getElem
    · simp [h1len]
    · intro i _ hi2; simp only [List.length_drop] at hi2
      rw [List.getElem_drop, List.getElem_drop, ← Option.some.injEq,
        ← List.getElem?_eq_getElem (by omega : j + sz + i < h1.length), ← List.getElem?_eq_getElem (by omega : j + sz + i < header.length)]
      simp only [h1, List.getElem?_set_ne (by omega : j + 2 ≠ j + sz + i)]
      exact List.setSlice!_getElem?_suffix header new slot (j + sz + i) (by omega)
  · rw [← setSlice_set2_eq_writeSlot o new (by omega) (by omega), ho2]
    apply List.ext_getElem
    · simp [h1len, ho_len, List.length_setSlice!]; omega
    · intro i hi1 hi2
      have hisz : i < sz := by simp [ho_len, List.length_setSlice!] at hi2; omega
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2,
        List.getElem?_take_of_lt hisz, List.getElem?_drop]
      by_cases heq2 : i = 2
      · subst heq2
        dsimp only [h1]
        rw [List.getElem?_set_self (by rw [List.length_setSlice!]; omega),
          List.getElem?_set_self (by rw [List.length_setSlice!, ho_len]; omega)]
      · simp only [h1, List.getElem?_set_ne (by omega : j + 2 ≠ j + i), List.getElem?_set_ne (by omega : 2 ≠ i)]
        by_cases hpre : i < ptr - 1
        · rw [List.setSlice!_getElem?_prefix header new slot (j + i) (by omega),
            List.setSlice!_getElem?_prefix o new (ptr - 1) i hpre, List.getElem?_take_of_lt hisz, List.getElem?_drop]
        · by_cases hmid : i < ptr - 1 + new.length
          · rw [List.setSlice!_getElem?_middle header new slot (j + i) ⟨by omega, by omega, by omega⟩,
              List.setSlice!_getElem?_middle o new (ptr - 1) i ⟨by omega, by omega, by omega⟩,
              show j + i - slot = i - (ptr - 1) by omega]
          · rw [List.setSlice!_getElem?_suffix header new slot (j + i) (by omega),
              List.setSlice!_getElem?_suffix o new (ptr - 1) i (by omega), List.getElem?_take_of_lt hisz, List.getElem?_drop]

theorem frame_isOption_cons (pos : Nat) (o rest : RouterAccept.Octets) (hopt : RouterAccept.IsOption o) :
    frameIpv4Options pos (RouterAccept.spec (o ++ rest)) =
      let r := frameIpv4Options (pos + o.length) (RouterAccept.spec rest)
      { r with items := (pos, .tlv (RouterAccept.byte o 0) o.length (RouterAccept.spec (o.drop 2))) :: r.items } := by
  obtain ⟨h2, h1, h0⟩ := hopt
  match o with
  | [] => simp at h2
  | [_] => simp at h2
  | b :: len :: d =>
    have hb0 : 2 ≤ b.val := h0
    have hlen : len.val = (b :: len :: d).length := h1
    have hd_len : d.length = len.val - 2 := by rw [hlen]; simp
    have h0' : (⟨b.bv⟩ : UInt8).toNat ≠ 0 := by change b.val ≠ 0; omega
    have h1' : (⟨b.bv⟩ : UInt8).toNat ≠ 1 := by change b.val ≠ 1; omega
    have hl' : (⟨len.bv⟩ : UInt8).toNat = len.val := rfl
    have hgood : ¬ (len.val < 2 ∨ len.val - 2 > (d ++ rest).length) := by simp; omega
    simp only [List.cons_append, RouterAccept.spec, List.map_cons, frameIpv4Options, h0', h1', hl', List.length_map, hgood, ↓reduceIte]
    have hsp : List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) (d ++ rest) =
        RouterAccept.spec d ++ RouterAccept.spec rest := by simp [RouterAccept.spec]
    have hsl : (RouterAccept.spec d).length = len.val - 2 := by simp [RouterAccept.spec, hd_len]
    rw [hsp, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ← hsl, List.take_length, List.drop_length, List.nil_append, ← hlen]; rfl

/-! ## `options.{route_of,has_route,is_strict}` -> `RouterAccept.HasRoute` -/

/-- Framing-aligned specification of `options.route_of_loop` on a framed header. -/
theorem route_of_loop_framed_spec (header : Slice U8) (j : Usize)
    (h60 : header.length ≤ 60) (hj : j.val ≤ header.length) (hfr : OptionsFramed (header.val.drop j.val)) :
    options.route_of_loop header j ⦃ r =>
      let items := (frameIpv4Options j.val (RouterAccept.spec (header.val.drop j.val))).items
      match r with
      | none => ∀ q op, (q, op) ∈ items → (decodeIpv4Option op).isSourceRoute = false
      | some pos =>
        j.val ≤ pos.val ∧ pos.val + 1 < header.length ∧
        2 ≤ header.val[pos.val + 1]!.val ∧ pos.val + header.val[pos.val + 1]!.val ≤ header.length ∧
        (header.val[pos.val]!.val = 131 ∨ header.val[pos.val]!.val = 137) ∧
        ∃ pre post,
          items = pre ++ (pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
            ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) :: post ∧
          frameIpv4Options j.val (RouterAccept.spec ((header.val.drop j.val).take (pos.val - j.val))) =
            { items := pre, padStart := pos.val, padding := [], error := none } ∧
          (∀ q op, (q, op) ∈ pre → (decodeIpv4Option op).isSourceRoute = false) ∧
          (∀ q op, (q, op) ∈ pre → op ≠ .single 0) ⦄ := by
  have hfit : header.length + 256 ≤ Usize.max := by scalar_tac
  have hlen_val : header.val.length = header.length := rfl
  have hLOOSE : options.LOOSE.val = 131 := by unfold options.LOOSE; decide
  have hSTRICT : options.STRICT.val = 137 := by unfold options.STRICT; decide
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk; rw [options.route_of_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hj_lt : j.val < header.length := by scalar_tac
      step as ⟨kind, hkind⟩
      have hkind_eq : kind = header.val[j.val]! := by rw [hkind, getElem!_pos header.val j.val hj_lt]
      have hdrop_j : header.val.drop j.val = kind :: header.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hj_lt, ← hkind]
      by_cases hsr : (kind = options.LOOSE) || (kind = options.STRICT)
      · simp only [hsr, ↓reduceIte, WP.spec_ok]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hsr
        have hkval : kind.val = 131 ∨ kind.val = 137 :=
          hsr.elim (fun h => .inl (by rw [h]; exact hLOOSE)) (fun h => .inr (by rw [h]; exact hSTRICT))
        rw [hdrop_j] at hfr; unfold OptionsFramed at hfr
        simp only [show kind.val ≠ 0 by omega, show kind.val ≠ 1 by omega, ↓reduceIte] at hfr
        have h1lt : j.val + 1 < header.length := by
          by_contra hge; rw [List.drop_eq_nil_of_le (by omega)] at hfr; exact hfr
        have hdrop1 : header.val.drop (j.val + 1) = header.val[j.val + 1]! :: header.val.drop (j.val + 2) := by
          rw [List.drop_eq_getElem_cons h1lt, getElem!_pos header.val (j.val + 1) h1lt]
        rw [hdrop1] at hfr; obtain ⟨h2, hfit_t, _⟩ := hfr
        have hfit_h : j.val + header.val[j.val + 1]!.val ≤ header.length := by
          simp only [List.length_drop] at hfit_t; omega
        refine ⟨Nat.le_refl _, h1lt, h2, hfit_h, (by rw [← hkind_eq]; exact hkval), [],
          (frameIpv4Options (j.val + header.val[j.val + 1]!.val)
            ((RouterAccept.spec (header.val.drop (j.val + 2))).drop (header.val[j.val + 1]!.val - 2))).items,
          ?_, ?_, (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm)⟩
        · rw [hdrop_j, hdrop1, ← hkind_eq]
          have h0' : (⟨kind.bv⟩ : UInt8).toNat ≠ 0 := by change kind.val ≠ 0; omega
          have h1' : (⟨kind.bv⟩ : UInt8).toNat ≠ 1 := by change kind.val ≠ 1; omega
          have hl' : (⟨header.val[j.val + 1]!.bv⟩ : UInt8).toNat = header.val[j.val + 1]!.val := rfl
          simp only [RouterAccept.spec, List.map_cons, frameIpv4Options, h0', h1', hl',
            List.length_map, List.length_drop, hlen_val,
            show ¬ (header.val[j.val + 1]!.val < 2 ∨ header.val[j.val + 1]!.val - 2 > header.length - (j.val + 2)) by omega,
            ↓reduceIte, List.nil_append]; rfl
        · simp [RouterAccept.spec, frameIpv4Options]
      · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsr
        have hk_nsr : kind.val ≠ 131 ∧ kind.val ≠ 137 :=
          ⟨fun h => hsr.1 (UScalar.eq_of_val_eq (by omega)), fun h => hsr.2 (UScalar.eq_of_val_eq (by omega))⟩
        step with RouterProofs.Effect.Options.end_of_spec header j hj_lt hfit as ⟨e, hgt_e, hle_e, he0, he1, he2⟩
        by_cases hk0 : kind.val = 0
        · have he_end : e.val = header.length := he0 (by rw [← hkind_eq]; exact UScalar.eq_of_val_eq hk0)
          rw [options.route_of_loop]; simp only [show ¬ (e < Slice.len header) by scalar_tac, ↓reduceIte, WP.spec_ok]
          intro q op hm; rw [hdrop_j, RouterAccept.spec, List.map_cons, frameIpv4Options.eq_def] at hm
          have h0n : (⟨kind.bv⟩ : UInt8).toNat = 0 := hk0
          simp only [h0n, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
          rw [hm.2]; rfl
        · by_cases hk1 : kind.val = 1
          · have he_1 : e.val = j.val + 1 := he1 (by rw [← hkind_eq]; exact UScalar.eq_of_val_eq hk1)
            have hfr1 : OptionsFramed (header.val.drop e.val) := by
              rw [hdrop_j] at hfr; unfold OptionsFramed at hfr; rw [he_1]; simpa [hk0, hk1] using hfr
            apply WP.spec_mono (ih (header.length - e.val) (by omega) e hle_e hfr1 rfl)
            intro r hr
            have h0n : (⟨kind.bv⟩ : UInt8).toNat ≠ 0 := hk0
            have h1n : (⟨kind.bv⟩ : UInt8).toNat = 1 := hk1
            have hitems_eq : (frameIpv4Options j.val (RouterAccept.spec (header.val.drop j.val))).items =
                (j.val, .single 1) :: (frameIpv4Options e.val (RouterAccept.spec (header.val.drop e.val))).items := by
              rw [hdrop_j, he_1, RouterAccept.spec, List.map_cons, frameIpv4Options.eq_def]
              simp only [h0n, ↓reduceIte]; simp only [h1n, ↓reduceIte]; rfl
            rw [hitems_eq]
            cases r with
            | none => intro q op hm; exact (List.mem_cons.mp hm).elim (fun h => by rw [(Prod.mk.inj h).2]; rfl) (hr q op)
            | some pos =>
              obtain ⟨hjp, h1p, h2p, hfp, hkp, pre, post, hpre_eq, hpre_fr, hpre_nsr, hpre_no0⟩ := hr
              refine ⟨by omega, h1p, h2p, hfp, hkp, (j.val, .single 1) :: pre, post, (by rw [hpre_eq, List.cons_append]), ?_,
                (fun q op hm => (List.mem_cons.mp hm).elim (fun h => by rw [(Prod.mk.inj h).2]; rfl) (hpre_nsr q op)),
                (fun q op hm => (List.mem_cons.mp hm).elim (fun h hc => by rw [(Prod.mk.inj h).2] at hc; cases hc) (hpre_no0 q op))⟩
              rw [hdrop_j, show pos.val - j.val = (pos.val - e.val) + 1 by omega, List.take_succ_cons, ← he_1,
                RouterAccept.spec, List.map_cons, frameIpv4Options.eq_def]
              simp only [h0n, ↓reduceIte]; simp only [h1n, ↓reduceIte]
              rw [he_1, RouterAccept.spec] at hpre_fr
              rw [he_1, hpre_fr]
          · rw [hdrop_j] at hfr; unfold OptionsFramed at hfr; simp only [hk0, hk1, ↓reduceIte] at hfr
            have h1lt : j.val + 1 < header.length := by
              by_contra hge; rw [List.drop_eq_nil_of_le (by omega)] at hfr; exact hfr
            have hdrop1 : header.val.drop (j.val + 1) = header.val[j.val + 1]! :: header.val.drop (j.val + 2) := by
              rw [List.drop_eq_getElem_cons h1lt, getElem!_pos header.val (j.val + 1) h1lt]
            rw [hdrop1] at hfr; obtain ⟨h2, hfit_t, hfr_rem⟩ := hfr
            set sz := header.val[j.val + 1]!
            have hfit_h : j.val + sz.val ≤ header.length := by simp only [List.length_drop] at hfit_t; omega
            have he_eq : e.val = j.val + sz.val :=
              he2 (fun h => hk0 (by rw [hkind_eq, h]; rfl)) (fun h => hk1 (by rw [hkind_eq, h]; rfl)) h1lt h2 hfit_h
            have hfr_e : OptionsFramed (header.val.drop e.val) := by
              have : (header.val.drop (j.val + 2)).drop (sz.val - 2) = header.val.drop e.val := by
                rw [List.drop_drop, he_eq]; congr 1; omega
              rwa [← this]
            let o : RouterAccept.Octets := (header.val.drop j.val).take sz.val
            have ho_eq : o = kind :: sz :: (header.val.drop (j.val + 2)).take (sz.val - 2) := by
              dsimp only [o]; rw [hdrop_j, hdrop1]
              conv_lhs => rw [show sz.val = (sz.val - 2) + 1 + 1 by omega]
              rw [List.take_succ_cons, List.take_succ_cons]
            have ho_len : o.length = sz.val := by simp only [o, List.length_take, List.length_drop, hlen_val]; omega
            have ho_opt : RouterAccept.IsOption o := by
              have hb0 : RouterAccept.byte o 0 = kind.val := by rw [ho_eq]; rfl
              have hb1 : RouterAccept.byte o 1 = sz.val := by rw [ho_eq]; rfl
              exact ⟨by omega, (by rw [hb1, ho_len]), by omega⟩
            have hsplit : header.val.drop j.val = o ++ header.val.drop e.val := by
              dsimp only [o]
              rw [← show (header.val.drop j.val).drop sz.val = header.val.drop e.val by rw [List.drop_drop, he_eq],
                List.take_append_drop]
            have hitems_eq : (frameIpv4Options j.val (RouterAccept.spec (header.val.drop j.val))).items =
                (j.val, .tlv (RouterAccept.byte o 0) o.length (RouterAccept.spec (o.drop 2))) ::
                (frameIpv4Options e.val (RouterAccept.spec (header.val.drop e.val))).items := by
              rw [hsplit, frame_isOption_cons j.val o _ ho_opt, ho_len, ← he_eq]
            have hhead_nsr : (decodeIpv4Option (.tlv (RouterAccept.byte o 0) o.length
                (RouterAccept.spec (o.drop 2)))).isSourceRoute = false := by
              rw [show RouterAccept.byte o 0 = kind.val by rw [ho_eq]; rfl]
              dsimp only [decodeIpv4Option]; split_ifs <;> simp [Ipv4Option.isSourceRoute] <;> omega
            apply WP.spec_mono (ih (header.length - e.val) (by omega) e hle_e hfr_e rfl)
            intro r hr; rw [hitems_eq]
            cases r with
            | none => intro q op hm; exact (List.mem_cons.mp hm).elim (fun h => by rw [(Prod.mk.inj h).2]; exact hhead_nsr) (hr q op)
            | some pos =>
              obtain ⟨hjp, h1p, h2p, hfp, hkp, pre, post, hpre_eq, hpre_fr, hpre_nsr, hpre_no0⟩ := hr
              refine ⟨by omega, h1p, h2p, hfp, hkp,
                (j.val, .tlv (RouterAccept.byte o 0) o.length (RouterAccept.spec (o.drop 2))) :: pre, post,
                (by rw [hpre_eq, List.cons_append]), ?_,
                (fun q op hm => (List.mem_cons.mp hm).elim (fun h => by rw [(Prod.mk.inj h).2]; exact hhead_nsr) (hpre_nsr q op)),
                (fun q op hm => (List.mem_cons.mp hm).elim (fun h hc => by rw [(Prod.mk.inj h).2] at hc; cases hc) (hpre_no0 q op))⟩
              have htake_split : (header.val.drop j.val).take (pos.val - j.val) = o ++ (header.val.drop e.val).take (pos.val - e.val) := by
                rw [hsplit, List.take_append, List.take_of_length_le (by omega), show pos.val - j.val - o.length = pos.val - e.val by omega]
              rw [htake_split, frame_isOption_cons j.val o _ ho_opt, ho_len, ← he_eq, hpre_fr]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro q op hm; rw [List.drop_eq_nil_of_le (by rw [hlen_val]; scalar_tac)] at hm
      simp [RouterAccept.spec, frameIpv4Options] at hm

/-- `options.has_route` decides whether a framed IPv4 header contains a source route. -/
theorem has_route_spec_framed (header : Slice U8) (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hfr : OptionsFramed (header.val.drop 20)) :
    options.has_route header ⦃ b =>
      b = true ↔ HasRouteArea (header.val.drop 20) 131 ∨ HasRouteArea (header.val.drop 20) 137 ⦄ := by
  unfold options.has_route
  step with route_of_loop_framed_spec header 20#usize h60 (by scalar_tac) hfr as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun ⟨p, sz, d, hm⟩ => by have := ho p (.tlv 131 sz d) hm; simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at this,
      fun ⟨p, sz, d, hm⟩ => by have := ho p (.tlv 137 sz d) hm; simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at this⟩
  | some pos =>
    simp only [Option.isSome_some, true_iff]
    obtain ⟨_, _, _, _, hkp, pre, post, hitems, _, _, _⟩ := ho
    have hmem : (pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
        ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) ∈
        (frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20))).items := by rw [hitems]; simp
    rcases hkp with h131 | h137
    · exact .inl ⟨pos.val, _, _, by rw [← h131]; exact hmem⟩
    · exact .inr ⟨pos.val, _, _, by rw [← h137]; exact hmem⟩

/-- `options.is_strict` decides whether a framed, duplicate-free IPv4 header
contains a strict source route option (type 137). -/
theorem is_strict_spec_framed (header : Slice U8) (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hfr : OptionsFramed (header.val.drop 20)) (hnd : NoDupOnce (header.val.drop 20)) :
    options.is_strict header ⦃ b => b = true ↔ HasRouteArea (header.val.drop 20) 137 ⦄ := by
  have hlen_val : header.val.length = header.length := rfl
  have hSTRICT : options.STRICT.val = 137 := by unfold options.STRICT; decide
  unfold options.is_strict
  step with route_of_loop_framed_spec header 20#usize h60 (by scalar_tac) hfr as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨p, sz, d, hm⟩; have := ho p (.tlv 137 sz d) hm; simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at this
  | some pos =>
    obtain ⟨_, h1lt, _, _, hkp, pre, post, hitems, _, hpre_nsr, _⟩ := ho
    step as ⟨kind, hkind⟩
    have hkind_eq : kind = header.val[pos.val]! := by rw [hkind, getElem!_pos header.val pos.val (by omega)]
    have hmem : (pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
        ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) ∈
        (frameIpv4Options 20 (RouterAccept.spec (header.val.drop 20))).items := by rw [hitems]; simp
    constructor
    · intro hst
      have hk137 : header.val[pos.val]!.val = 137 := by rw [← hkind_eq, decide_eq_true_eq.mp hst]; exact hSTRICT
      exact ⟨pos.val, _, _, by rw [← hk137]; exact hmem⟩
    · rintro ⟨q, sz, d, hqmem⟩
      rw [hitems] at hqmem; simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hqmem
      rcases hqmem with hpre | ⟨_, htlv⟩ | hpost
      · have := hpre_nsr q (.tlv 137 sz d) hpre; simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at this
      · have hk137 : header.val[pos.val]!.val = 137 := (RawOption.tlv.inj htlv).1.symm
        have hkeq : kind = options.STRICT := UScalar.eq_of_val_eq (by rw [hkind_eq, hk137, hSTRICT])
        simp [hkeq]
      · exfalso
        have hnd' : NoDupOnceItems (pre ++ (pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
            ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) :: post) := by
          unfold NoDupOnce at hnd; rwa [hitems] at hnd
        have hnd_tail : NoDupOnceItems ((pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
            ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) :: post) := by
          have hdrop : ∀ p, NoDupOnceItems (p ++ (pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
              ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) :: post) →
              NoDupOnceItems ((pos.val, .tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
              ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2))) :: post) := by
            intro p; induction p with | nil => exact id | cons _ _ ih => exact fun h => ih h.tail
          exact hdrop pre hnd'
        have hsr_pos : (decodeIpv4Option (.tlv header.val[pos.val]!.val header.val[pos.val + 1]!.val
            ((RouterAccept.spec (header.val.drop (pos.val + 2))).take (header.val[pos.val + 1]!.val - 2)))).isSourceRoute = true := by
          rcases hkp with h131 | h137
          · rw [h131]; simp [decodeIpv4Option, Ipv4Option.isSourceRoute]
          · rw [h137]; simp [decodeIpv4Option, Ipv4Option.isSourceRoute]
        have hfalse := hnd_tail.no_later_route hsr_pos q (.tlv 137 sz d) hpost
        simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at hfalse

/-! ## `options.{follow_one,follow_route}` -> `RouterAccept.Follows` -/

theorem follow_one_semantic {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (header : Slice U8) (j : Usize) (me : Array U8 4#usize)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60) (hj20 : 20 ≤ j.val)
    (hj1 : j.val + 1 < header.length) (hfit : j.val + header.val[j.val + 1]!.val ≤ header.length)
    (hopt : RouterProofs.Effect.Options.RouteOptOk header.val[j.val + 1]!.val header.val[j.val + 2]!.val) :
    options.follow_one header j ports orig me ⦃ r =>
      r.2.length = header.length ∧ r.2.val.take 16 = header.val.take 16 ∧
      (r.2.val.drop 20).take (j.val - 20) = (header.val.drop 20).take (j.val - 20) ∧
      r.2.val.drop (j.val + header.val[j.val + 1]!.val) = header.val.drop (j.val + header.val[j.val + 1]!.val) ∧
      r.2.val[j.val + 1]! = header.val[j.val + 1]! ∧
      RouterProofs.Effect.Options.RouteOptOk r.2.val[j.val + 1]!.val r.2.val[j.val + 2]!.val ∧
      (r.1 = false → r.2 = header ∧
        (w.mine (RouterAccept.part header.val 16 4) → (optAt header.val j.val).length < RouterAccept.byte (optAt header.val j.val) 2)) ∧
      (r.1 = true →
        w.mine (RouterAccept.part header.val 16 4) ∧ RouterAccept.HasSlot (optAt header.val j.val) 4 ∧
        RouterAccept.part r.2.val 16 4 = RouterAccept.slot (optAt header.val j.val) 4 ∧
        optAt r.2.val j.val = RouterAccept.writeSlot (optAt header.val j.val) me.val ∧
        header.val[j.val + 2]!.val ≤ header.val[j.val + 1]!.val ∧
        r.2.val[j.val + 2]!.val = header.val[j.val + 2]!.val + 4) ⦄ := by
  have hmax : header.length ≤ Usize.max := header.property
  have hme4 : me.val.length = 4 := by simp
  have hsz3 : 3 ≤ header.val[j.val + 1]!.val := hopt.1
  have hj2 : j.val + 2 < header.length := by omega
  have hplen : header.val.length = header.length := rfl
  have ho_len : (optAt header.val j.val).length = header.val[j.val + 1]!.val := by
    simp only [optAt, List.length_take, List.length_drop, hplen]; omega
  have ho_b2 : RouterAccept.byte (optAt header.val j.val) 2 = header.val[j.val + 2]!.val := by
    rw [optByte_eq_getElem! _ 2 (by omega), List.getElem!_eq_getElem?_getD,
      optAt, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : j.val + 2 < header.val.length), ← getElem!_pos header.val (j.val + 2) (by omega)]; rfl
  unfold options.follow_one
  step as ⟨i, hi⟩; step as ⟨ptr, hptr⟩
  have hptr_eq : ptr = header.val[j.val + 2]! := by rw [hptr, ← getElem!_pos header.val i.val (by omega), hi]
  step as ⟨i2, hi2⟩; step as ⟨sz, hsz⟩
  have hsz_eq : sz = header.val[j.val + 1]! := by rw [hsz, ← getElem!_pos header.val i2.val (by omega), hi2]
  by_cases hgt : ptr > sz
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
    have hlt_sz : header.val[j.val + 1]!.val < header.val[j.val + 2]!.val := by
      have hltp : sz.val < ptr.val := by scalar_tac
      rwa [hptr_eq, hsz_eq] at hltp
    exact ⟨trivial, trivial, trivial, trivial, trivial, hopt, fun _ => ⟨trivial, fun _ => by omega⟩, fun h => by cases h⟩
  · simp only [hgt, ↓reduceIte]
    have hple : header.val[j.val + 2]!.val ≤ header.val[j.val + 1]!.val := by
      have hlep : ptr.val ≤ sz.val := by scalar_tac
      rwa [hptr_eq, hsz_eq] at hlep
    obtain ⟨hp4, hroom⟩ := hopt.2.2.2 hple
    have hp_ge4 : 4 ≤ header.val[j.val + 2]!.val := hopt.2.2.1
    step with RouterProofs.Effect.Options.quad_spec header 16#usize (by scalar_tac) as ⟨a, ha⟩
    have ha_part : a.val = RouterAccept.part header.val 16 4 := by rw [ha, part_eq_quad header.val 16 (by omega)]
    step with hOwns a as ⟨b, hb⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hnm : ¬ w.mine (RouterAccept.part header.val 16 4) := by
        rw [← ha_part]; intro hm; exact Bool.false_ne_true (hb.mpr hm)
      exact ⟨trivial, trivial, trivial, trivial, trivial, hopt, fun _ => ⟨trivial, fun hm => absurd hm hnm⟩, fun h => by cases h⟩
    | true =>
      simp only [↓reduceIte]
      have hmine : w.mine (RouterAccept.part header.val 16 4) := by rw [← ha_part]; exact hb.mp rfl
      step as ⟨i4, hi4⟩; have hi4_eq : i4 = header.val[j.val + 2]! := by rw [hi4, ← getElem!_pos header.val i.val (by omega), hi]
      step as ⟨i5, hi5⟩; have hi5_val : i5.val = header.val[j.val + 2]!.val := by rw [hi5, U8.cast_Usize_val_eq, hi4_eq]
      step as ⟨i6, hi6⟩; step as ⟨slot, hslot⟩
      have hslot_eq : slot.val = j.val + header.val[j.val + 2]!.val - 1 := by omega
      step with RouterProofs.Effect.Options.quad_spec header slot (by omega) as ⟨next, hnext⟩
      have hnext4 : next.val.length = 4 := by simp
      have hnext_slot : next.val = RouterAccept.slot (optAt header.val j.val) 4 := by
        rw [hnext, ← part_eq_quad header.val slot.val (by omega)]
        unfold RouterAccept.slot RouterAccept.part; rw [ho_b2]; unfold optAt
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show j.val + (header.val[j.val + 2]!.val - 1) = slot.val by omega]
      step as ⟨i7, hi7⟩; step as ⟨s, back, hs, hsl, hback⟩; simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice me)
        (by simp [hsl, hi7, Slice.length, Array.val_to_slice, hme4]) as ⟨s2, hs2⟩
      have hlen1 : (back s2).length = header.length := by
        show (back s2).val.length = header.val.length; rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
      have hblen1 : (back s2).val.length = (back s2).length := rfl
      have hpre1 : ∀ k, k < slot.val → (back s2).val[k]! = header.val[k]! := fun k hk => by
        rw [hback, Slice.setSlice!_val]; simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
      step as ⟨i8, hi8⟩
      have hi8_eq : i8.val = header.val[j.val + 2]!.val := by
        have : i8 = (back s2).val[j.val + 2]! := by rw [hi8, ← getElem!_pos (back s2).val i.val (by omega), hi]
        rw [this, hpre1 (j.val + 2) (by omega)]
      step as ⟨i9, hi9⟩; step as ⟨header2, hheader2⟩
      have hi9_wb : i9 = Wire.byte (header.val[j.val + 2]!.val + me.val.length) :=
        u8_eq_wire_byte i9 _ (by rw [hi9, hi8_eq, hme4]) (by omega)
      have hh2_eq : header2.val = (header.val.setSlice! (j.val + header.val[j.val + 2]!.val - 1) me.val).set
          (j.val + 2) (Wire.byte (header.val[j.val + 2]!.val + me.val.length)) := by
        rw [hheader2, Slice.set_val_eq, hback, Slice.setSlice!_val, hs2, Array.val_to_slice, hslot_eq, hi, hi9_wb]
      obtain ⟨hh2_len, hh2_takej, hh2_drop, hh2_opt⟩ :=
        header_writeSlot_at header.val j.val header.val[j.val + 1]!.val me.val hfit hp_ge4 (by omega)
      rw [← hh2_eq] at hh2_len hh2_takej hh2_drop hh2_opt
      step as ⟨s3, back1, hs3, hsl3, hback1⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s3 (Array.to_slice next)
        (by simp [hsl3, Slice.length, Array.val_to_slice, hnext4]) as ⟨s5, hs5⟩
      have hh3_val : (back1 s5).val = header2.val.take 16 ++ next.val ++ header2.val.drop 20 := by
        rw [hback1, Slice.setSlice!_val, hs5, Array.val_to_slice, setSlice_eq' header2.val next.val 16 (by omega), hnext4]
      have hh3_len : (back1 s5).length = header.length := by
        show (back1 s5).val.length = header.val.length; rw [hh3_val]; simp [hh2_len, hnext4]; omega
      have ht16 : (header2.val.take 16).length = 16 := by simp [hh2_len]; omega
      have ht20 : (header2.val.take 16 ++ next.val).length = 20 := by simp [ht16, hnext4]
      have hh3_take16 : (back1 s5).val.take 16 = header.val.take 16 := by
        rw [hh3_val, List.append_assoc, List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
        have := congrArg (List.take 16) hh2_takej
        rwa [List.take_take, Nat.min_eq_left (by omega), List.take_take, Nat.min_eq_left (by omega)] at this
      have hh3_drop20 : (back1 s5).val.drop 20 = header2.val.drop 20 := by
        rw [hh3_val, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      have hh3_part16 : RouterAccept.part (back1 s5).val 16 4 = next.val := by
        unfold RouterAccept.part
        rw [hh3_val, List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hh3_dropj : (back1 s5).val.drop j.val = header2.val.drop j.val := by
        have := congrArg (List.drop (j.val - 20)) hh3_drop20
        rwa [List.drop_drop, List.drop_drop, Nat.add_sub_cancel' hj20] at this
      have h1_eq3 : (back1 s5).val[j.val + 1]! = header.val[j.val + 1]! := by
        have hget : ∀ (l : List U8), l[j.val + 1]! = (l.drop j.val)[1]! := fun l => by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
        rw [hget _, hh3_dropj, ← hget _, hh2_eq,
          List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega : j.val + 2 ≠ j.val + 1),
          List.setSlice!_getElem?_prefix _ _ _ _ (by omega), ← List.getElem!_eq_getElem?_getD]
      have h2_eq3 : (back1 s5).val[j.val + 2]!.val = header.val[j.val + 2]!.val + 4 := by
        have hget : ∀ (l : List U8), l[j.val + 2]! = (l.drop j.val)[2]! := fun l => by
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
        rw [hget _, hh3_dropj, ← hget _, hh2_eq,
          List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_setSlice!]; omega)]
        simp only [Option.getD_some, Wire.byte_val, hme4]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨hh3_len, hh3_take16, ?_, ?_, h1_eq3, ?_, (fun h => by cases h), fun _ => ?_⟩
      · rw [hh3_drop20]; have := congrArg (List.drop 20) hh2_takej; rwa [List.drop_take, List.drop_take] at this
      · have := congrArg (List.drop (j.val + header.val[j.val + 1]!.val - 20)) hh3_drop20
        rwa [List.drop_drop, List.drop_drop, Nat.add_sub_cancel' (by omega), hh2_drop] at this
      · rw [h1_eq3, h2_eq3]; exact RouterProofs.Effect.Options.routeOptOk_step _ _ hopt hple
      · refine ⟨hmine, ⟨by omega, by omega⟩, (by rw [hh3_part16, hnext_slot]), ?_, hple, h2_eq3⟩
        unfold optAt; rw [h1_eq3, hh3_dropj]; exact hh2_opt

/-- Semantic loop spec for `options.follow_route_loop` proving `RouterAccept.Follows`. -/
theorem follow_route_loop_semantic {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (header : Slice U8) (me : Array U8 4#usize) (j : Usize)
    (hme : w.me me.val) (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60) (hj20 : 20 ≤ j.val)
    (hj1 : j.val + 1 < header.length) (hfit : j.val + header.val[j.val + 1]!.val ≤ header.length)
    (hopt : RouterProofs.Effect.Options.RouteOptOk header.val[j.val + 1]!.val header.val[j.val + 2]!.val) :
    options.follow_route_loop header ports orig me j ⦃ header' =>
      header'.length = header.length ∧ header'.val.take 16 = header.val.take 16 ∧
      (header'.val.drop 20).take (j.val - 20) = (header.val.drop 20).take (j.val - 20) ∧
      header'.val.drop (j.val + header.val[j.val + 1]!.val) = header.val.drop (j.val + header.val[j.val + 1]!.val) ∧
      header'.val[j.val + 1]! = header.val[j.val + 1]! ∧
      RouterAccept.Follows (some w) (RouterAccept.part header.val 16 4) (optAt header.val j.val)
        (RouterAccept.part header'.val 16 4) (optAt header'.val j.val) ⦄ := by
  generalize hk : header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val = k
  induction k using Nat.strong_induction_on generalizing header with
  | _ k ih =>
    subst hk; rw [options.follow_route_loop]
    step with follow_one_semantic hOwns header j me h20 h60 hj20 hj1 hfit hopt
      as ⟨b, h1, hlen1, ht16, hpre, hpost, hsz1, hopt1, hfalse, htrue⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      obtain ⟨rfl, hdone⟩ := hfalse rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, RouterAccept.Follows.ends (fun w' hw' hm => by cases hw'; exact hdone hm)⟩
    | true =>
      simp only [↓reduceIte]; obtain ⟨hmine, hslot, hpart1, hws1, hple, hptr1⟩ := htrue rfl
      have hdec : h1.val[j.val + 1]!.val + 1 - h1.val[j.val + 2]!.val <
          header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val := by rw [hsz1, hptr1]; omega
      apply WP.spec_mono (ih _ hdec h1 (by omega) (by omega) (by omega) (by rw [hsz1, hlen1]; exact hfit) hopt1 rfl)
      intro h' ⟨hlen', ht16', hpre', hpost', hsz', hfol'⟩
      rw [hsz1] at hpost'
      refine ⟨hlen'.trans hlen1, ht16'.trans ht16, hpre'.trans hpre, hpost'.trans hpost, hsz'.trans hsz1, ?_⟩
      rw [hpart1, hws1] at hfol'; exact RouterAccept.Follows.step hmine hslot hme hfol'

/-! ## Retargeting and determinism of `Follows` and `Options` -/

/-- Retargets a `Follows` derivation that used arbitrary 4-octet `me` values
(such as `[0, 0, 0, 0]` in `table.next_stop`) to a real `Writer` `w`. -/
theorem follows_retarget_me {w : RouterAccept.Writer} {dest o1 last o1' : RouterAccept.Octets}
    (hf : RouterAccept.Follows (some ⟨w.mine, fun me => me.length = 4, w.clock⟩) dest o1 last o1')
    (hself : ∀ d, w.mine d → d.length = 4 → w.me d) :
    ∀ o2 : RouterAccept.Octets, o2.length = o1.length → o1.length ≤ 40 →
      RouterAccept.byte o2 2 = RouterAccept.byte o1 2 →
      o2.drop (RouterAccept.byte o2 2 - 1) = o1.drop (RouterAccept.byte o1 2 - 1) →
      dest.length = 4 → ∃ o2', RouterAccept.Follows (some w) dest o2 last o2' := by
  generalize how : (some ⟨w.mine, fun me => me.length = 4, w.clock⟩ : Option RouterAccept.Writer) = ow at hf
  induction hf with
  | ends hdone =>
    subst how
    intro o2 hlen _ hb2 _ _
    exact ⟨o2, RouterAccept.Follows.ends (fun w' hw' hm => by cases hw'; rw [hlen, hb2]; exact hdone _ rfl hm)⟩
  | @step _ dest o me last o' here free hme4 rest ih =>
    cases how
    intro o2 hlen h40 hb2 hdrop hdest4
    have hfree2 : RouterAccept.HasSlot o2 4 := ⟨by have := free.1; omega, by have := free.2; omega⟩
    have hslot_eq : RouterAccept.slot o2 4 = RouterAccept.slot o 4 := by
      unfold RouterAccept.slot RouterAccept.part; rw [hdrop]
    have hslot_len : (RouterAccept.slot o 4).length = 4 := by
      unfold RouterAccept.slot RouterAccept.part; simp; have := free.2; omega
    have hws_len1 : (RouterAccept.writeSlot o me).length = o.length :=
      writeSlot_length o me free.1 (by rw [hme4]; exact free.2)
    have hws_len2 : (RouterAccept.writeSlot o2 dest).length = o2.length :=
      writeSlot_length o2 dest hfree2.1 (by rw [hdest4]; exact hfree2.2)
    have hws_b2_1 : RouterAccept.byte (RouterAccept.writeSlot o me) 2 = RouterAccept.byte o 2 + 4 := by
      have := writeSlot_byte2 o me free.1 (by rw [hme4]; exact free.2) (by rw [hme4]; have := free.2; omega)
      rwa [hme4] at this
    have hws_b2_2 : RouterAccept.byte (RouterAccept.writeSlot o2 dest) 2 = RouterAccept.byte o2 2 + 4 := by
      have := writeSlot_byte2 o2 dest hfree2.1 (by rw [hdest4]; exact hfree2.2) (by rw [hdest4]; have := free.2; omega)
      rwa [hdest4] at this
    have hws_drop : (RouterAccept.writeSlot o2 dest).drop (RouterAccept.byte (RouterAccept.writeSlot o2 dest) 2 - 1) =
        (RouterAccept.writeSlot o me).drop (RouterAccept.byte (RouterAccept.writeSlot o me) 2 - 1) := by
      rw [hws_b2_2, hws_b2_1]
      have hd1 := writeSlot_drop o me free.1 (by rw [hme4]; exact free.2)
      have hd2 := writeSlot_drop o2 dest hfree2.1 (by rw [hdest4]; exact hfree2.2)
      rw [hme4] at hd1; rw [hdest4] at hd2
      rw [show RouterAccept.byte o2 2 + 4 - 1 = RouterAccept.byte o2 2 - 1 + 4 by have := hfree2.1; omega,
        show RouterAccept.byte o 2 + 4 - 1 = RouterAccept.byte o 2 - 1 + 4 by have := free.1; omega, hd2, hd1]
      have := congrArg (List.drop 4) hdrop
      rwa [List.drop_drop, List.drop_drop] at this
    obtain ⟨o2', hrest'⟩ := ih rfl (RouterAccept.writeSlot o2 dest) (by omega) (by omega) (by omega) hws_drop hslot_len
    exact ⟨o2', RouterAccept.Follows.step here hfree2 (hself dest here hdest4) (by rw [hslot_eq]; exact hrest')⟩

/-- Uniqueness of the final destination in `RouterAccept.Follows` when `w.me`
fixes length 4 and the option has length at most 40. -/
theorem follows_last_unique {w : RouterAccept.Writer} (hme4 : ∀ me, w.me me → me.length = 4)
    {dest o1 last1 o1' : RouterAccept.Octets} (hf1 : RouterAccept.Follows (some w) dest o1 last1 o1') :
    ∀ {o2 last2 o2' : RouterAccept.Octets}, RouterAccept.Follows (some w) dest o2 last2 o2' →
      o2.length = o1.length → o1.length ≤ 40 →
      RouterAccept.byte o2 2 = RouterAccept.byte o1 2 →
      o2.drop (RouterAccept.byte o2 2 - 1) = o1.drop (RouterAccept.byte o1 2 - 1) →
      last1 = last2 := by
  generalize how : (some w : Option RouterAccept.Writer) = ow at hf1
  induction hf1 with
  | ends hdone1 =>
    subst how
    intro o2 last2 o2' hf2 hlen _ hb2 _
    cases hf2 with
    | ends => rfl
    | step here2 free2 _ _ =>
      have := hdone1 _ rfl here2; have := free2.2; omega
  | @step _ dest o me1 last1 o1' here1 free1 own1 rest1 ih =>
    cases how
    intro o2 last2 o2' hf2 hlen h40 hb2 hdrop
    cases hf2 with
    | ends hdone2 =>
      have := hdone2 _ rfl here1; have := free1.2; omega
    | @step _ _ _ me2 _ o2' _ free2 own2 rest2 =>
      have hm1 := hme4 me1 own1; have hm2 := hme4 me2 own2
      have hslot : RouterAccept.slot o2 4 = RouterAccept.slot o 4 := by
        unfold RouterAccept.slot RouterAccept.part; rw [hdrop]
      rw [hslot] at rest2
      have hl1 := writeSlot_length o me1 free1.1 (by rw [hm1]; exact free1.2)
      have hl2 := writeSlot_length o2 me2 free2.1 (by rw [hm2]; exact free2.2)
      have hb1' := writeSlot_byte2 o me1 free1.1 (by rw [hm1]; exact free1.2) (by rw [hm1]; have := free1.2; omega)
      have hb2' := writeSlot_byte2 o2 me2 free2.1 (by rw [hm2]; exact free2.2) (by rw [hm2]; have := free2.2; omega)
      have hd1 := writeSlot_drop o me1 free1.1 (by rw [hm1]; exact free1.2)
      have hd2 := writeSlot_drop o2 me2 free2.1 (by rw [hm2]; exact free2.2)
      rw [hm1] at hb1' hd1; rw [hm2] at hb2' hd2
      have hdrop' : (RouterAccept.writeSlot o2 me2).drop (RouterAccept.byte (RouterAccept.writeSlot o2 me2) 2 - 1) =
          (RouterAccept.writeSlot o me1).drop (RouterAccept.byte (RouterAccept.writeSlot o me1) 2 - 1) := by
        rw [hb2', hb1', show RouterAccept.byte o2 2 + 4 - 1 = RouterAccept.byte o2 2 - 1 + 4 by have := free2.1; omega,
          show RouterAccept.byte o 2 + 4 - 1 = RouterAccept.byte o 2 - 1 + 4 by have := free1.1; omega, hd2, hd1]
        have := congrArg (List.drop 4) hdrop; rwa [List.drop_drop, List.drop_drop] at this
      exact ih rfl rest2 (by omega) (by omega) (by omega) hdrop'

private theorem isOption_ne_cons_lt2 {o rest r : RouterAccept.Octets} {b : U8}
    (hopt : RouterAccept.IsOption o) (hb : b.val < 2) (h : o ++ rest = b :: r) : False := by
  cases o with
  | nil => have := hopt.1; simp at this
  | cons a l =>
    simp only [List.cons_append, List.cons.injEq] at h
    have h0 : RouterAccept.byte (a :: l) 0 = a.val := rfl
    have := hopt.2.2; rw [h0, h.1] at this; omega

/-- Uniqueness of `last` in `RouterAccept.Options (some w) false` for options
areas of length at most 40 when `w.me` fixes length 4. -/
theorem options_last_unique {w : RouterAccept.Writer} (hme4 : ∀ me, w.me me → me.length = 4)
    {dest opts last1 after1 : RouterAccept.Octets}
    (ho1 : RouterAccept.Options (some w) false dest opts last1 after1) :
    opts.length ≤ 40 → ∀ {last2 after2}, RouterAccept.Options (some w) false dest opts last2 after2 →
      last1 = last2 := by
  induction ho1 with
  | none =>
    intro _ _ _ ho2
    generalize heq : ([] : RouterAccept.Octets) = opts' at ho2
    cases ho2 with
    | none => rfl
    | ended => cases heq
    | blank => cases heq
    | dropped _ hnc => cases hnc.1
    | wrote opt => have hlen := congrArg List.length heq; simp only [List.length_nil, List.length_append] at hlen; have := opt.1; omega
    | route opt => have hlen := congrArg List.length heq; simp only [List.length_nil, List.length_append] at hlen; have := opt.1; omega
  | ended _ rest =>
    intro _ _ _ ho2
    generalize heq : (0#u8 :: rest) = opts' at ho2
    cases ho2 with
    | none => cases heq
    | ended => rfl
    | blank => simp only [List.cons.injEq] at heq; exact absurd (congrArg UScalar.val heq.1) (by decide)
    | dropped _ hnc => cases hnc.1
    | wrote opt => exact False.elim (isOption_ne_cons_lt2 opt (by decide) heq.symm)
    | route opt => exact False.elim (isOption_ne_cons_lt2 opt (by decide) heq.symm)
  | @blank _ _ rest _ _ ih =>
    intro h40 _ _ ho2
    generalize heq : (1#u8 :: rest) = opts' at ho2
    cases ho2 with
    | none => cases heq
    | ended => simp only [List.cons.injEq] at heq; exact absurd (congrArg UScalar.val heq.1) (by decide)
    | blank h2 =>
      have hreq := (List.cons.inj heq).2; subst hreq
      exact ih (by simp at h40; omega) h2
    | dropped _ hnc => cases hnc.1
    | wrote opt => exact False.elim (isOption_ne_cons_lt2 opt (by decide) heq.symm)
    | route opt => exact False.elim (isOption_ne_cons_lt2 opt (by decide) heq.symm)
  | dropped _ hnc => cases hnc.1
  | @wrote _ _ o _ rest _ opt1 nrt1 _ _ _ ih =>
    intro h40 _ _ ho2
    generalize heq : (o ++ rest) = opts' at ho2
    cases ho2 with
    | none => have hlen := congrArg List.length heq; simp only [List.length_nil, List.length_append] at hlen; have := opt1.1; omega
    | ended => exact False.elim (isOption_ne_cons_lt2 opt1 (by decide) heq)
    | blank => exact False.elim (isOption_ne_cons_lt2 opt1 (by decide) heq)
    | dropped _ hnc => cases hnc.1
    | @wrote _ _ o2 _ rest2 _ opt2 _ _ _ more2 =>
      have hlen_eq : o.length = o2.length := by
        have h1 := byte_append_left o rest 1 (by have := opt1.1; omega)
        have h2 := byte_append_left o2 rest2 1 (by have := opt2.1; omega)
        rw [heq] at h1; have := opt1.2.1; have := opt2.2.1; omega
      obtain ⟨_, hreq⟩ := List.append_inj heq hlen_eq
      subst hreq; exact ih (by simp at h40; omega) more2
    | @route _ _ _ o2 _ rest2 _ opt2 rt2 _ _ =>
      exfalso; apply nrt1
      have h1 := byte_append_left o rest 0 (by have := opt1.1; omega)
      have h2 := byte_append_left o2 rest2 0 (by have := opt2.1; omega)
      rw [heq] at h1; unfold RouterAccept.IsRoute at rt2 ⊢; omega
  | @route _ _ _ o _ rest _ opt1 rt1 fol1 _ ih =>
    intro h40 _ _ ho2
    generalize heq : (o ++ rest) = opts' at ho2
    cases ho2 with
    | none => have hlen := congrArg List.length heq; simp only [List.length_nil, List.length_append] at hlen; have := opt1.1; omega
    | ended => exact False.elim (isOption_ne_cons_lt2 opt1 (by decide) heq)
    | blank => exact False.elim (isOption_ne_cons_lt2 opt1 (by decide) heq)
    | dropped _ hnc => cases hnc.1
    | @wrote _ _ o2 _ rest2 _ opt2 nrt2 _ _ _ =>
      exfalso; apply nrt2
      have h1 := byte_append_left o rest 0 (by have := opt1.1; omega)
      have h2 := byte_append_left o2 rest2 0 (by have := opt2.1; omega)
      rw [heq] at h1; unfold RouterAccept.IsRoute at rt1 ⊢; omega
    | @route _ _ _ o2 _ rest2 _ opt2 _ fol2 more2 =>
      have hlen_eq : o.length = o2.length := by
        have h1 := byte_append_left o rest 1 (by have := opt1.1; omega)
        have h2 := byte_append_left o2 rest2 1 (by have := opt2.1; omega)
        rw [heq] at h1; have := opt1.2.1; have := opt2.2.1; omega
      obtain ⟨hoeq, hreq⟩ := List.append_inj heq hlen_eq
      subst hoeq hreq
      have hnext_eq := follows_last_unique hme4 fol1 fol2 rfl (by simp at h40; omega) rfl rfl
      subst hnext_eq; exact ih (by simp at h40; omega) more2

end RouterProofs.Contained.Packets
