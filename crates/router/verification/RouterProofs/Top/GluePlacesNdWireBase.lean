import RouterProofs.Work.Message.NdpWork
import LinkWork.Loops.OptionScan
import LinkLayer.Lemmas.Receive.Feed
import FictionetLayerLinkCounted.ndwire_envelope_loop
import FictionetLayerLinkCounted.ndwire_read_as_loop
import FictionetLayerLinkCounted.ndwire_writable
import FictionetLayerLinkCounted.ndwire_option_octets
import FictionetLayerLinkCounted.ndwire_sent_envelope
import FictionetLayerLinkCounted.ndwire_be128_loop
import FictionetLayerLinkCounted.ndwire_HOP_BY_HOP
import FictionetLayerLinkCounted.ndwire_DESTINATION
import FictionetProtoLinkCounted.ndp_Message_receiving
import FictionetProtoLinkCounted.ndp_Message_Insts_Fictionet_codecParseParseEventError_end
import FictionetProtoLinkCounted.ndp_Message_Insts_Fictionet_codecParseParseEventError_next
import FictionetProtoLinkCounted.ndp_fixed_Neighbor_pz_write
import FictionetProtoLinkCounted.ndp_fixed_Neighbor_Insts_Fictionet_pzIntoBytesArrayU824_write_to_prefix

/-! # Linear wire parsing and Neighbor Advertisement encoding bounds for `ndwire`

Proves linear step bounds for `ndwire::envelope` (`≤ 6 + 2 * p.length` on `none`,
`≤ 40 + 2 * p.length` overall), `ndwire::read` (`≤ 850 + 32 * p.length`), and
`ndwire::writable` on `NeighborAdvertisement` (`≤ 2400`). -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Linear `ndwire::envelope` bound -/

theorem places_ndwire_be128_work (b : Slice U8) (at_ : Usize) :
    Bounded (fictionet_layer_link.Counted.ndwire.be128 b at_) 17 := by
  have hloop : ∀ (v : U128) (i : Usize),
      Bounded (fictionet_layer_link.Counted.ndwire.be128_loop b at_ v i) (16 - i.val) := by
    intro v i
    generalize hk : 16 - i.val = k
    induction k using Nat.strong_induction_on generalizing v i with
    | _ k ih =>
      subst hk
      rw [fictionet_layer_link.Counted.ndwire.be128_loop]
      bound_ite
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i 16#usize (by scalar_tac)
        have hrem : 16 - i.val = 1 + (16 - nxt.val) := by scalar_tac
        rw [hrem]
        apply Bounded.bind_tick
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro _ _
        apply Bounded.bind_lift; intro v1 _
        apply Bounded.bind_lift; intro i5 hi5
        rw [hnxt] at hi5; obtain rfl := Library.ok_inj hi5
        exact ih _ (by scalar_tac) v1 nxt rfl
      · exact Bounded.pure_le _ _
  unfold fictionet_layer_link.Counted.ndwire.be128
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (hloop 0#u128 0#usize).mono (by decide)

private theorem places_ndwire_skip_linear (p : Slice U8) (lim : Usize) (next : U8) (at_ : Usize)
    (n' : U8) (a' : Usize) (c : Nat)
    (hrun : (fictionet_layer_link.Counted.ndwire.skip p lim next at_).run = ok ((n', a'), c)) :
    (n' = ndwire.NO_NEXT ∧ a' = at_ ∧ c ≤ 1 + (lim.val - at_.val)) ∨
    (at_.val + 8 ≤ a'.val ∧ a'.val ≤ lim.val ∧ c ≤ a'.val - at_.val) := by
  unfold fictionet_layer_link.Counted.ndwire.skip at hrun
  obtain ⟨_, c0, c1, h0, hrun, hc01⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  split at hrun
  · obtain ⟨heq, hc1⟩ := _root_.Counted.run_pure_value_ok hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact Or.inl ⟨rfl, rfl, by omega⟩
  · obtain ⟨rem, cl1, c2, hl1, hrun, hc12⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hcl1 : cl1 = 0 := by have := (Bounded.lift _).run_le hl1; omega
    obtain ⟨hat_le, hrem⟩ := Library.sub_ok_val (_root_.Counted.run_lift_ok hl1)
    split at hrun
    · obtain ⟨heq, hc2⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · rename_i hge8
      obtain ⟨_, cl2, c3, hl2, hrun, hc23⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl2 : cl2 = 0 := by have := (Bounded.lift _).run_le hl2; omega
      obtain ⟨_, cl3, c4, hl3, hrun, hc34⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl3 : cl3 = 0 := by have := (Bounded.lift _).run_le hl3; omega
      obtain ⟨i3, cl4, c5, hl4, hrun, hc45⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl4 : cl4 = 0 := by have := (Bounded.lift _).run_le hl4; omega
      obtain ⟨i4, cl5, c6, hl5, hrun, hc56⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl5 : cl5 = 0 := by have := (Bounded.lift _).run_le hl5; omega
      have hi4 : 1 ≤ i4.val := by
        have := Library.add_val (_root_.Counted.run_lift_ok hl5)
        have h1 : (1#usize).val = 1 := by decide
        omega
      obtain ⟨len, cl6, c7, hl6, hrun, hc67⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl6 : cl6 = 0 := by have := (Bounded.lift _).run_le hl6; omega
      have hlen : len.val = 8 * i4.val := by
        have hm := Library.mul_val (_root_.Counted.run_lift_ok hl6)
        have h8 : (8#usize).val = 8 := by decide
        rw [h8] at hm; exact hm
      split at hrun
      · obtain ⟨heq, hc7⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inl ⟨rfl, rfl, by omega⟩
      · rename_i hle_rem
        have hlen_le : len.val ≤ lim.val - at_.val := by scalar_tac
        split at hrun
        · obtain ⟨_, cl7, c8, hl7, hrun, hc78⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcl7 : cl7 = 0 := by have := (Bounded.lift _).run_le hl7; omega
          obtain ⟨_, cl8, c9, hl8, hrun, hc89⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcl8 : cl8 = 0 := by have := (Bounded.lift _).run_le hl8; omega
          split at hrun
          · obtain ⟨heq, hc9⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inl ⟨rfl, rfl, by omega⟩
          · obtain ⟨_, cl9, c10, hl9, hrun, hc910⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl9 : cl9 = 0 := by have := (Bounded.lift _).run_le hl9; omega
            obtain ⟨i8, cl10, c11, hl10, hrun, hc1011⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl10 : cl10 = 0 := by have := (Bounded.lift _).run_le hl10; omega
            have hi8 := Library.add_val (_root_.Counted.run_lift_ok hl10)
            obtain ⟨heq, hc11⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inr ⟨by omega, by omega, by omega⟩
        · obtain ⟨i5, cl7, c8, hl7, hrun, hc78⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcl7 : cl7 = 0 := by have := (Bounded.lift _).run_le hl7; omega
          have hi5 := Library.add_val (_root_.Counted.run_lift_ok hl7)
          have h2 : (2#usize).val = 2 := by decide
          obtain ⟨i6, cl8, c9, hl8, hrun, hc89⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcl8 : cl8 = 0 := by have := (Bounded.lift _).run_le hl8; omega
          have hi6 := Library.add_val (_root_.Counted.run_lift_ok hl8)
          obtain ⟨b, cop, c10, hop, hrun, hc910⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcop : cop ≤ 1 + (i6.val - i5.val) :=
            (fictionet_layer_link.Counted.ndwire.options_skip_work p i5 i6).run_le hop
          split at hrun
          · obtain ⟨_, cl9, c11, hl9, hrun, hc1011⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl9 : cl9 = 0 := by have := (Bounded.lift _).run_le hl9; omega
            obtain ⟨heq, hc11⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inr ⟨by omega, by omega, by omega⟩
          · obtain ⟨heq, hc10⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inl ⟨rfl, rfl, by omega⟩

private theorem places_ndwire_envelope_loop_linear (p : Slice U8) (next : U8) (lim at_ : Usize)
    (res : U8 × Usize) (c : Nat)
    (hrun : (fictionet_layer_link.Counted.ndwire.envelope_loop p next lim at_).run = ok (res, c)) :
    c ≤ 4 + 2 * (lim.val - at_.val) := by
  generalize hk : (if next = ndwire.NO_NEXT then 0 else lim.val - at_.val + 1) = k
  induction k using Nat.strong_induction_on generalizing next at_ res c with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_link.Counted.ndwire.envelope_loop.eq_def] at hrun
    obtain ⟨b, c0, c1, h0, hrun, hc01⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hc0 : c0 ≤ 1 := by
      have hb : Bounded (fictionet_layer_link.Counted.ndwire.passed next) 1 := by
        unfold fictionet_layer_link.Counted.ndwire.passed; bound_done
      exact hb.run_le h0
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨_, hc1⟩ := _root_.Counted.run_pure_value_ok hrun
      omega
    | true =>
      simp only [↓reduceIte] at hrun
      have hne_no : next ≠ ndwire.NO_NEXT := by
        intro heq; subst heq
        have hn := (fictionet_layer_link.Counted.ndwire.passed.erase ndwire.NO_NEXT true).mpr ⟨c0, h0⟩
        unfold ndwire.passed ndwire.NO_NEXT ndwire.HOP_BY_HOP ndwire.DESTINATION ndwire.ROUTING at hn
        simp at hn
      obtain ⟨_, ct, c2, ht, hrun, hc12⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hct : ct ≤ 1 := Bounded.tick.run_le ht
      obtain ⟨⟨n', a'⟩, cs, c3, hs, hrun3, hc23⟩ := _root_.Counted.run_bind_inv_explicit hrun
      dsimp only at hrun3
      rcases places_ndwire_skip_linear p lim next at_ n' a' cs hs with
        ⟨rfl, rfl, hcs⟩ | ⟨hadv, hle, hcs⟩
      · have hrec : c3 ≤ 1 := by
          rw [fictionet_layer_link.Counted.ndwire.envelope_loop.eq_def] at hrun3
          obtain ⟨b2, c4, c5, h4, hrun4, hc45⟩ := _root_.Counted.run_bind_inv_explicit hrun3
          have hc4 : c4 ≤ 1 := by
            have hb : Bounded (fictionet_layer_link.Counted.ndwire.passed ndwire.NO_NEXT) 1 := by
              unfold fictionet_layer_link.Counted.ndwire.passed; bound_done
            exact hb.run_le h4
          have hb2 : b2 = false := by
            have hn := (fictionet_layer_link.Counted.ndwire.passed.erase ndwire.NO_NEXT b2).mpr ⟨c4, h4⟩
            unfold ndwire.passed ndwire.NO_NEXT ndwire.HOP_BY_HOP ndwire.DESTINATION ndwire.ROUTING at hn
            simp at hn; exact hn
          subst hb2
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun4
          obtain ⟨_, hc5⟩ := _root_.Counted.run_pure_value_ok hrun4; omega
        omega
      · have hlt : (if n' = ndwire.NO_NEXT then 0 else lim.val - a'.val + 1) <
            (if next = ndwire.NO_NEXT then 0 else lim.val - at_.val + 1) := by
          simp only [hne_no, ↓reduceIte]; split <;> omega
        have hrec := ih _ hlt n' a' res c3 hrun3 rfl
        omega

/-- Linear step bound for `ndwire::envelope`, separating `none` (`≤ 6 + 2 * p.length`)
from `some _` (`≤ 40 + 2 * p.length`). -/
theorem places_ndwire_envelope_work (p : Slice U8) (o : Option ndwire.Envelope) (c : Nat)
    (hrun : (fictionet_layer_link.Counted.ndwire.envelope p).run = ok (o, c)) :
    c ≤ (match o with | none => 6 | some _ => 40) + 2 * p.length := by
  unfold fictionet_layer_link.Counted.ndwire.envelope at hrun
  obtain ⟨_, c0, c1, h0, hrun, hc01⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  dsimp only at hrun
  split at hrun
  · obtain ⟨rfl, hc1⟩ := _root_.Counted.run_pure_value_ok hrun; dsimp only; omega
  · obtain ⟨_, cl1, c2, hl1, hrun, hc12⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hcl1 : cl1 = 0 := by have := (Bounded.lift _).run_le hl1; omega
    split at hrun
    · obtain ⟨rfl, hc2⟩ := _root_.Counted.run_pure_value_ok hrun; dsimp only; omega
    · obtain ⟨_, cl2, c3, hl2, hrun, hc23⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl2 : cl2 = 0 := by have := (Bounded.lift _).run_le hl2; omega
      obtain ⟨_, cl3, c4, hl3, hrun, hc34⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hcl3 : cl3 = 0 := by have := (Bounded.lift _).run_le hl3; omega
      split at hrun
      · obtain ⟨rfl, hc4⟩ := _root_.Counted.run_pure_value_ok hrun; dsimp only; omega
      · obtain ⟨_, cl4, c5, hl4, hrun, hc45⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl4 : cl4 = 0 := by have := (Bounded.lift _).run_le hl4; omega
        obtain ⟨_, cl5, c6, hl5, hrun, hc56⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl5 : cl5 = 0 := by have := (Bounded.lift _).run_le hl5; omega
        obtain ⟨_, cl6, c7, hl6, hrun, hc67⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl6 : cl6 = 0 := by have := (Bounded.lift _).run_le hl6; omega
        obtain ⟨_, cl7, c8, hl7, hrun, hc78⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl7 : cl7 = 0 := by have := (Bounded.lift _).run_le hl7; omega
        obtain ⟨_, cl8, c9, hl8, hrun, hc89⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl8 : cl8 = 0 := by have := (Bounded.lift _).run_le hl8; omega
        obtain ⟨size, cl9, c10, hl9, hrun, hc910⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl9 : cl9 = 0 := by have := (Bounded.lift _).run_le hl9; omega
        obtain ⟨i9, cl10, c11, hl10, hrun, hc1011⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hcl10 : cl10 = 0 := by have := (Bounded.lift _).run_le hl10; omega
        have hi9 := Library.sub_val (_root_.Counted.run_lift_ok hl10)
        split at hrun
        · obtain ⟨rfl, hc11⟩ := _root_.Counted.run_pure_value_ok hrun; dsimp only; omega
        · rename_i hge_sz
          obtain ⟨lim, cl11, c12, hl11, hrun, hc1112⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcl11 : cl11 = 0 := by have := (Bounded.lift _).run_le hl11; omega
          have hlim : lim.val ≤ p.length := by
            have ha := Library.add_val (_root_.Counted.run_lift_ok hl11)
            have hpl : (Slice.len p).val = p.length := Slice.len_val p
            have hsz : size.val ≤ i9.val := by scalar_tac
            omega
          obtain ⟨⟨n1, at1⟩, cloop, c13, hloop, hrun, hc1213⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hcloop := places_ndwire_envelope_loop_linear p _ lim ndwire.IPV6_HEADER (n1, at1) cloop hloop
          dsimp only at hrun
          split at hrun
          · obtain ⟨rfl, hc13⟩ := _root_.Counted.run_pure_value_ok hrun; dsimp only; omega
          · obtain ⟨_, cl12, c14, hl12, hrun, hc1314⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hcl12 : cl12 = 0 := by have := (Bounded.lift _).run_le hl12; omega
            split at hrun
            · obtain ⟨rfl, hc14⟩ := _root_.Counted.run_pure_value_ok hrun; dsimp only; omega
            · obtain ⟨_, cb1, c15, hb1, hrun, hc1415⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcb1 := (places_ndwire_be128_work p 8#usize).run_le hb1
              obtain ⟨_, cb2, c16, hb2, hrun, hc1516⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcb2 := (places_ndwire_be128_work p 24#usize).run_le hb2
              obtain ⟨_, cl13, c17, hl13, hrun, hc1617⟩ := _root_.Counted.run_bind_inv_explicit hrun
              have hcl13 : cl13 = 0 := by have := (Bounded.lift _).run_le hl13; omega
              obtain ⟨rfl, hc17⟩ := _root_.Counted.run_pure_value_ok hrun
              dsimp only; omega

/-! ## 2. Linear `ndwire::read` bound -/

private theorem ndp_run_option_keeps {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s u : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (stp : Option Usize)
    (h : fictionet_proto_link.ndp.Message.run_option inst s bytes = ok (stp, u)) :
    u.done = s.done ∧ u.ended = s.ended ∧ (stp = none → u = s) ∧ (∀ n, stp = some n → 0 < n.val) := by
  unfold fictionet_proto_link.ndp.Message.run_option at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨r, _, h⟩ := Library.bind_ok_inv h
    cases r with
    | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
    | Ok _ =>
      obtain ⟨r1, _, h⟩ := Library.bind_ok_inv h
      cases r1 with
      | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
      | Ok p =>
        rcases p with ⟨_, sz⟩
        simp only [Std.uncurry_apply_pair] at h
        split at h
        · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
        · rename_i hge8
          obtain ⟨o0, _, h⟩ := Library.bind_ok_inv h
          cases o0 with
          | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
          | some _ =>
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
            · obtain ⟨o3, _, h⟩ := Library.bind_ok_inv h
              cases o3 with
              | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
              | some _ =>
                obtain ⟨o4, _, h⟩ := Library.bind_ok_inv h
                cases o4 with
                | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
                | some _ =>
                  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                  obtain ⟨o5, _, h⟩ := Library.bind_ok_inv h
                  cases o5 with
                  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
                  | some _ =>
                    obtain ⟨o6, _, h⟩ := Library.bind_ok_inv h
                    cases o6 with
                    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
                    | some r2 =>
                      cases r2 with
                      | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
                      | Ok _ =>
                        obtain ⟨r3, _, h⟩ := Library.bind_ok_inv h
                        cases r3 with
                        | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
                        | Ok p2 =>
                          rcases p2 with ⟨_, del⟩
                          simp only [Std.uncurry_apply_pair] at h
                          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
                          simp only [Std.uncurry_apply_pair] at h
                          cases del with
                          | true =>
                            simp only [↓reduceIte] at h
                            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
                            exact ⟨rfl, rfl, (fun h => nomatch h), (fun n hn => by obtain rfl := Option.some.inj hn; scalar_tac)⟩
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at h
                            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
                            exact ⟨rfl, rfl, (fun h => nomatch h), (fun n hn => by obtain rfl := Option.some.inj hn; scalar_tac)⟩

private theorem ndp_fixed_whole_pos (bytes : Slice U8)
    (r : core.result.Result (Option fictionet_proto_link.ndp.Header) fictionet_proto_link.ndp.Error)
    (sz : Usize) (hok : fictionet_proto_link.ndp.fixed.whole bytes = ok (some (r, sz))) :
    0 < sz.val := by
  unfold fictionet_proto_link.ndp.fixed.whole at hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  split at hok
  · simp [ok.injEq] at hok
  · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    split at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; decide
      · simp [ok.injEq] at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hok
        rw [← hok.2]; unfold fictionet_proto_link.ndp.fixed.FIXED_MAX; decide
      · simp [ok.injEq] at hok
    · simp [ok.injEq] at hok

private theorem ndp_run_header_keeps {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s u : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (stp : Option Usize)
    (h : fictionet_proto_link.ndp.Message.run_header inst s bytes = ok (stp, u)) :
    u.done = s.done ∧ u.ended = s.ended ∧ (stp = none → u = s) ∧ (∀ n, stp = some n → 0 < n.val) := by
  unfold fictionet_proto_link.ndp.Message.run_header at h
  obtain ⟨o1, ho1, h⟩ := Library.bind_ok_inv h
  cases o1 with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
  | some p1 =>
    rcases p1 with ⟨r1, sz1⟩
    dsimp only at h
    cases r1 with
    | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
    | Ok o2 =>
      cases o2 with
      | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
      | some hdr =>
        obtain ⟨r2, _, h⟩ := Library.bind_ok_inv h
        cases r2 with
        | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
        | Ok _ =>
          simp only [Std.lift, Std.bind_ok] at h
          split at h
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
            · obtain ⟨o3, _, h⟩ := Library.bind_ok_inv h
              cases o3 with
              | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
              | some _ =>
                obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
                simp only [Std.uncurry_apply_pair] at h
                obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
                exact ⟨rfl, rfl, (fun h => nomatch h), (fun n hn => by
                  obtain rfl := Option.some.inj hn
                  exact ndp_fixed_whole_pos bytes (.Ok (some hdr)) _ ho1)⟩

private theorem ndp_run_loop_keeps {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (bytes : Slice U8) :
    ∀ s taken res,
      fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst s bytes taken = ok res →
      res.2.done = s.done ∧ res.2.ended = s.ended ∧ taken.val ≤ res.1.val ∧ (res.1 = taken → res.2 = s) := by
  apply fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop.fixpoint_induct
    (motive := fun f => ∀ s taken res, f s taken = ok res →
      res.2.done = s.done ∧ res.2.ended = s.ended ∧ taken.val ≤ res.1.val ∧ (res.1 = taken → res.2 = s))
  · exact Loop.answers_admissible2 _
  · intro _ ih s taken res h
    obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain rfl := Library.ok_inj h; exact ⟨rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
      cases o with
      | none => obtain rfl := Library.ok_inj h; exact ⟨rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
      | some rest =>
        obtain ⟨⟨s1, stp⟩, hstp, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have hsp : s1.done = s.done ∧ s1.ended = s.ended ∧ (stp = none → s1 = s) ∧
            (∀ n, stp = some n → 0 < n.val) := by
          split at hstp
          · split at hstp
            · obtain ⟨⟨stp1, s2⟩, hro, heq⟩ := Library.bind_ok_inv hstp
              simp only [Std.uncurry_apply_pair] at heq
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj heq
              exact ndp_run_option_keeps inst s s2 rest stp1 hro
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hstp
              exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
          · obtain ⟨_, _, hstp⟩ := Library.bind_ok_inv hstp
            split at hstp
            · obtain ⟨⟨stp1, s2⟩, hrh, heq⟩ := Library.bind_ok_inv hstp
              simp only [Std.uncurry_apply_pair] at heq
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj heq
              exact ndp_run_header_keeps inst s s2 rest stp1 hrh
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hstp
              exact ⟨rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
        cases stp with
        | none =>
          obtain rfl := Library.ok_inj h
          exact ⟨hsp.1, hsp.2.1, Nat.le_refl _, fun _ => hsp.2.2.1 rfl⟩
        | some sz =>
          obtain ⟨t1, ht1, h⟩ := Library.bind_ok_inv h
          have hpos := hsp.2.2.2 sz rfl
          have ht1v := Library.add_val ht1
          obtain ⟨hd', he', hle, _⟩ := ih s1 t1 res h
          exact ⟨hd'.trans hsp.1, he'.trans hsp.2.1, by omega, fun heq => by rw [heq] at hle; omega⟩

theorem ndp_feed_step_inv (parser : fictionet_proto_link.ndp.Message ndwire.View)
    (input : fictionet_core.piece.Piece (Slice U8))
    (hinv : input.end.val ≤ input.bytes.length) (hlt : input.start.val < input.end.val)
    (hd : parser.done = false) (ho : parser.out = none) (he : parser.ended = false)
    (prog : Bool) (parser1 : fictionet_proto_link.ndp.Message ndwire.View)
    (input1 : fictionet_core.piece.Piece (Slice U8))
    (hfeed : fictionet_codec.parse.Feed.Blanket.feed
      (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
      parser input = ok (prog, parser1, input1)) :
    input.start.val < input1.start.val ∧ parser1.ended = false ∧
    (parser1.done = true → ∃ e, parser1.out = some (.Err e)) := by
  have hloop_inv : ∀ (s : fictionet_proto_link.ndp.Message ndwire.View)
      (inp : fictionet_core.piece.Piece (Slice U8)) (did going : Bool)
      (res : Bool × fictionet_proto_link.ndp.Message ndwire.View × fictionet_core.piece.Piece (Slice U8)),
      fictionet_codec.parse.Feed.Blanket.feed_loop
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise
          ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
        s inp did going = ok res →
      s.ended = false → (s.done = true → ∃ e, s.out = some (.Err e)) →
      (going = true → s.done = false ∧ s.out = none) →
      res.2.1.ended = false ∧ (res.2.1.done = true → ∃ e, res.2.1.out = some (.Err e)) := by
    apply fictionet_codec.parse.Feed.Blanket.feed_loop.fixpoint_induct
      (motive := fun f => ∀ (s : fictionet_proto_link.ndp.Message ndwire.View)
        (inp : fictionet_core.piece.Piece (Slice U8)) (did going : Bool)
        (res : Bool × fictionet_proto_link.ndp.Message ndwire.View × fictionet_core.piece.Piece (Slice U8)),
        f s inp did going = ok res →
        s.ended = false → (s.done = true → ∃ e, s.out = some (.Err e)) →
        (going = true → s.done = false ∧ s.out = none) →
        res.2.1.ended = false ∧ (res.2.1.done = true → ∃ e, res.2.1.out = some (.Err e)))
    · exact Loop.answers_admissible4 _
    · intro _ ih s inp did going res hr hse hsd hsg
      cases going with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        obtain rfl := Library.ok_inj hr; exact ⟨hse, hsd⟩
      | true =>
        simp only [↓reduceIte] at hr
        obtain ⟨hsd0, hso0⟩ := hsg rfl
        obtain ⟨ready, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨emp, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨⟨s1, inp1, did1⟩, hmid, hr⟩ := Library.bind_ok_inv hr
        simp only [Std.uncurry_apply_pair] at hr
        have hs1p : s1.done = false ∧ s1.ended = false := by
          cases emp with
          | true =>
            simp only [↓reduceIte] at hmid
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj hmid; exact ⟨hsd0, hse⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hmid
            obtain ⟨⟨_, s2⟩, hrun, hmid⟩ := Library.bind_ok_inv hmid
            simp only [Std.uncurry_apply_pair] at hmid
            obtain ⟨_, _, hmid⟩ := Library.bind_ok_inv hmid
            obtain ⟨_, _, hmid⟩ := Library.bind_ok_inv hmid
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj hmid
            have hk := ndp_run_loop_keeps ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView ready s 0#usize _ hrun
            exact ⟨hk.1.trans hsd0, hk.2.1.trans hse⟩
        obtain ⟨b1, hb1, hr⟩ := Library.bind_ok_inv hr
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hr
          exact ih s1 inp1 did1 false res hr hs1p.2 (fun h => by rw [hs1p.1] at h; cases h) (fun h => by cases h)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hr
          have hs1o : s1.out = none := by
            change fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full _ _ = ok false at hb1
            unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full at hb1
            rw [hs1p.1] at hb1; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq,
              core.option.Option.is_some] at hb1
            cases ho1 : s1.out <;> simp [ho1] at hb1 ⊢
          obtain ⟨⟨o, inp2⟩, _, hr⟩ := Library.bind_ok_inv hr
          simp only [Std.uncurry_apply_pair] at hr
          cases o with
          | none =>
            exact ih s1 inp2 did1 false res hr hs1p.2 (fun h => by rw [hs1p.1] at h; cases h) (fun h => by cases h)
          | some byte =>
            obtain ⟨s2, hs2, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨b2, hb2, hr⟩ := Library.bind_ok_inv hr
            have hmb := (LinkLayerReceive.mbyte_props ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView s1 s2 byte hs2).2.2.2 hs1p.1 hs1o
            have hs2e : s2.ended = false := hmb.2.trans hs1p.2
            have hs2d : s2.done = true → ∃ e, s2.out = some (.Err e) := by
              intro hdt; rcases hmb.1 with ⟨h, _⟩ | ⟨_, hex⟩
              · rw [h] at hdt; cases hdt
              · exact hex
            exact ih s2 inp2 true (!b2) res hr hs2e hs2d fun hnb2 => by
              have hb2f : b2 = false := by cases b2 <;> simp at hnb2 ⊢
              subst hb2f
              change fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full _ _ = ok false at hb2
              unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full at hb2
              split at hb2
              · simp at hb2
              · rename_i hnd2
                have hd2f : s2.done = false := by cases h' : s2.done <;> simp [h'] at hnd2 ⊢
                simp only [ok.injEq, core.option.Option.is_some] at hb2
                exact ⟨hd2f, by cases h' : s2.out <;> simp [h'] at hb2 ⊢⟩
  unfold fictionet_codec.parse.Feed.Blanket.feed at hfeed
  obtain ⟨bf, hbf, hfeed⟩ := Library.bind_ok_inv hfeed
  have hbff : bf = false := by
    change fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser = ok bf at hbf
    unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full at hbf
    simp [hd, ho, core.option.Option.is_some] at hbf; exact hbf
  subst hbff
  have hinv_res := hloop_inv parser input false true (prog, parser1, input1) hfeed he
    (fun h => by rw [hd] at h; cases h) (fun _ => ⟨hd, ho⟩)
  refine ⟨?_, hinv_res.1, hinv_res.2⟩
  -- Strictly advances `input.start`: on round 1, `ready` is nonempty, so either `taken > 0` or `take_byte` returns `some b`
  rw [fictionet_codec.parse.Feed.Blanket.feed_loop] at hfeed
  obtain ⟨ready, hready, hfeed⟩ := Library.bind_ok_inv hfeed
  obtain ⟨emp, hemp, hfeed⟩ := Library.bind_ok_inv hfeed
  have hempf : emp = false := by
    unfold fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref at hready
    obtain ⟨s0, hs0, hready⟩ := Library.bind_ok_inv hready
    change ok input.bytes = ok s0 at hs0; obtain rfl := Library.ok_inj hs0
    obtain ⟨o0, ho0, hready⟩ := Library.bind_ok_inv hready
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho0
    have hcond : input.start ≤ input.end ∧ input.end.val ≤ input.bytes.length := ⟨by scalar_tac, hinv⟩
    rw [ite_eq_left hcond] at ho0; obtain rfl := Library.ok_inj ho0
    have hready_len : 0 < ready.length := by
      obtain rfl := Library.ok_inj hready
      simp only [Slice.length, Slice.from_val, List.slice_length]
      have hbl : input.bytes.val.length = input.bytes.length := rfl
      omega
    simp only [core.slice.Slice.is_empty, ok.injEq] at hemp
    rw [← hemp]; simp only [decide_eq_false_iff_not]; omega
  subst hempf
  simp only [Bool.false_eq_true, ↓reduceIte] at hfeed
  obtain ⟨⟨s1, inp1, did1⟩, hmid, hfeed⟩ := Library.bind_ok_inv hfeed
  simp only [Std.uncurry_apply_pair] at hfeed
  obtain ⟨⟨taken, s2⟩, hrun, hmid⟩ := Library.bind_ok_inv hmid
  simp only [Std.uncurry_apply_pair] at hmid
  obtain ⟨inp2, hskip, hmid⟩ := Library.bind_ok_inv hmid
  obtain ⟨_, _, hmid⟩ := Library.bind_ok_inv hmid
  simp only [ok.injEq, Prod.mk.injEq] at hmid
  rw [← hmid.1, ← hmid.2.1] at hfeed
  obtain ⟨b1, hb1, hfeed⟩ := Library.bind_ok_inv hfeed
  by_cases htk0 : taken = 0#usize
  · have hs2eq : s2 = parser :=
      (ndp_run_loop_keeps ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView ready parser 0#usize (taken, s2) hrun).2.2.2 htk0
    subst hs2eq
    have hb1f : b1 = false := by
      unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.full at hb1
      simp [hd, ho, core.option.Option.is_some] at hb1; exact hb1
    subst hb1f
    simp only [Bool.false_eq_true, ↓reduceIte] at hfeed
    have hinp2eq : inp2 = input := by
      unfold fictionet_core.piece.Piece.skip fictionet_core.piece.Piece.len at hskip
      obtain ⟨_, _, hskip⟩ := Library.bind_ok_inv hskip
      simp only [Std.lift, Std.bind_ok, ok.injEq] at hskip
      rw [← hskip, htk0]
      cases input with | mk bs st en =>
        dsimp only
        congr 1; apply UScalar.eq_of_val_eq
        rw [Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val]
        have hst : st.val ≤ Usize.max := by scalar_tac
        have h0 : (0#usize).val = 0 := by decide
        rw [h0]; omega
    rw [hinp2eq] at hfeed
    obtain ⟨⟨o2, inp3⟩, htb, hfeed⟩ := Library.bind_ok_inv hfeed
    simp only [Std.uncurry_apply_pair] at hfeed
    have htb_some : ∃ b, o2 = some b ∧ inp3.start.val = input.start.val + 1 := by
      unfold fictionet_core.piece.Piece.take_byte fictionet_core.piece.Piece.is_empty at htb
      have hne : ¬ (input.start >= input.end) := by scalar_tac
      simp only [bind_ok, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at htb
      unfold fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref at htb
      simp only [bind_ok] at htb
      obtain ⟨og, hog, htb⟩ := Library.bind_ok_inv htb
      have hglt : input.start.val < input.bytes.val.length := by
        show input.start.val < input.bytes.length; omega
      have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
          input.bytes input.start = ok input.bytes.val[input.start.val]? := by
        simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
      rw [hget, List.getElem?_eq_getElem hglt] at hog
      obtain rfl := Library.ok_inj hog
      simp only [Std.lift, bind_ok] at htb
      cases hck : Usize.checked_add input.start 1#usize with
      | none =>
        have hca := Usize.checked_add_bv_spec input.start 1#usize
        rw [hck] at hca; scalar_tac
      | some st' =>
        rw [hck] at htb
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj htb
        have hca := Usize.checked_add_bv_spec input.start 1#usize
        rw [hck] at hca
        refine ⟨_, rfl, ?_⟩
        dsimp only
        have h1 : (1#usize).val = 1 := by decide
        have := hca.2.1; omega
    obtain ⟨b, rfl, hst3⟩ := htb_some
    obtain ⟨_, _, hfeed⟩ := Library.bind_ok_inv hfeed
    obtain ⟨_, _, hfeed⟩ := Library.bind_ok_inv hfeed
    have hstep := (Work.Message.feed_ndp_step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 _ inp3 true _ (prog, parser1, input1) hfeed).2.1
    dsimp only at hstep; omega
  · have hlt2 : input.start.val < inp2.start.val := by
      unfold fictionet_core.piece.Piece.skip fictionet_core.piece.Piece.len at hskip
      obtain ⟨len, hlen, hskip⟩ := Library.bind_ok_inv hskip
      simp only [Std.lift, Std.bind_ok, ok.injEq] at hskip; subst hskip
      have hlv : len.val = input.end.val - input.start.val := by
        obtain rfl := Library.ok_inj hlen; exact Library.usize_saturating_sub_val input.end input.start
      have htpos : taken.val ≠ 0 := fun hz => htk0 (UScalar.eq_of_val_eq hz)
      rw [Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, hlv]; scalar_tac
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hfeed
      have hstep := (Work.Message.feed_ndp_step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 s2 inp2 _ false (prog, parser1, input1) hfeed).2.1
      dsimp only at hstep; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfeed
      obtain ⟨⟨o2, inp3⟩, htb, hfeed⟩ := Library.bind_ok_inv hfeed
      simp only [Std.uncurry_apply_pair] at hfeed
      have hle3 : inp2.start.val ≤ inp3.start.val := by
        unfold fictionet_core.piece.Piece.take_byte at htb
        obtain ⟨emp2, _, htb⟩ := Library.bind_ok_inv htb
        cases emp2 with
        | true => simp only [↓reduceIte] at htb; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb; exact Nat.le_refl _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htb
          obtain ⟨_, _, htb⟩ := Library.bind_ok_inv htb
          obtain ⟨og, _, htb⟩ := Library.bind_ok_inv htb
          cases og with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb; exact Nat.le_refl _
          | some _ =>
            simp only [Std.lift, Std.bind_ok] at htb
            cases hck : Usize.checked_add inp2.start 1#usize with
            | none => rw [hck] at htb; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb; exact Nat.le_refl _
            | some st' =>
              rw [hck] at htb; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb
              have hca := Usize.checked_add_bv_spec inp2.start 1#usize
              rw [hck] at hca; dsimp only; have := hca.2.1; omega
      cases o2 with
      | none =>
        have hstep := (Work.Message.feed_ndp_step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 s2 inp3 _ false (prog, parser1, input1) hfeed).2.1
        dsimp only at hstep; omega
      | some _ =>
        obtain ⟨_, _, hfeed⟩ := Library.bind_ok_inv hfeed
        obtain ⟨_, _, hfeed⟩ := Library.bind_ok_inv hfeed
        have hstep := (Work.Message.feed_ndp_step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 _ inp3 true _ (prog, parser1, input1) hfeed).2.1
        dsimp only at hstep; omega

end RouterProofs.Top
