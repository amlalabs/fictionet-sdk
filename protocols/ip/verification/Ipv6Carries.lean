import Ipv6Upper
import Ipv6Walk

/-! # Whether an IPv6 packet carries an ICMPv6 error or a Redirect

RFC 4443 2.4 (e.1) and (e.2): "An ICMPv6 error message MUST NOT be
originated as a result of receiving ... An ICMPv6 error message ... An
ICMPv6 redirect message". `ipv6::carries_icmp6_error_or_redirect` decides
`rfc/ip`'s `carriesIcmp6ErrorOrRedirect` from the packet's octets: the
headers are skipped by their lengths (`ipv6::upper`, proved against
`quotedUpper`, which reads the chain as `chainUpperAt` does,
`quoted_chain`) over the octets to the end of the payload
(`ipv6::inspect_length`, `v6ErrorInspectLength`), and the ICMPv6 type is
the first octet of the upper-layer header. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Ipv6Carries

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The chain walk over the packet and over its octets from a position -/

theorem byteAt_drop (L : Bytes) (a k : Nat) : byteAt (L.drop a) k = byteAt L (a + k) := by
  simp [byteAt, List.getElem?_drop]

theorem be16_drop (L : Bytes) (a k : Nat) : be16 (L.drop a) k = be16 L (a + k) := by
  unfold be16 beNat
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, byteAt_drop, Nat.add_assoc, Nat.add_zero]

theorem if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split <;> [rfl; exact absurd h ‹_›]

theorem if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split <;> [exact absurd ‹_› h; rfl]

theorem dif_t {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by split <;> [rfl; exact absurd h ‹_›]

theorem dif_f {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by split <;> [exact absurd ‹_› h; rfl]

/-- `quotedUpper` over a packet from `pos` is `chainUpperAt` over its octets
from `pos`, given fuel for every octet. (The same lemma is proved in
`layers/ip/verification/IpLayerV6.lean`, `quotedUpper_eq_chainUpperAt`; it is
about the spec and this crate's `upper` alone.) -/
theorem quotedUpper_eq_chainUpperAt (b : Bytes) :
    ∀ (fuel nh pos : Nat), b.length - pos < fuel → pos ≤ b.length →
      quotedUpper fuel b nh pos = chainUpperAt nh pos (b.drop pos) := by
  intro fuel
  induction fuel with
  | zero => intro nh pos h; omega
  | succ f ih =>
    intro nh pos hfuel hle
    rw [quotedUpper, chainUpperAt.eq_def]
    have hdl : (b.drop pos).length = b.length - pos := List.length_drop
    have hb_drop : ∀ j, byteAt (b.drop pos) j = byteAt b (pos + j) := fun j => by
      simp [byteAt, List.getElem?_drop]
    have hbe16_drop : ∀ j, be16 (b.drop pos) j = be16 b (pos + j) := fun j => by
      simp only [Ipv6Walk.be16_eq, hb_drop, Nat.add_assoc]
    by_cases hstop : nh = 59 ∨ nh = 50
    · have hc1 : nh = nhNoNext ∨ nh = 50 := by rcases hstop with rfl | rfl <;> simp [nhNoNext]
      have hne1 : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51) := by rcases hstop with rfl | rfl <;> omega
      have hne44 : nh ≠ 44 := by rcases hstop with rfl | rfl <;> omega
      have hstop' : nh = 50 ∨ nh = 59 := hstop.symm
      simp [hc1, hne1, hne44, hstop']
    · push Not at hstop
      have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by unfold nhNoNext; omega
      by_cases hext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51
      · have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by
          unfold nhHopByHop nhRouting nhDestination nhFragment nhAuth; omega
        have hne44 : ¬ (nh = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
          intro h; unfold nhFragment at h; omega
        rw [if_t hext, if_f hnc1, if_t hc2]
        by_cases h2 : pos + 2 ≤ b.length
        · have hn2 : ¬ (b.drop pos).length < 2 := by rw [hdl]; omega
          rw [if_t h2, if_f hn2, if_f hne44]
          simp only [hb_drop]
          have hsz : extSize nh (byteAt b (pos + 1)) =
              if nh = 51 then 4 * (byteAt b (pos + 1) + 2) else 8 * (byteAt b (pos + 1) + 1) := by
            unfold extSize nhAuth
            rcases hext with rfl | rfl | rfl | rfl <;> (simp [nhFragment]; omega)
          rw [hsz]
          have h51eq : (nh = nhAuth) ↔ (nh = 51) := by unfold nhAuth; rfl
          set nsz : Nat := if nh = 51 then 4 * (byteAt b (pos + 1) + 2) else 8 * (byteAt b (pos + 1) + 1)
          have hnsz_pos : 0 < nsz := by dsimp only [nsz]; split_ifs <;> omega
          by_cases hbad : nh = 51 ∧ (nsz < 12 ∨ nsz % 8 ≠ 0)
          · have hbad' : nh = nhAuth ∧ (nsz < 12 ∨ nsz % 8 ≠ 0) := ⟨h51eq.mpr hbad.1, hbad.2⟩
            rw [if_t hbad, if_t hbad']
          · have hnbad' : ¬ (nh = nhAuth ∧ (nsz < 12 ∨ nsz % 8 ≠ 0)) := fun h => hbad ⟨h51eq.mp h.1, h.2⟩
            rw [if_f hnbad']; rw [if_f hbad]
            by_cases hfit : pos + nsz ≤ b.length
            · have hfit' : nsz ≤ (b.drop pos).length := by rw [hdl]; omega
              rw [if_t hfit, dif_t hfit', List.drop_drop, Nat.add_zero]
              exact ih (byteAt b pos) (pos + nsz) (by omega) hfit
            · have hnfit' : ¬ nsz ≤ (b.drop pos).length := by rw [hdl]; omega
              rw [if_f hfit, dif_f hnfit']
        · have hlt2 : (b.drop pos).length < 2 := by rw [hdl]; omega
          rw [if_f h2, if_t hlt2]
      · by_cases h44 : nh = 44
        · subst h44
          have hc2 : (44 : Nat) = nhHopByHop ∨ 44 = nhRouting ∨ 44 = nhDestination ∨ 44 = nhFragment ∨ 44 = nhAuth :=
            Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          have hsz44 : extSize 44 (byteAt b (pos + 1)) = 8 := rfl
          have hne_ah : ¬ ((44 : Nat) = nhAuth ∧ (8 < 12 ∨ 8 % 8 ≠ 0)) := by
            intro h; unfold nhAuth at h; omega
          rw [if_f hext, if_t rfl, if_f hnc1, if_t hc2]
          by_cases h8 : pos + 8 ≤ b.length ∧ be16 b (pos + 2) / 8 = 0
          · have hn2 : ¬ (b.drop pos).length < 2 := by rw [hdl]; omega
            have hle8 : 8 ≤ (b.drop pos).length := by rw [hdl]; omega
            have hnf : ¬ ((44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
              rw [hbe16_drop]; exact fun h => h.2 h8.2
            rw [if_t h8, if_f hn2, if_f hnf, hb_drop, hsz44, if_f hne_ah, dif_t hle8,
              hb_drop, Nat.add_zero, List.drop_drop]
            exact ih (byteAt b pos) (pos + 8) (by omega) h8.1
          · rw [if_f h8]
            by_cases hlt2 : (b.drop pos).length < 2
            · rw [if_t hlt2]
            · rw [if_f hlt2]
              by_cases hnz : be16 b (pos + 2) / 8 ≠ 0
              · have hf : (44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0 := by
                  rw [hbe16_drop]; exact ⟨rfl, hnz⟩
                rw [if_t hf]
              · have hnf : ¬ ((44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
                  rw [hbe16_drop]; exact fun h => hnz h.2
                have hlt8 : ¬ 8 ≤ (b.drop pos).length := by rw [hdl]; omega
                rw [if_f hnf, hb_drop, hsz44, if_f hne_ah, dif_f hlt8]
        · have hnc2 : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := by
            unfold nhHopByHop nhRouting nhDestination nhFragment nhAuth; omega
          have hns : ¬ (nh = 50 ∨ nh = 59) := by omega
          rw [if_f hext, if_f h44, if_f hns, if_f hnc1, if_f hnc2]

/-! ## How far the packet is read -/

theorem k_icmpv6 : ipv6.ICMPV6 = 58#u8 := by unfold ipv6.ICMPV6; rfl

/-- `inspect_length` is `v6ErrorInspectLength`, and within the packet. -/
theorem inspect_length_spec (p : Slice U8) (h40 : 40 ≤ p.length) :
    ipv6.inspect_length p ⦃ r =>
      r.val = v6ErrorInspectLength (wire p.val) ∧ r.val ≤ p.length ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.inspect_length
  step with Ipv6Walk.be16_spec p 4#usize (by scalar_tac) as ⟨i, hi⟩
  step as ⟨base, hbase⟩
  have bv : base.val = v6PayloadLength (wire p.val) := by
    rw [hbase, U16.cast_Usize_val_eq, hi]; rfl
  step with Ipv6Walk.payload_length_spec p base h40 bv as ⟨pl, hpl⟩
  step with Ipv6Walk.idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega)
    as ⟨i1, hi1⟩
  have nv : i1.val = v6NextHeader (wire p.val) := hi1
  rw [Ipv6Walk.k_hbh, Ipv6Walk.k_pmax]
  unfold v6ErrorInspectLength
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hb0, h0⟩, hp⟩ := hc
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = nhHopByHop := by rw [← nv, h0]; rfl
    have hvj : (v6ValidJumboField (wire p.val)).isNone := by
      rw [Option.isNone_iff_eq_none, Ipv6Walk.valid_none_iff _ pl0, ← hpl]; scalar_tac
    simp only [WP.spec_ok]
    rw [if_t ⟨pl0, nh0, hvj⟩, hB]
    simp [Slice.len, Slice.length]
  · rename_i hc
    have hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        (v6ValidJumboField (wire p.val)).isNone) := by
      rintro ⟨pl0, nh0, hvj⟩
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, pl0]; rfl),
        UScalar.eq_of_val_eq (by rw [nv, nh0]; rfl)⟩, ?_⟩
      have := (Ipv6Walk.valid_none_iff _ pl0).mp (Option.isNone_iff_eq_none.mp hvj)
      rw [← hpl] at this; scalar_tac
    rw [if_f hnot, Ipv6Walk.k_header]
    step as ⟨i3, hi3⟩
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      have : p.length < 40 + v6PacketPayloadLength (wire p.val) := by rw [← hpl]; scalar_tac
      have hl : (Slice.len p).val = (wire p.val).length := by simp [Slice.len]
      refine ⟨by rw [hl]; omega, by rw [hl, hB]⟩
    · rename_i hle
      step as ⟨r, hr⟩
      have : 40 + v6PacketPayloadLength (wire p.val) ≤ p.length := by rw [← hpl]; scalar_tac
      rw [hB]
      constructor
      · rw [hr, hpl]; omega
      · rw [hr]; omega

/-! ## Whether the packet carries an ICMPv6 error or a Redirect -/

/-- A chain read over no octets ends, if at all, where it starts. -/
theorem chainUpperAt_nil {nh pos x off : Nat} (h : chainUpperAt nh pos [] = some (x, off)) :
    off = pos := by
  rw [chainUpperAt] at h
  split_ifs at h <;> simp_all

/-- The octets `upper` walks are the packet's to the inspected length. -/
theorem wire_take_drop (l : List U8) (lim : Nat) :
    (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) (List.slice 0 lim l)).drop 40 =
      slice (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l) 40 (lim - 40) := by
  simp only [List.slice, List.drop_zero, Nat.sub_zero, slice, List.map_take, List.drop_take,
    List.map_drop]

/-- RFC 4443 2.4 (e.1) and (e.2), "An ICMPv6 error message MUST NOT be
originated as a result of receiving ... An ICMPv6 error message ... An
ICMPv6 redirect message": `ipv6::carries_icmp6_error_or_redirect` answers
true exactly for the packets that carry an ICMPv6 error message or a
Redirect as their upper layer (`carriesIcmp6ErrorOrRedirect`), the headers
skipped by their lengths within the inspected length. -/
theorem carries_icmp6_error_rfc (p : Slice U8) :
    ipv6.carries_icmp6_error_or_redirect p ⦃ r =>
      ∀ a : Ipv6Arrival, a.packet = (wire p.val) → (r = true ↔ carriesIcmp6ErrorOrRedirect a) ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  have hlimB : v6ErrorInspectLength (wire p.val) ≤ (wire p.val).length := by
    unfold v6ErrorInspectLength; split <;> omega
  unfold ipv6.carries_icmp6_error_or_redirect
  rw [Ipv6Walk.k_header]
  dsimp only
  split
  · rename_i hs
    have hs' : p.length < 40 := by scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨pk, lg, sa, ol⟩ ha
    simp only at ha
    subst ha
    unfold carriesIcmp6ErrorOrRedirect
    dsimp only
    rintro ⟨off, hcu, hlt, -, -⟩
    have hnil : slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40) = [] := by
      simp only [slice]
      rw [List.take_eq_nil_iff]
      left; omega
    rw [hnil] at hcu
    have := chainUpperAt_nil hcu
    omega
  · rename_i hge
    have h40 : 40 ≤ p.length := by scalar_tac
    step with inspect_length_spec p h40 as ⟨lim, hlim, hlimle⟩
    step as ⟨s, hs, hslen⟩
    step with Ipv6Walk.idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega)
      as ⟨nx, hnx⟩
    have hlim40 : 40 ≤ lim.val := by
      rw [hlim]; unfold v6ErrorInspectLength; split <;> omega
    have hsl : s.length = lim.val := by simpa using hslen
    have hq : quotedUpper (s.length + 1) (wire s.val) nx.val 40 =
        chainUpperAt (v6NextHeader (wire p.val)) 40
          (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := by
      have hws : (wire s.val).length = s.length := by simp [Slice.length]
      rw [quotedUpper_eq_chainUpperAt _ _ _ _ (by rw [hws]; omega) (by rw [hws, hsl]; omega), hs,
        wire_take_drop, ← hlim, hnx]
      rfl
    step with Ipv6Upper.ipv6_upper s nx 40#usize (s.length + 1) (by omega) as ⟨o, ho⟩
    rw [hq, ← hlim] at ho
    cases o with
    | none =>
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨pk, lg, sa, ol⟩ ha
      simp only at ha
      subst ha
      unfold carriesIcmp6ErrorOrRedirect
      dsimp only
      rintro ⟨off, hcu, -⟩
      simp only at ho
      rw [← hlim] at hcu
      rw [hcu] at ho
      cases ho
    | some pr =>
      obtain ⟨nh, at'⟩ := pr
      simp only at ho
      rw [k_icmpv6]
      show (if (nh != 58#u8) = true then ok false
        else if at' ≥ lim then ok false
        else do
          let kind ← p.index_usize at'
          ok (decide (kind < 128#u8) || decide (kind = 137#u8))) ⦃ r =>
        ∀ a : Ipv6Arrival, a.packet = (wire p.val) → (r = true ↔ carriesIcmp6ErrorOrRedirect a) ⦄
      have hsome : ∀ a : Ipv6Arrival, a.packet = (wire p.val) →
          (carriesIcmp6ErrorOrRedirect a ↔
            nh.val = 58 ∧ at'.val < lim.val ∧
              (byteAt (wire p.val) at'.val < 128 ∨ byteAt (wire p.val) at'.val = 137)) := by
        rintro ⟨pk, lg, sa, ol⟩ ha
        simp only at ha
        subst ha
        unfold carriesIcmp6ErrorOrRedirect
        dsimp only
        rw [← hlim]
        constructor
        · rintro ⟨off, hcu, hlt, -, hk⟩
          rw [← ho] at hcu
          simp only [Option.some.injEq, Prod.mk.injEq] at hcu
          obtain ⟨h1, h2⟩ := hcu
          refine ⟨h1, by omega, by rw [h2]; exact hk⟩
        · rintro ⟨h1, h2, hk⟩
          exact ⟨at'.val, by rw [← ho, h1]; rfl, h2, by omega, hk⟩
      split
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro a ha h
        have := ((hsome a ha).mp h).1
        apply (bne_iff_ne).mp hne
        exact UScalar.eq_of_val_eq (by rw [this]; rfl)
      · rename_i heq
        have h58 : nh.val = 58 := by
          have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq)
          rw [this]; rfl
        split
        · rename_i hge'
          simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          intro a ha h
          have := ((hsome a ha).mp h).2.1
          scalar_tac
        · rename_i hlt'
          have hat : at'.val < p.length := by scalar_tac
          step with Ipv6Walk.idx_spec p at' hat as ⟨kind, hkind⟩
          intro a ha
          rw [hsome a ha, hkind.symm]
          have : at'.val < lim.val := by scalar_tac
          simp only [Bool.or_eq_true, decide_eq_true_eq, h58, this, true_and]
          constructor
          · rintro (h | h)
            · left; scalar_tac
            · right; rw [h]; rfl
          · rintro (h | h)
            · left; scalar_tac
            · right; exact UScalar.eq_of_val_eq (by rw [h]; rfl)

end Ipv6Carries
