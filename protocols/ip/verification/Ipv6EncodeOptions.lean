import Ipv6EncodeOptionsWalk
import Ipv6EncodeOptionsLinux

/-! # The option checks of `ipv6::encode` against `rfc/ip`'s `walkOptions`

`ipv6::zeros`, `ipv6::jumbo_valid`, `ipv6::option_valid` and the loop of
`ipv6::options_valid` each have a `_spec` lemma. The spec side is
`walkOptions` over the octets of the options area, `OptsSendable` for
what the encoder may send, and `walkLinux` for what the receiver takes. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6EncodeOptions

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## zeros and jumbo_valid -/

theorem zeros_loop_spec (p : Slice U8) (tE : Usize) (hto : tE.val ≤ p.length) :
    ∀ (n : Nat) (at' : Usize), tE.val - at'.val ≤ n →
      ipv6.zeros_loop p tE at' ⦃ b =>
        (b = true ↔ ∀ k, at'.val ≤ k → k < tE.val → byteAt (wire p.val) k = 0) ⦄ := by
  have hmax := usize_max p
  intro n
  induction n with
  | zero =>
    intro at' hn
    rw [ipv6.zeros_loop]
    have hle : tE.val ≤ at'.val := by omega
    have hnl : ¬ at' < tE := by scalar_tac
    simp only [hnl, ↓reduceIte, WP.spec_ok]
    exact ⟨fun _ k h1 h2 => by omega, fun _ => trivial⟩
  | succ n ih =>
    intro at' hn
    rw [ipv6.zeros_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < tE.val := by scalar_tac
      step with idx_spec p at' (by omega) as ⟨kind, hk⟩
      split
      · rename_i hne
        have hz : kind ≠ 0#u8 := by simpa using hne
        have hb0 : byteAt (wire p.val) at'.val ≠ 0 := by
          rw [← hk]; intro e; apply hz; apply UScalar.eq_of_val_eq; rw [e]; rfl
        simp only [WP.spec_ok]
        exact ⟨fun h => absurd h (by decide), fun h => absurd (h at'.val le_rfl hlt') hb0⟩
      · rename_i heq
        have hz : kind = 0#u8 := UScalar.eq_of_val_eq (by simpa using heq)
        have h0 : byteAt (wire p.val) at'.val = 0 := by rw [← hk, hz]; rfl
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        constructor
        · intro h k h1 h2
          by_cases hk0 : k = at'.val
          · rw [hk0]; exact h0
          · exact (hb.mp h) k (by omega) h2
        · intro h
          exact hb.mpr (fun k h1 h2 => h k (by omega) h2)
    · rename_i hge
      have hle : tE.val ≤ at'.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ k h1 h2 => by omega, fun _ => trivial⟩

theorem zeros_spec (p : Slice U8) (a t : Usize) (ht : t.val ≤ p.length) :
    ipv6.zeros p a t ⦃ b => (b = true ↔ ∀ k, a.val ≤ k → k < t.val → byteAt (wire p.val) k = 0) ⦄ := by
  unfold ipv6.zeros
  exact zeros_loop_spec p t ht (t.val - a.val) a le_rfl

#print axioms zeros_spec

theorem imo2 (x : Usize) :
    core.num.Usize.is_multiple_of x 2#usize ⦃ b => (b = true ↔ x.val % 2 = 0) ⦄ := by
  unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of
  rw [WP.spec_ok]
  have h2 : (2#usize).val = 2 := rfl
  simp [h2]

theorem jumbo_valid_spec (p : Slice U8) (offset at' data : Usize) (sizes : ipv6.Sizes)
    (seen : ipv6.Seen) (hfit : at'.val + 2 + data.val ≤ p.length) :
    ipv6.jumbo_valid p offset at' data sizes seen ⦃ b => (b = true ↔
      (data.val = 4 ∧ sizes.field.val = 0 ∧ 65535 < be32 (wire p.val) (at'.val + 2) ∧
        be32 (wire p.val) (at'.val + 2) = sizes.payload.val ∧ seen.jumbo = false ∧
        offset.val % 4 = 2)) ⦄ := by
  unfold ipv6.jumbo_valid
  split
  · rename_i hne
    have hd : data.val ≠ 4 := fun e => (bne_iff_ne).mp hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [WP.spec_ok]
    simp [hd]
  · rename_i hd4'
    have hd4 : data.val = 4 := by simpa using hd4'
    split
    · rename_i hne2
      have hf : sizes.field.val ≠ 0 :=
        fun e => (bne_iff_ne).mp hne2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [WP.spec_ok]
      simp [hf]
    · rename_i hf'
      have hf0 : sizes.field.val = 0 := by simpa using hf'
      step as ⟨i, hi⟩
      step with be32_spec p i (by have := usize_max p; scalar_tac) as ⟨w, hw⟩
      step as ⟨value, hv⟩
      have hvv : value.val = w.val := by rw [hv, U32.cast_Usize_val_eq]
      rw [hi] at hw
      rw [Ipv6Walk.k_pmax]
      split
      · rename_i hle
        have hle' : value.val ≤ 65535 := by scalar_tac
        simp only [WP.spec_ok]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h
          have h5 := h.2.2.1
          omega
      · rename_i hgt
        have hgt' : 65535 < value.val := by scalar_tac
        split
        · rename_i hne3
          simp only [WP.spec_ok]
          constructor
          · intro h; exact absurd h (by decide)
          · intro h
            have := h.2.2.2.1
            have hne3' : value.val ≠ sizes.payload.val :=
              fun e => (bne_iff_ne).mp hne3 (UScalar.eq_of_val_eq e)
            omega
        · rename_i hpe
          have hpe' : value.val = sizes.payload.val := by
            have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hpe)
            exact (usize_eq_iff _ _).mp this
          split
          · rename_i hj
            have hjt : seen.jumbo = true := by simpa using hj
            simp only [WP.spec_ok]
            constructor
            · intro h; exact absurd h (by decide)
            · intro h
              have := h.2.2.2.2.1
              simp_all
          · rename_i hjf
            have hjf' : seen.jumbo = false := by simpa using hjf
            step as ⟨i2, hi2⟩
            have hi22 : (i2 = 2#usize) ↔ offset.val % 4 = 2 := by
              rw [usize_eq_iff, hi2]; rfl
            have hA : 65535 < be32 (wire p.val) (at'.val + 2) := by omega
            have hB : be32 (wire p.val) (at'.val + 2) = sizes.payload.val := by omega
            have hA' : 65535 < sizes.payload.val := by rw [← hB]; exact hA
            simp [hi22, hd4, hf0, hjf', hB, hA']

/-! ## option_valid -/

theorem option_valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (offset at' data : Usize) (hs : Nat)
    (hbh : Bool) (sizes : ipv6.Sizes) (seen : ipv6.Seen)
    (hoff : at'.val = offset.val + hs) (hfit : at'.val + 2 + data.val ≤ p.length)
    (hk : byteAt (wire p.val) at'.val ≠ 0)
    (hd : byteAt (wire p.val) (at'.val + 1) = data.val) :
    ipv6.option_valid inst p offset at' data hbh sizes seen ⦃ o =>
      (o.isSome = true ↔
        ((walkOptions cfg hbh hs sizes.field.val at'.val
            (seg (wire p.val) at'.val (at'.val + 2 + data.val))).stop = none ∧
          (walkOptions cfg hbh hs sizes.field.val at'.val
            (seg (wire p.val) at'.val (at'.val + 2 + data.val))).soft = [] ∧
          OptsSendable sizes.payload.val seen
            (walkOptions cfg hbh hs sizes.field.val at'.val
              (seg (wire p.val) at'.val (at'.val + 2 + data.val))).options)) ∧
      ∀ s, o = some s → s = seenAfter seen
        (walkOptions cfg hbh hs sizes.field.val at'.val
          (seg (wire p.val) at'.val (at'.val + 2 + data.val))).options ⦄ := by
  have hmax := usize_max p
  have hE : at'.val + 2 + data.val ≤ (wire p.val).length := by rw [wire_length]; omega
  have hmod : (at'.val - hs) % 2 = 0 ↔ offset.val % 2 = 0 := by
    rw [show at'.val - hs = offset.val by omega]
  have hmod4 : (at'.val - hs) % 4 = 2 ↔ offset.val % 4 = 2 := by
    rw [show at'.val - hs = offset.val by omega]
  rw [seg_two (wire p.val) at'.val (at'.val + 2 + data.val) hE (by omega)]
  have t0 := byteAt_get (wire p.val) at'.val (by omega)
  have l0 := byteAt_get (wire p.val) (at'.val + 1) (by omega)
  generalize hl2 : (wire p.val)[at'.val + 1]'(by omega) = len at l0 ⊢
  generalize ht : (wire p.val)[at'.val]'(by omega) = t at t0 ⊢
  have ht0 : t.toNat ≠ 0 := by rw [t0]; exact hk
  have hlv : len.toNat = data.val := by rw [l0, hd]
  unfold ipv6.option_valid
  step with idx_spec p at' (by omega) as ⟨kind, hkk⟩
  have hkt : kind.val = t.toNat := by rw [t0, hkk]
  clear ht hl2 t0 l0 hkk hk hd
  rw [Ipv6Walk.k_padn, Ipv6Walk.k_ra, Ipv6Walk.k_jumbo]
  split
  · -- Pad N
    rename_i e1
    have ht1 : t.toNat = 1 := by rw [← hkt, e1]; rfl
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with zeros_spec p i i1 (by scalar_tac) as ⟨b, hb⟩
    rw [hi1, hi] at hb
    have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
      rw [seg_length _ _ _ hE]; omega
    have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
      rw [hdl, hlv]
    have hz := zeros_seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val) hE
    obtain ⟨hst, hop, hso⟩ := cls_pad cfg hbh hs sizes.field.val at'.val t len _ ht1 hl
    have hso' := hso.trans hz
    split
    · rename_i hbt
      simp [hst, hop, hso'.mpr (hb.mp hbt), OptsSendable, seenAfter]
    · rename_i hbf
      simp only [WP.spec_ok]
      refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
      exact absurd (hb.mpr (hso'.mp h.2.1)) hbf
  split
  · -- Router Alert
    rename_i e5
    have ht5 : t.toNat = 5 := by rw [← hkt, e5]; rfl
    split
    · rename_i hbt
      have hbt' : hbh = true := by simpa using hbt
      split
      · rename_i hdn
        have hd2 : data.val ≠ 2 :=
          fun e => (bne_iff_ne).mp hdn (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
          rw [seg_length _ _ _ hE]; omega
        have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
          rw [hdl, hlv]
        obtain ⟨hcr1, _⟩ := cls_ra cfg hbh hs sizes.field.val at'.val t len _ ht5 hbt' hl
        simp only [WP.spec_ok]
        refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
        exact absurd (hcr1.mp h.1) (by omega)
      · rename_i hdn2
        have hd2 : data.val = 2 := by simpa using hdn2
        have hl2' : len.toNat = 2 := by omega
        split
        · rename_i ha
          have ha' : seen.alert = true := by simpa using ha
          have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
            rw [seg_length _ _ _ hE]; omega
          have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
            rw [hdl, hlv]
          obtain ⟨hcr1, hcr2⟩ := cls_ra cfg hbh hs sizes.field.val at'.val t len _ ht5 hbt' hl
          have hop5 := (hcr2 (hcr1.mpr hl2')).1
          simp only [WP.spec_ok]
          refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
          have hO := h.2.2
          rw [hop5] at hO
          simp [OptsSendable, ha'] at hO
        · rename_i ha
          have ha' : seen.alert = false := by simpa using ha
          step with imo2 offset as ⟨b2, hb2⟩
          split
          · rename_i hb2t
            have hb2t' : offset.val % 2 = 0 := hb2.mp (by simpa using hb2t)
            step as ⟨i3, hi3⟩
            step with be16_spec p i3 (by scalar_tac) as ⟨i4, hi4⟩
            have hi4v : i4.val = be16 (wire p.val) (at'.val + 2) := by rw [hi4, hi3]
            have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
              rw [seg_length _ _ _ hE]; omega
            have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
              rw [hdl, hlv]
            obtain ⟨hcr1, hcr2⟩ := cls_ra cfg hbh hs sizes.field.val at'.val t len _ ht5 hbt' hl
            have hst5 := hcr1.mpr hl2'
            obtain ⟨hop5, hsf5⟩ := hcr2 hst5
            have hbd : be16 (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) 0 =
                be16 (wire p.val) (at'.val + 2) :=
              be16_seg _ _ _ hE (by omega)
            have hx : (BitVec.ofNat 16 (be16 (seg (wire p.val) (at'.val + 2)
                (at'.val + 2 + data.val)) 0)).toNat = i4.val := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be16_lt _ _), hbd, hi4v]
            have hr : (i4 = ipv6.ALERT_RSVP) ↔
                (BitVec.ofNat 16 (be16 (seg (wire p.val) (at'.val + 2)
                  (at'.val + 2 + data.val)) 0)).toNat = 1 := by
              rw [hx, u16_eq_iff, k_rsvp]; rfl
            rw [hst5, hop5]
            refine ⟨by simp [hsf5, hmod, hb2t', ha', OptsSendable], fun s hs' => ?_⟩
            simp only [Option.some.injEq] at hs'
            rw [← hs']
            simp [seenAfter, hr]
          · rename_i hb2f
            have hb2f' : ¬ offset.val % 2 = 0 := fun h => hb2f (hb2.mpr h)
            have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
              rw [seg_length _ _ _ hE]; omega
            have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
              rw [hdl, hlv]
            obtain ⟨hcr1, hcr2⟩ := cls_ra cfg hbh hs sizes.field.val at'.val t len _ ht5 hbt' hl
            have hsf5 := (hcr2 (hcr1.mpr hl2')).2
            simp only [WP.spec_ok]
            refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
            exact absurd (hmod.mp (hsf5.mp h.2.1)) hb2f'
    · rename_i hbf
      have hbf' : hbh = false := by simpa using hbf
      have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
        rw [seg_length _ _ _ hE]; omega
      have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
        rw [hdl, hlv]
      obtain ⟨hco1, hco2⟩ := cls_other cfg hbh hs sizes.field.val at'.val t len _ ht0 (by omega)
        (by simp [ht5, hbf']) (by omega) hl
      simp only [WP.spec_ok]
      refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
      obtain ⟨hop, _⟩ := hco2 h.1
      have hO := h.2.2
      rw [hop] at hO
      simp [OptsSendable, ht5] at hO
  split
  · -- Jumbo
    rename_i e194
    have ht194 : t.toNat = 194 := by rw [← hkt, e194]; rfl
    split
    · rename_i hbt
      have hbt' : hbh = true := by simpa using hbt
      have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
        rw [seg_length _ _ _ hE]; omega
      have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
        rw [hdl, hlv]
      obtain ⟨hcj1, _⟩ := cls_194 cfg hbh hs sizes.field.val at'.val t len _ ht194 hl
      have hcj := hcj1 hbt'
      apply WP.spec_bind (jumbo_valid_spec p offset at' data sizes seen hfit)
      intro bj hbj
      split
      · rename_i hbjt
        obtain ⟨hd4, hB, hC, hD, hE', hF⟩ := hbj.mp hbjt
        have hbe : be32 (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) 0 =
            be32 (wire p.val) (at'.val + 2) :=
          Ipv6Walk.be32_seg _ _ _ hE (by omega)
        obtain ⟨hcj3, hcj4⟩ := hcj
        rw [hbe] at hcj3 hcj4
        have hst := hcj3.mpr ⟨by omega, hB, hC⟩
        obtain ⟨hopj, hsfj⟩ := hcj4 hst
        have hxj : (BitVec.ofNat 32 (be32 (wire p.val) (at'.val + 2))).toNat =
            be32 (wire p.val) (at'.val + 2) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt _ _)]
        have hsend : OptsSendable sizes.payload.val seen
            [Ipv6Option.jumboPayload (BitVec.ofNat 32 (be32 (wire p.val) (at'.val + 2)))] := by
          show seen.jumbo = false ∧
            (BitVec.ofNat 32 (be32 (wire p.val) (at'.val + 2))).toNat = sizes.payload.val ∧ True
          exact ⟨hE', by rw [hxj, hD], trivial⟩
        simp only [WP.spec_ok]
        rw [hst, hopj]
        refine ⟨by simp [hsfj, hmod4, hF, hsend], fun s hs' => ?_⟩
        simp only [Option.some.injEq] at hs'
        rw [← hs']
        simp [seenAfter]
      · rename_i hbjf
        simp only [WP.spec_ok]
        refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
        obtain ⟨hcj3, hcj4⟩ := hcj
        obtain ⟨hlen, hB'', hC''⟩ := hcj3.mp h.1
        have hbe : be32 (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) 0 =
            be32 (wire p.val) (at'.val + 2) :=
          Ipv6Walk.be32_seg _ _ _ hE (by omega)
        rw [hbe] at hC'' hcj4
        obtain ⟨hopj, hsfj⟩ := hcj4 h.1
        have hO := h.2.2
        rw [hopj] at hO
        have hxj : (BitVec.ofNat 32 (be32 (wire p.val) (at'.val + 2))).toNat =
            be32 (wire p.val) (at'.val + 2) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt _ _)]
        simp only [OptsSendable, and_true, hxj] at hO
        exact absurd (hbj.mpr ⟨by omega, hB'', hC'', hO.2, hO.1, hmod4.mp (hsfj.mp h.2.1)⟩) hbjf
    · rename_i hbf
      have hbf' : hbh = false := by simpa using hbf
      have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
        rw [seg_length _ _ _ hE]; omega
      have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
        rw [hdl, hlv]
      obtain ⟨_, hcj2⟩ := cls_194 cfg hbh hs sizes.field.val at'.val t len _ ht194 hl
      have hst := hcj2 hbf'
      simp only [WP.spec_ok]
      refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
      rw [hst] at h
      simp at h
  · -- other
    rename_i n1 n5 n194
    have ht1 : t.toNat ≠ 1 := fun h => n1 (UScalar.eq_of_val_eq ((hkt.trans h).trans rfl))
    have ht5' : t.toNat ≠ 5 := fun h => n5 (UScalar.eq_of_val_eq ((hkt.trans h).trans rfl))
    have ht194' : t.toNat ≠ 194 := fun h => n194 (UScalar.eq_of_val_eq ((hkt.trans h).trans rfl))
    rw [hrep.1 kind, bind_ok]
    step as ⟨a, ha, _⟩
    have hav : a.val = optionAction kind.val := by
      rw [ha, Nat.shiftRight_eq_div_pow]; rfl
    have hiff : (cfg.recognizesOption kind.val || decide (a = 0#u8)) = true ↔
        (cfg.recognizesOption t.toNat = true ∨ optionAction t.toNat = 0) := by
      rw [Bool.or_eq_true, decide_eq_true_eq, u8_eq_iff, hav, hkt]
      rfl
    have hdl : (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length = data.val := by
      rw [seg_length _ _ _ hE]; omega
    have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
      rw [hdl, hlv]
    obtain ⟨hco1, hco2⟩ := cls_other cfg hbh hs sizes.field.val at'.val t len _ ht0 ht1
      (fun h => ht5' h.1) ht194' hl
    split
    · rename_i hor
      have hor' := hiff.mp (by simpa using hor)
      obtain ⟨hop, hsoft⟩ := hco2 (hco1.mpr hor')
      simp only [WP.spec_ok]
      rw [hco1.mpr hor', hop, hsoft]
      simp [OptsSendable, ht5', seenAfter]
    · rename_i hnor
      simp only [WP.spec_ok]
      refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun s hs' => by simp at hs'⟩
      exact absurd (hiff.mpr (hco1.mp h.1)) hnor

/-! ## The loop over the options -/

theorem options_valid_loop_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (start e : Usize) (hbh : Bool)
    (sizes : ipv6.Sizes) (most : Usize) (he : e.val ≤ p.length) :
    ∀ (n : Nat) (at' : Usize) (sn : ipv6.Seen) (count padding : Usize), e.val - at'.val ≤ n →
      start.val ≤ at'.val → count.val ≤ at'.val → padding.val ≤ paddingMax →
      ipv6.options_valid_loop inst p start e hbh sizes most sn at' count padding ⦃ o =>
        (o.isSome = true ↔
          ((walkOptions cfg hbh start.val sizes.field.val at'.val
              (seg (wire p.val) at'.val e.val)).stop = none ∧
            (walkOptions cfg hbh start.val sizes.field.val at'.val
              (seg (wire p.val) at'.val e.val)).soft = [] ∧
            OptsSendable sizes.payload.val sn
              (walkOptions cfg hbh start.val sizes.field.val at'.val
                (seg (wire p.val) at'.val e.val)).options ∧
            walkLinux cfg hbh sizes.field.val most.val at'.val count.val padding.val
              (seg (wire p.val) at'.val e.val) = .pass)) ∧
        ∀ s, o = some s → s = seenAfter sn
          (walkOptions cfg hbh start.val sizes.field.val at'.val
            (seg (wire p.val) at'.val e.val)).options ⦄ := by
  have hmax := usize_max p
  have pm : paddingMax = 7 := rfl
  intro n
  induction n with
  | zero =>
    intro at' sn count padding hn hsa hc hp
    rw [ipv6.options_valid_loop]
    have hle : e.val ≤ at'.val := by omega
    have hge : ¬ at' < e := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [seg_nil (wire p.val) at'.val e.val hle]
    simp [wo_nil, walkLinux_nil, OptsSendable, seenAfter]
  | succ n ih =>
    intro at' sn count padding hn hsa hc hp
    rw [ipv6.options_valid_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < e.val := by scalar_tac
      have hlw : at'.val < (wire p.val).length := by rw [wire_length]; omega
      have hE : e.val ≤ (wire p.val).length := by rw [wire_length]; omega
      step with idx_spec p at' (by omega) as ⟨i, hi⟩
      split
      · -- Pad1: the run of padding grows by one octet, and the loop goes on past it
        rename_i hi0
        have ht0 : byteAt (wire p.val) at'.val = 0 := by rw [← hi, hi0]; rfl
        have hw0 : ((wire p.val)[at'.val]'hlw).toNat = 0 := by
          rw [byteAt_get (wire p.val) at'.val hlw]; exact ht0
        step as ⟨padding1, hpad1⟩
        rw [k_padmax]
        split
        · rename_i hbig
          have hbig' : padding.val + 1 > paddingMax := by rw [pm]; scalar_tac
          rw [seg_cons (wire p.val) at'.val e.val hE hlt',
            wo_pad1 cfg hbh start.val sizes.field.val at'.val _ _ hw0,
            wl_pad1 cfg hbh sizes.field.val most.val at'.val count.val padding.val _ _ hw0]
          simp only [WP.spec_ok, hbig', ↓reduceIte]
          simp
        · rename_i hsmall
          have hsmall' : ¬ padding.val + 1 > paddingMax := by rw [pm]; scalar_tac
          rw [seg_cons (wire p.val) at'.val e.val hE hlt',
            wo_pad1 cfg hbh start.val sizes.field.val at'.val _ _ hw0,
            wl_pad1 cfg hbh sizes.field.val most.val at'.val count.val padding.val _ _ hw0]
          simp only [hsmall', ↓reduceIte]
          step as ⟨at1, hat1⟩
          have key := ih at1 sn count padding1 (by omega) (by omega) (by omega) (by rw [pm]; scalar_tac)
          rw [hat1, hpad1] at key
          apply WP.spec_mono key
          intro o ho
          rw [send_pad1, seen_pad1]
          exact ho
      · -- an option other than Pad1
        rename_i hi0
        have hk0 : byteAt (wire p.val) at'.val ≠ 0 := by
          rw [← hi]; intro h; apply hi0; apply UScalar.eq_of_val_eq; rw [h]; rfl
        have hw0 : ((wire p.val)[at'.val]'hlw).toNat ≠ 0 := by
          rw [byteAt_get (wire p.val) at'.val hlw]; exact hk0
        step as ⟨i1, hi1⟩
        split
        · -- one octet left: the walk stops at its position
          rename_i hsh
          have hsh' : i1.val < 2 := by scalar_tac
          rw [seg_cons (wire p.val) at'.val e.val hE hlt',
            seg_nil (wire p.val) (at'.val + 1) e.val (by omega),
            wo_short cfg hbh start.val sizes.field.val at'.val _ hw0]
          simp only [WP.spec_ok]
          simp
        · rename_i hge2
          have hge2' : 2 ≤ i1.val := by scalar_tac
          step as ⟨i2, hi2⟩
          step with idx_spec p i2 (by omega) as ⟨lb, hlb⟩
          step as ⟨data, hdata⟩
          step as ⟨i4, hi4⟩
          rw [hi2] at hlb
          have hdb : byteAt (wire p.val) (at'.val + 1) = data.val := by
            rw [hdata, U8.cast_Usize_val_eq, hlb]
          have hE2 : at'.val + 2 ≤ e.val := by omega
          have t0 := byteAt_get (wire p.val) at'.val hlw
          have l0 := byteAt_get (wire p.val) (at'.val + 1) (by omega)
          rw [seg_two (wire p.val) at'.val e.val hE hE2]
          generalize hl2 : (wire p.val)[at'.val + 1]'(by omega) = len at l0 ⊢
          generalize ht : (wire p.val)[at'.val]'(by omega) = t at t0 hw0 ⊢
          have ht0 : t.toNat ≠ 0 := by rw [t0]; exact hk0
          have hlv : len.toNat = data.val := by rw [l0, hdb]
          split
          · -- the option's data runs past the header's end
            rename_i hov
            have hov' : i4.val < data.val := by scalar_tac
            have hlen : (seg (wire p.val) (at'.val + 2) e.val).length < len.toNat := by
              rw [seg_length _ _ _ hE]; omega
            rw [wo_long cfg hbh start.val sizes.field.val at'.val t len _ ht0 hlen]
            simp only [WP.spec_ok]
            simp
          · rename_i hfit2
            have hdn : data.val ≤ i4.val := by scalar_tac
            have hfitE : at'.val + 2 + data.val ≤ p.length := by omega
            have hl : len.toNat = (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)).length := by
              rw [seg_length _ _ _ (by omega), hlv]; omega
            rw [seg_split (wire p.val) (at'.val + 2) (at'.val + 2 + data.val) e.val (by omega)
              (by omega)]
            have hsp := wo_split cfg hbh start.val sizes.field.val at'.val t len
              (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val))
              (seg (wire p.val) (at'.val + 2 + data.val) e.val) ht0 hl
            rw [hlv] at hsp
            obtain ⟨hsp1, hsp2⟩ := hsp
            rw [k_padn]
            split
            · -- PadN: the run of padding grows by the option
              rename_i hpn
              have ht1 : t.toNat = 1 := by rw [t0, ← hi, hpn]; rfl
              step as ⟨i5, hi5⟩
              step as ⟨padding1, hpad1⟩
              rw [k_padmax]
              split
              · rename_i hbig
                have hbig' : padding.val + (2 + data.val) > paddingMax := by rw [pm]; scalar_tac
                rw [wl_padN cfg hbh sizes.field.val most.val at'.val count.val padding.val t len _ _ ht1 hl, hlv]
                simp only [WP.spec_ok, hbig', true_or, ↓reduceIte]
                simp
              · rename_i hsmall
                have hsmall' : ¬ padding.val + (2 + data.val) > paddingMax := by rw [pm]; scalar_tac
                rw [wl_padN cfg hbh sizes.field.val most.val at'.val count.val padding.val t len _ _ ht1 hl, hlv]
                simp only [hsmall', false_or]
                step as ⟨i6, hi6⟩
                apply WP.spec_bind (option_valid_spec inst cfg hrep p i6 at' data start.val hbh sizes sn
                  (by omega) hfitE hk0 hdb)
                intro o ho
                rw [seg_two (wire p.val) at'.val (at'.val + 2 + data.val) (by omega) (by omega), ht,
                  hl2] at ho
                cases o with
                | none =>
                  simp only [WP.spec_ok]
                  refine ⟨⟨fun h => by simp at h, fun h => absurd h
                    (comb_none_l _ _ _ _ _ _ hsp1 hsp2 (fun hw => by have := ho.1.mpr hw; simp at this))⟩,
                    fun s hs' => by simp at hs'⟩
                | some s1 =>
                  dsimp only
                  obtain ⟨hiff, hseen⟩ := ho
                  have hW1 := hiff.mp (by simp)
                  have hs1 := hseen s1 rfl
                  have hz : ∀ k, k < data.val →
                      byteAt (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) k = 0 := by
                    have := (cls_pad cfg hbh start.val sizes.field.val at'.val t len _ ht1 hl).2.2.mp hW1.2.1
                    intro k hk; exact this k (by rw [← hl, hlv]; exact hk)
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hz))]
                  step as ⟨at1, hat1⟩
                  have hat1' : at1.val = at'.val + 2 + data.val := by omega
                  have key := ih at1 s1 count padding1 (by omega) (by omega) (by omega)
                    (by rw [pm]; scalar_tac)
                  rw [hat1', hpad1, hi5] at key
                  apply WP.spec_mono key
                  intro o' ho'
                  exact comb_some_l _ _ _ _ _ _ _ _ rfl hsp2 hW1 hs1 o' ho'.1 ho'.2
            · -- another option: one more option other than padding, the run of padding ends
              rename_i hpn
              have ht1 : t.toNat ≠ 1 := by
                rw [t0, ← hi]; intro h; apply hpn; apply UScalar.eq_of_val_eq; rw [h]; rfl
              step as ⟨count1, hcount1⟩
              split
              · rename_i hbig
                have hbig' : count.val + 1 > most.val := by scalar_tac
                rw [wl_other cfg hbh sizes.field.val most.val at'.val count.val padding.val t len _ _ ht0 ht1 hl,
                  hlv]
                simp only [WP.spec_ok, hbig', ↓reduceIte]
                simp
              · rename_i hsmall
                have hsmall' : ¬ count.val + 1 > most.val := by scalar_tac
                rw [wl_other cfg hbh sizes.field.val most.val at'.val count.val padding.val t len _ _ ht0 ht1 hl,
                  hlv]
                simp only [hsmall', ↓reduceIte]
                step as ⟨i5, hi5⟩
                apply WP.spec_bind (option_valid_spec inst cfg hrep p i5 at' data start.val hbh sizes sn
                  (by omega) hfitE hk0 hdb)
                intro o ho
                rw [seg_two (wire p.val) at'.val (at'.val + 2 + data.val) (by omega) (by omega), ht,
                  hl2] at ho
                cases o with
                | none =>
                  simp only [WP.spec_ok]
                  refine ⟨⟨fun h => by simp at h, fun h => absurd h
                    (comb_none_l _ _ _ _ _ _ hsp1 hsp2 (fun hw => by have := ho.1.mpr hw; simp at this))⟩,
                    fun s hs' => by simp at hs'⟩
                | some s1 =>
                  dsimp only
                  obtain ⟨hiff, hseen⟩ := ho
                  have hW1 := hiff.mp (by simp)
                  have hs1 := hseen s1 rfl
                  have hstop : tlvStop cfg hbh sizes.field.val at'.val t len
                      (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = none := by
                    have h1 := hW1.1
                    rw [wo_one cfg hbh start.val sizes.field.val at'.val t len _ ht0 hl] at h1
                    cases hts : tlvStop cfg hbh sizes.field.val at'.val t len
                        (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) with
                    | none => rfl
                    | some x => simp [hts] at h1
                  simp only [hstop]
                  step as ⟨i6, hi6⟩
                  step as ⟨at1, hat1⟩
                  have hat1' : at1.val = at'.val + 2 + data.val := by omega
                  have key := ih at1 s1 count1 0#usize (by omega) (by omega) (by omega)
                    (by simp [paddingMax])
                  rw [hat1', hcount1] at key
                  simp only [show (0#usize : Usize).val = 0 from rfl] at key
                  apply WP.spec_mono key
                  intro o' ho'
                  exact comb_some_l _ _ _ _ _ _ _ _ rfl hsp2 hW1 hs1 o' ho'.1 ho'.2
    · rename_i hge
      have hle : e.val ≤ at'.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [seg_nil (wire p.val) at'.val e.val hle]
      simp [wo_nil, walkLinux_nil, OptsSendable, seenAfter]

/-- The options of an options header from `start` to `e`: `ipv6::options_valid`
sends them exactly when the RFC walk goes through them with no soft error, the
encoder may send what they hold, and the receiver takes them under its limits
(`R::options_max` options other than padding, `walkLinux`). -/
theorem options_valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) {most : Bool → Usize} (hmost : ∀ b, inst.options_max b = ok (most b))
    (p : Slice U8) (start e : Usize) (hbh : Bool)
    (sizes : ipv6.Sizes) (seen : ipv6.Seen)
    (hs : start.val + 2 ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.options_valid inst p start e hbh sizes seen ⦃ o =>
      (o.isSome = true ↔
        ((walkOptions cfg hbh start.val sizes.field.val (start.val + 2)
            (Ipv6Walk.seg (wire p.val) (start.val + 2) e.val)).stop = none ∧
         (walkOptions cfg hbh start.val sizes.field.val (start.val + 2)
            (Ipv6Walk.seg (wire p.val) (start.val + 2) e.val)).soft = [] ∧
         OptsSendable sizes.payload.val seen
           (walkOptions cfg hbh start.val sizes.field.val (start.val + 2)
            (Ipv6Walk.seg (wire p.val) (start.val + 2) e.val)).options ∧
         walkLinux cfg hbh sizes.field.val (most hbh).val (start.val + 2) 0 0
           (Ipv6Walk.seg (wire p.val) (start.val + 2) e.val) = .pass)) ∧
      ∀ s, o = some s → s = seenAfter seen
        (walkOptions cfg hbh start.val sizes.field.val (start.val + 2)
          (Ipv6Walk.seg (wire p.val) (start.val + 2) e.val)).options ⦄ := by
  have hmax := usize_max p
  unfold ipv6.options_valid
  rw [hmost, bind_ok]
  step as ⟨at', hat⟩
  have key := options_valid_loop_spec inst cfg hrep p start e hbh sizes (most hbh) he (e.val - at'.val) at'
    seen 0#usize 0#usize (by omega) (by omega) (by simp) (by simp [paddingMax])
  rw [hat] at key
  simp only [show (0#usize : Usize).val = 0 from rfl] at key
  exact key

#print axioms options_valid_spec

end Ipv6EncodeOptions
