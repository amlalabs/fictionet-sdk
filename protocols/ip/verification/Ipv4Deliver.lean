import Ipv4Decode

/-! # Taking an IPv4 datagram at the host it is for

`ipv4::decode` with `Direction::Deliver` is the read of a datagram that
arrived at the host it is addressed to. It refuses what a receiver must
reject for, as `Direction::Receive` does (`Ipv4Decode.ipv4_header_decode`),
and also a datagram whose source route is not completed: such a datagram has
not reached its final destination (RFC 1122 3.2.1.8 (c)), and a host does
not forward it (3.3.5). `ipv4_deliver_decode` states that: an accepted
datagram's meaning carries no incomplete source route
(`Ipv4IncompleteSourceRoute`), and `Option` is given only for a datagram that
breaks a must-reject rule or carries one.

The lemmas on the options check for delivery (`options_ok_deliver_spec`,
`interpretAll_any_incompleteRoute` and the two before it) were first proved
in `layers/ip/verification/IpLayerV4.lean`, as private lemmas of `v4.taken`;
they are about this crate's code and the spec alone, so they live here. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness Ipv4Decode

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Ipv4Deliver

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The options of a datagram and its source routes -/

theorem frameIpv4Options_tlv_len_aux (n : Nat) :
    ∀ (area : Bytes), area.length ≤ n →
    ∀ (pos p t len : Nat) (d : Bytes),
      (p, RawOption.tlv t len d) ∈ (frameIpv4Options pos area).items →
      len ≥ 2 ∧ d.length = len - 2 := by
  induction n with
  | zero =>
    intro area hlen pos p t len d hmem
    have : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [frameIpv4Options] at hmem
  | succ n ih =>
    intro area hlen pos p t len d hmem
    cases area with
    | nil => simp [frameIpv4Options] at hmem
    | cons b rest =>
      unfold frameIpv4Options at hmem
      split_ifs at hmem with h0 h1
      · simp at hmem
      · simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · exact ih rest (by simp at hlen; omega) (pos + 1) p t len d h
      · cases rest with
        | nil => simp at hmem
        | cons l bs =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · simp only [List.mem_cons] at hmem
            rcases hmem with h | h
            · injection h with _ hraw; injection hraw with _ hlen_eq hd_eq
              subst hlen_eq; subst hd_eq
              simp only [List.length_take]
              omega
            · exact ih (bs.drop (l.toNat - 2)) (by simp at hlen ⊢; omega) (pos + l.toNat) p t len d h

theorem decodeIpv4Option_incompleteRoute (pos : Nat) (r : RawOption)
    (htlv : ∀ t len d, r = .tlv t len d → len ≥ 2 ∧ d.length = len - 2)
    (hok : ipv4OptionErrors pos r = []) :
    (decodeIpv4Option r).incompleteRoute = Ipv4Options.openRoute r := by
  cases r with
  | single k =>
    cases k <;> simp [decodeIpv4Option, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
  | tlv t len d =>
    obtain ⟨hge2, hdlen⟩ := htlv t len d rfl
    unfold decodeIpv4Option
    by_cases h130 : t = 130 ∧ len = 11
    · simp [h130, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
    · by_cases h136 : t = 136 ∧ len = 4
      · simp [h130, h136, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
      · by_cases h148 : t = 148
        · simp [h130, h136, h148, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
        · by_cases h68 : t = 68
          · simp [h130, h136, h148, h68, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
          · by_cases h131 : t = 131
            · subst h131
              have hroute : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
                unfold ipv4OptionErrors at hok; dsimp only at hok
                by_contra hbad
                split_ifs at hok <;> simp_all
              have hrl : routeLen (addrList (d.drop 1)) = len := by
                unfold routeLen addrList
                simp only [List.length_map, List.length_range, List.length_drop, hdlen]
                omega
              simp only [h130, h136, h148, h68, ↓reduceIte,
                Ipv4Option.incompleteRoute, Ipv4Options.openRoute, true_or, true_and, hrl]
            · by_cases h137 : t = 137
              · subst h137
                have hroute : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
                  unfold ipv4OptionErrors at hok; dsimp only at hok
                  by_contra hbad
                  split_ifs at hok <;> simp_all
                have hrl : routeLen (addrList (d.drop 1)) = len := by
                  unfold routeLen addrList
                  simp only [List.length_map, List.length_range, List.length_drop, hdlen]
                  omega
                simp only [h130, h136, h148, h68, h131, ↓reduceIte,
                  Ipv4Option.incompleteRoute, Ipv4Options.openRoute, or_true, true_and, hrl]
              · by_cases h7 : t = 7
                · simp [h130, h136, h148, h68, h131, h137, h7,
                    Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
                · simp [h130, h136, h148, h68, h131, h137, h7,
                    Ipv4Option.incompleteRoute, Ipv4Options.openRoute]

theorem interpretAll_any_incompleteRoute (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (hi : interpretAll items = .ok os)
    (htlv : ∀ pos t len d, (pos, RawOption.tlv t len d) ∈ items → len ≥ 2 ∧ d.length = len - 2) :
    os.any (fun o => o.2.incompleteRoute) = items.any (fun i => Ipv4Options.openRoute i.2) := by
  induction items generalizing os with
  | nil => simp [interpretAll] at hi; subst hi; rfl
  | cons hd tl ih =>
    rcases hd with ⟨pos, r⟩
    unfold interpretAll at hi
    simp only [Bind.bind, Except.bind] at hi
    cases h1 : interpretIpv4Option pos r with
    | error e => rw [h1] at hi; cases hi
    | ok o =>
      rw [h1] at hi
      cases h2 : interpretAll tl with
      | error e => rw [h2] at hi; cases hi
      | ok rest =>
        rw [h2] at hi; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hi
        subst os
        have hok : ipv4OptionErrors pos r = [] ∧ o = decodeIpv4Option r := by
          unfold interpretIpv4Option at h1
          cases he : ipv4OptionErrors pos r with
          | nil => rw [he] at h1; injection h1 with ho; exact ⟨rfl, ho.symm⟩
          | cons e es => rw [he] at h1; cases h1
        have hhd := decodeIpv4Option_incompleteRoute pos r
          (fun t len d hr => htlv pos t len d (by rw [← hr]; exact List.mem_cons_self)) hok.1
        rw [← hok.2] at hhd
        simp only [List.any_cons, hhd]
        congr 1
        exact ih rest h2 (fun p t len d hm => htlv p t len d (List.mem_cons_of_mem _ hm))

theorem options_ok_deliver_spec (p : Slice U8) (hl : Usize)
    (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60) (hpl : hl.val ≤ p.length) :
    ipv4.options_ok p hl .Deliver ⦃ b =>
      b = true ↔
        (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).error = none ∧
        ∀ pos o, (pos, o) ∈ (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).items →
          ipv4OptionErrors pos o = [] ∧ Ipv4Options.openRoute o = false ⦄ := by
  unfold ipv4.options_ok
  split
  · rename_i hle
    have e : hl.val = 20 := by
      have : hl.val ≤ 20 := by
        have := hle; simp [ipv4.HEADER_MIN] at this; scalar_tac
      omega
    simp only [WP.spec_ok, e, Nat.sub_self, slice, List.take_zero, true_iff]
    exact ⟨by simp [frameIpv4Options], fun _ _ h => by simp [frameIpv4Options] at h⟩
  · unfold ipv4.options_checked
    step as ⟨s, back, hs, hslen, hback⟩
    step as ⟨src, hsrc, hsrclen⟩
    step as ⟨s2, hs2⟩
    have hheld : (back s2).val.take hl.val = p.val.take hl.val := by
      have hlen : src.val.length = hl.val := by simpa [Slice.length] using hsrclen
      rw [hback, hs2, hsrc]
      have e : (p.val.slice 0 hl.val) = p.val.take hl.val := by simp [List.slice]
      rw [e]
      have := Ipv4Decode.take_setSlice (Std.Array.repeat 60#usize 0#u8).val (p.val.take hl.val)
        (by simp; omega)
      simpa [show (p.val.take hl.val).length = hl.val by simp; omega] using this
    have harea : (Ipv4Options.hb (back s2) hl.val).drop 20 = slice (wire p.val) 20 (hl.val - 20) := by
      exact Ipv4Decode.area_eq p.val hl.val (back s2) hheld
    have hc := Ipv4Options.contents_deliver (back s2) hl h20 h60
    rw [harea] at hc
    apply WP.spec_bind hc
    intro r ⟨hr, hiff⟩
    rcases hr with rfl | rfl
    · simp only [WP.spec_ok, true_iff]
      exact hiff.mp rfl
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h; have := hiff.mpr h; cases this

/-- The options of the datagram `ipv4Meaning` gives are the ones its
framed options area interprets to. -/
theorem meaning_options {B : Bytes} {d : Ipv4Datagram} {os : List (Nat × Ipv4Option)}
    (hd : ipv4Meaning B = some d) (ho : interpretAll (frame4 B).items = .ok os) :
    d.header.options = os.map Prod.snd := by
  unfold ipv4Meaning at hd
  dsimp only at hd
  split at hd
  · simp only [frame4] at ho
    rw [ho] at hd
    cases hd
    rfl
  · cases hd

/-- A datagram carries a source route that is not completed exactly when one
of the options its options area frames is an open route. -/
theorem incomplete_iff {B : Bytes} {d : Ipv4Datagram} {os : List (Nat × Ipv4Option)}
    (hd : ipv4Meaning B = some d) (ho : interpretAll (frame4 B).items = .ok os) :
    Ipv4IncompleteSourceRoute d ↔ ∃ x ∈ (frame4 B).items, Ipv4Options.openRoute x.2 = true := by
  have htlv : ∀ pos t len d', (pos, RawOption.tlv t len d') ∈ (frame4 B).items →
      len ≥ 2 ∧ d'.length = len - 2 :=
    fun pos t len d' hm => frameIpv4Options_tlv_len_aux _ _ (le_refl _) 20 pos t len d' hm
  have hany := interpretAll_any_incompleteRoute _ os ho htlv
  unfold Ipv4IncompleteSourceRoute
  rw [meaning_options hd ho]
  constructor
  · rintro ⟨o, ho', hr⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho'
    have h1 : os.any (fun o => o.2.incompleteRoute) = true := List.any_eq_true.mpr ⟨x, hx, hr⟩
    rw [hany] at h1
    exact List.any_eq_true.mp h1
  · rintro ⟨x, hx, hr⟩
    have h1 : (frame4 B).items.any (fun i => Ipv4Options.openRoute i.2) = true :=
      List.any_eq_true.mpr ⟨x, hx, hr⟩
    rw [← hany] at h1
    obtain ⟨y, hy, hr'⟩ := List.any_eq_true.mp h1
    exact ⟨y.2, List.mem_map.mpr ⟨y, hy, rfl⟩, hr'⟩

/-! ## `decode_other` on delivery -/

/-- The answer `decode` gives on delivery, as `decode4` gives it on the same
octets, with the source route check: an accepted datagram carries no
incomplete source route, and `Option` is given for an option that breaks a
must-reject rule or for one. -/
def AgreesD (B : Bytes) : core.result.Result ipv4.Header ipv4.Error → Prop
  | .Ok h => ∃ d, decode4 B = .ok d ∧ ¬ Ipv4IncompleteSourceRoute d ∧
      h.header_len.val = v4HeaderLen B ∧ h.total_len.val = v4TotalLength B ∧ Fields B h
  | .Err .Truncated => decode4 B = .error .truncated
  | .Err .BadVersion => decode4 B = .error .badVersion
  | .Err .BadIhl => decode4 B = .error .badIhl
  | .Err .BadChecksum => decode4 B = .error .badChecksum
  | .Err .BadTotalLength => decode4 B = .error .badTotalLength
  | .Err .Option => (∃ e, decode4 B = .error e ∧ optionKind e = true ∧ e.mandatory = true) ∨
      ∃ d, decode4 B = .ok d ∧ Ipv4IncompleteSourceRoute d

theorem decode_other_deliver_spec (p : Slice U8) (first : U8) (hp20 : 20 ≤ p.length)
    (b0 : byteAt (wire p.val) 0 = first.val) :
    ipv4.decode_other p first .Deliver ⦃ r => AgreesD (wire p.val) r ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  have n20 : ¬ (wire p.val).length < 20 := by rw [hB]; omega
  unfold ipv4.decode_other
  step as ⟨v, hv, _⟩
  have hver : v4Version (wire p.val) = v.val := by
    rw [v4Version, b0, hv, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hne
    simp only [WP.spec_ok, AgreesD]
    apply decode4_bad_version n20
    rw [hver]
    intro e; apply (bne_iff_ne).mp hne; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  rename_i heq
  have ver4 : v4Version (wire p.val) = 4 := by
    rw [hver]
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq)
    rw [this]; rfl
  step as ⟨low, hlow⟩
  step as ⟨wide, hwide⟩
  step as ⟨hl, hhl⟩
  have hihl : v4Ihl (wire p.val) = first.val % 16 := by rw [v4Ihl, b0]
  have hhlv : hl.val = v4HeaderLen (wire p.val) := by
    rw [hhl, hwide, U8.cast_Usize_val_eq, hlow, UScalar.val_and, v4HeaderLen, hihl]
    rw [show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  split
  · rename_i hlt
    simp only [WP.spec_ok, AgreesD]
    apply decode4_bad_ihl n20 ver4
    have : hl.val < 20 := by rw [header_min] at hlt; scalar_tac
    rw [v4HeaderLen] at hhlv
    omega
  rename_i hge
  have h5 : ¬ v4Ihl (wire p.val) < 5 := by
    have : 20 ≤ hl.val := by rw [header_min] at hge; scalar_tac
    rw [v4HeaderLen] at hhlv
    omega
  split
  · rename_i hcut
    simp only [WP.spec_ok, AgreesD]
    exact decode4_header_cut n20 ver4 h5 (by rw [hB, ← hhlv]; scalar_tac)
  rename_i hin
  have hin' : ¬ (wire p.val).length < v4HeaderLen (wire p.val) := by rw [hB, ← hhlv]; scalar_tac
  step as ⟨hdr, hhdr, hhdrlen⟩
  step with IpCodecWire.checksum_verifies as ⟨sum, hsum⟩
  have cv : sum.val = 0 ↔ ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := by
    rw [hsum, hhdr, ← hhlv]
    simp [IpCodecWire.octets, List.slice, List.map_take]
  split
  · rename_i hbad
    simp only [WP.spec_ok, AgreesD]
    apply decode4_bad_checksum n20 ver4 h5 hin'
    rw [← cv]
    intro z; apply (bne_iff_ne).mp hbad; exact UScalar.eq_of_val_eq (by rw [z]; rfl)
  rename_i hgood
  have csum : ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := by
    rw [← cv]
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hgood)
    rw [this]; rfl
  step with be16_spec as ⟨t16, ht16⟩
  step as ⟨tl, htl⟩
  have htlv : tl.val = v4TotalLength (wire p.val) := by
    rw [htl, U16.cast_Usize_val_eq, ht16]; rfl
  split
  · rename_i hsmall
    simp only [WP.spec_ok, AgreesD]
    exact decode4_bad_total_length n20 ver4 h5 hin' csum (by rw [← htlv, ← hhlv]; scalar_tac)
  rename_i hbig
  have h6 : ¬ v4TotalLength (wire p.val) < v4HeaderLen (wire p.val) := by
    rw [← htlv, ← hhlv]; scalar_tac
  split
  · rename_i hpast
    simp only [WP.spec_ok, AgreesD]
    exact decode4_total_past_end n20 ver4 h5 hin' csum h6 (by rw [hB, ← htlv]; scalar_tac)
  rename_i hthere
  have h7 : ¬ (wire p.val).length < v4TotalLength (wire p.val) := by rw [hB, ← htlv]; scalar_tac
  obtain ⟨d4f, d4i, d4o⟩ := decode4_options n20 ver4 h5 hin' csum h6 h7
  have h20' : 20 ≤ hl.val := by rw [hhlv]; rw [v4HeaderLen]; omega
  have h60 : hl.val ≤ 60 := by rw [hhlv, v4HeaderLen, hihl]; omega
  have hpl : hl.val ≤ p.length := by scalar_tac
  have area : frame4 (wire p.val) = frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20)) := by
    rw [hhlv]
  step with options_ok_deliver_spec p hl h20' h60 hpl as ⟨ok', hok⟩
  split
  · rename_i yes
    step with fields_spec p hl tl (by scalar_tac) as ⟨h, hh1, hh2, hf⟩
    obtain ⟨fe, hall⟩ := hok.mp yes
    rw [← area] at fe hall
    obtain ⟨os, ho⟩ := (interpret_iff _).mpr (fun q r m => (hall q r m).1)
    obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by rw [← htlv, ← hhlv]; omega)
      (by omega) fe ho
    refine ⟨d, d4o os d fe ho hd, ?_, by rw [hh1, hhlv], by rw [hh2, htlv], hf⟩
    rw [incomplete_iff hd ho]
    rintro ⟨x, hx, hopen⟩
    rw [(hall x.1 x.2 hx).2] at hopen
    cases hopen
  · rename_i no
    simp only [WP.spec_ok, AgreesD]
    cases fe : (frame4 (wire p.val)).error with
    | some e =>
      obtain ⟨k, m⟩ := frame_error_kind _ _ e fe
      exact Or.inl ⟨e, d4f e fe, k, m⟩
    | none =>
      cases hi : interpretAll (frame4 (wire p.val)).items with
      | error e =>
        obtain ⟨q, r, mem, err⟩ := interpretAll_error hi
        obtain ⟨k, m⟩ := optionErrors_kind q r false e err
        exact Or.inl ⟨e, d4i e fe hi, k, m⟩
      | ok os =>
        right
        obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by rw [← htlv, ← hhlv]; omega)
          (by omega) fe hi
        refine ⟨d, d4o os d fe hi hd, ?_⟩
        rw [incomplete_iff hd hi]
        apply Classical.byContradiction
        intro hno
        apply no
        apply hok.mpr
        rw [← area]
        refine ⟨fe, fun q r m => ⟨(interpret_iff _).mp ⟨os, hi⟩ q r m, ?_⟩⟩
        cases hr : Ipv4Options.openRoute r with
        | false => rfl
        | true => exact absurd ⟨(q, r), m, hr⟩ hno

/-! ## `decode` on delivery -/

/-- On delivery, `decode` is the receive `decode` when the first octet is
`0x45` (no options), and `decode_other` on delivery otherwise. -/
theorem decode_deliver_eq (p : Slice U8) :
    ipv4.decode p .Deliver =
      (if Slice.len p < 20#usize then ok (.Err .Truncated)
       else do
         let w0 ← ipv4.be32 p 0#usize
         let i1 ← w0 >>> 24#i32
         let first ← lift (UScalar.cast .U8 i1)
         if first != 69#u8 then ipv4.decode_other p first .Deliver
         else ipv4.decode p .Receive) := by
  have hmin : ipv4.HEADER_MIN = 20#usize := header_min
  by_cases h20' : Slice.len p < 20#usize
  · unfold ipv4.decode; rw [hmin]; simp only [h20', ↓reduceIte]
  · have hp20' : 20 ≤ p.length := by scalar_tac
    obtain ⟨w0, hw0, _⟩ := ok_of_spec (Ipv4Decode.be32_spec p 0#usize (by scalar_tac))
    obtain ⟨i1, hi1, _⟩ := ok_of_spec (show w0 >>> 24#i32 ⦃ r => r.val = w0.val >>> 24 ⦄ by
      step as ⟨r, hr, _⟩; exact hr)
    have hlhs : ipv4.decode p .Deliver =
        (if ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
         then ipv4.decode_other p (UScalar.cast .U8 i1) .Deliver
         else ipv4.decode p .Receive) := by
      by_cases h69 : ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
      · unfold ipv4.decode; rw [hmin]
        simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, h69]
      · conv_lhs => unfold ipv4.decode
        conv_rhs => rw [ite_eq_right_iff.mpr (fun h => absurd h h69)]; unfold ipv4.decode
        rw [hmin]
        simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, h69, Bool.false_eq_true]
    have hrhs : (if Slice.len p < 20#usize then ok (.Err .Truncated)
         else do
           let w0 ← ipv4.be32 p 0#usize
           let i1 ← w0 >>> 24#i32
           let first ← lift (UScalar.cast .U8 i1)
           if first != 69#u8 then ipv4.decode_other p first .Deliver
           else ipv4.decode p .Receive) =
        (if ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
         then ipv4.decode_other p (UScalar.cast .U8 i1) .Deliver
         else ipv4.decode p .Receive) := by
      simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, bind_tc_ok]
    exact hlhs.trans hrhs.symm

/-- A datagram whose header is twenty octets carries no options, so no
source route: the receive answer is the delivery answer. -/
theorem agreesD_of_agrees {B : Bytes} (hhl : v4HeaderLen B = 20)
    {r : core.result.Result ipv4.Header ipv4.Error} (hr : Agrees B r) : AgreesD B r := by
  cases r with
  | Ok h =>
    obtain ⟨d, hd, rest⟩ := hr
    refine ⟨d, hd, ?_, rest⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, md⟩ := decode4_ok hd
    have hframe : (frame4 B).items = [] := by
      simp only [frame4, hhl, Nat.sub_self, slice, List.take_zero]
      rw [frameIpv4Options]
    have hi : interpretAll (frame4 B).items = .ok [] := by rw [hframe]; rfl
    unfold Ipv4IncompleteSourceRoute
    rw [meaning_options md hi]
    simp
  | Err e =>
    cases e with
    | Option => exact Or.inl hr
    | _ => exact hr

theorem decode_deliver_spec (p : Slice U8) :
    ipv4.decode p .Deliver ⦃ r => AgreesD (wire p.val) r ⦄ := by
  have hB : (wire p.val).length = p.length := by simp [Slice.length]
  rw [decode_deliver_eq]
  split
  · rename_i h
    simp only [WP.spec_ok, AgreesD]
    exact decode4_short (by rw [hB]; scalar_tac)
  rename_i h20
  have hp20 : 20 ≤ p.length := by scalar_tac
  step with be32_spec p 0#usize (by scalar_tac) as ⟨w0, hw0⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨first, hfirst⟩
  have b_lt : ∀ k, byteAt (wire p.val) k < 256 := byteAt_lt (wire p.val)
  have hw0_eq : w0.val = ((byteAt (wire p.val) 0 * 256 + byteAt (wire p.val) 1) * 256 +
      byteAt (wire p.val) 2) * 256 + byteAt (wire p.val) 3 := by
    simpa only [Nat.zero_add, Nat.reduceAdd] using hw0.trans (be32_eq (wire p.val) 0)
  have hu8 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  have b0 : byteAt (wire p.val) 0 = first.val := by
    have hb0 := b_lt 0; have hb1 := b_lt 1; have hb2 := b_lt 2; have hb3 := b_lt 3
    rw [hfirst, UScalar.cast_val_eq, hi1, Nat.shiftRight_eq_div_pow, hw0_eq, hu8]
    omega
  split
  · exact decode_other_deliver_spec p first hp20 b0
  rename_i h69
  have hf69 : first.val = 69 := by
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr h69)
    rw [this]; rfl
  have hhlv : v4HeaderLen (wire p.val) = 20 := by
    rw [v4HeaderLen, v4Ihl, b0.trans hf69]
  exact WP.spec_mono (decode_spec p) (fun r hr => agreesD_of_agrees hhlv hr)

/-! ## The top theorem -/

/-- RFC 1122 3.2.1.8 (c) and 3.3.5, taking a datagram at the host it is
addressed to: `ipv4::decode` with `Deliver` accepts a datagram only when it
breaks no rule a receiver must reject for and its meaning carries no source
route that is not completed (`Ipv4IncompleteSourceRoute`: "the pointer
points beyond the last field" is not yet the case, so the datagram has not
reached its final destination), with every field of its header as the spec
reads the octets; it refuses with `Option` only a datagram that breaks a
must-reject rule or carries such a route, and with any other error only a
datagram that breaks a must-reject rule. -/
theorem ipv4_deliver_decode (p : Slice U8) :
    ipv4.decode p .Deliver ⦃ r =>
      match r with
      | .Ok h =>
        (∀ e, Ipv4HasError (wire p.val) e → e.mandatory = false) ∧
        (∃ d, ipv4Meaning (wire p.val) = some d ∧ ¬ Ipv4IncompleteSourceRoute d) ∧
        h.header_len.val = v4HeaderLen (wire p.val) ∧ h.total_len.val = v4TotalLength (wire p.val) ∧
        h.tos.val = v4Tos (wire p.val) ∧ h.identification.val = v4Identification (wire p.val) ∧
        h.reserved = v4ReservedFlag (wire p.val) ∧ h.dont_fragment = v4DF (wire p.val) ∧
        h.more_fragments = v4MF (wire p.val) ∧
        h.fragment_offset.val = v4FragmentOffset (wire p.val) ∧ h.ttl.val = v4Ttl (wire p.val) ∧
        h.protocol.val = v4Protocol (wire p.val) ∧ h.checksum.val = v4Checksum (wire p.val) ∧
        h.source.val = v4Src (wire p.val) ∧ h.destination.val = v4Dst (wire p.val)
      | .Err .Option =>
        Ipv4MustReject (wire p.val) ∨
          ∃ d, ipv4Meaning (wire p.val) = some d ∧ Ipv4IncompleteSourceRoute d
      | .Err _ => Ipv4MustReject (wire p.val) ⦄ := by
  apply WP.spec_mono (decode_deliver_spec p)
  intro r hr
  have c := decode4_contract
  cases r with
  | Ok h =>
    obtain ⟨d, hd, hinc, hhl, htl, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hr
    refine ⟨fun e he => ?_, ⟨d, c.accepts_with_meaning _ _ hd, hinc⟩, hhl, htl,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
    cases m : e.mandatory with
    | false => rfl
    | true =>
      obtain ⟨e', h'⟩ := c.rejects_when_required _ ⟨e, he, m⟩
      rw [hd] at h'
      cases h'
  | Err e =>
    cases e with
    | Option =>
      rcases hr with ⟨e, he, -, m⟩ | ⟨d, hd, hi⟩
      · exact Or.inl ⟨e, c.rejects_for_real_errors _ _ he, m⟩
      · exact Or.inr ⟨d, c.accepts_with_meaning _ _ hd, hi⟩
    | Truncated => exact ⟨_, c.rejects_for_real_errors _ _ hr, rfl⟩
    | BadVersion => exact ⟨_, c.rejects_for_real_errors _ _ hr, rfl⟩
    | BadIhl => exact ⟨_, c.rejects_for_real_errors _ _ hr, rfl⟩
    | BadChecksum => exact ⟨_, c.rejects_for_real_errors _ _ hr, rfl⟩
    | BadTotalLength => exact ⟨_, c.rejects_for_real_errors _ _ hr, rfl⟩

#print axioms ipv4_deliver_decode

end Ipv4Deliver
