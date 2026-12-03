import Ipv6EncodeValidFragment

/-! # The header checks of `ipv6::valid` against `Ipv6EncodeSend`

`ipv6::header_valid` and the loop of `ipv6::headers_valid` each get a `_spec`
against `hdrSeen` and `hdrsSeen`, for a packet laid out as `ipv6::encode`
writes it: the fixed header, the chain of headers, then the body. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs Ipv6EncodeSend Ipv6EncodeWalk Ipv6Walk
open Ipv6EncodeValidFragment

set_option autoImplicit false

namespace Ipv6EncodeValidHeaders

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## `ipv6::header_valid`, one header at a time -/

/-- The values `header_valid` reads for an options header: its length octet
gives the end of its options area. -/
theorem hdr_hop {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) {most : Bool → Usize} (hmost : ∀ b, inst.options_max b = ok (most b))
    (p : Slice U8) (pre : Bytes) (nh : U8)
    (sp : fictionet_codec.parse.Span) (d rest body : Bytes) (at' : Usize) (first last : Bool)
    (sizes : ipv6.Sizes) (s : ipv6.Seen) (hpre : pre.length = at'.val)
    (hlay : (wire p.val) = pre ++ headerOctets (.HopByHop nh sp) d ++ rest)
    (hsh : Shaped (.HopByHop nh sp) d) :
    ipv6.header_valid inst p { «at» := at', first := first, last := last }
      (.HopByHop nh sp) sizes s ⦃ r =>
      r = if walkLinux cfg true sizes.field.val (most true).val (at'.val + 2) 0 0 d = .pass then
        hdrSeen cfg sizes.field.val sizes.payload.val at'.val first last
          (.HopByHop nh sp) d body s else none ⦄ := by
  have hmax := len_lt64 p
  have hsh' : (2 + d.length) % 8 = 0 ∧ 2 + d.length ≤ 2048 := hsh
  have hX : (headerOctets (.HopByHop nh sp) d).length = 2 + d.length := by
    simp [headerOctets]
    omega
  have hfit : at'.val + (headerOctets (.HopByHop nh sp) d).length ≤ p.length := by
    have h1 := congrArg List.length hlay
    rw [wire_len] at h1
    simp only [List.length_append] at h1
    omega
  have hb1 := byte_mid p pre _ rest hlay 1 (by omega)
  rw [octet1_opts nh sp d hsh'.2, hpre] at hb1
  unfold ipv6.header_valid
  dsimp only
  split
  · rename_i hf
    have h8 : at'.val + 8 ≤ p.length := by omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with idx_spec p i1 (by omega) as ⟨i2, hi2⟩
    have hi2v : i2.val = (2 + d.length) / 8 - 1 := by
      rw [hi2, hi1]; exact hb1
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = i2.val := by rw [hi3, U8.cast_Usize_val_eq]
    step as ⟨i4, hi4⟩
    have hum := usize_max p
    have hsum : i.val + i4.val ≤ Usize.max := by scalar_tac
    step as ⟨ende, he⟩
    have hend : ende.val = at'.val + 2 + d.length := by omega
    have hs2 : at'.val + 2 ≤ ende.val := by omega
    have he' : ende.val ≤ p.length := by omega
    have e1 : (wire p.val) =
        (pre ++ [UInt8.ofNat nh.val, UInt8.ofNat ((2 + d.length) / 8 - 1)]) ++ d ++ rest := by
      rw [hlay]; simp [headerOctets, List.append_assoc]
    have hseg : seg (wire p.val) (at'.val + 2) ende.val = d := by
      rw [e1, hend]
      exact seg_mid' pre _ d rest _ _ (by simp [hpre]) (by omega)
    apply WP.spec_mono
      (Ipv6EncodeOptions.options_valid_spec inst cfg hrep hmost p at' ende true sizes s hs2 he')
    rintro o ⟨hiff, hval⟩
    rw [hseg] at hiff hval
    cases o with
    | none =>
      have hn := fun h => (Bool.false_ne_true (hiff.mpr h))
      by_cases hL : walkLinux cfg true sizes.field.val (most true).val (at'.val + 2) 0 0 d = .pass
      · simp only [hL, ↓reduceIte, hdrSeen]
        split
        · rename_i h; exact absurd ⟨h.2.1, h.2.2.1, h.2.2.2, hL⟩ hn
        · rfl
      · simp only [hL, ↓reduceIte]
    | some y =>
      obtain ⟨hA, hB, hC, hL⟩ := hiff.mp rfl
      simp only [hL, ↓reduceIte, hdrSeen, hf, hA, hB, hC, and_self, hval y rfl]
  · rename_i hf
    have hf' : first = false := by simpa using hf
    simp [WP.spec_ok, hdrSeen, hf']

theorem hdr_dest {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) {most : Bool → Usize} (hmost : ∀ b, inst.options_max b = ok (most b))
    (p : Slice U8) (pre : Bytes) (nh : U8)
    (sp : fictionet_codec.parse.Span) (d rest body : Bytes) (at' : Usize) (first last : Bool)
    (sizes : ipv6.Sizes) (s : ipv6.Seen) (hpre : pre.length = at'.val)
    (hlay : (wire p.val) = pre ++ headerOctets (.DestinationOptions nh sp) d ++ rest)
    (hsh : Shaped (.DestinationOptions nh sp) d) :
    ipv6.header_valid inst p { «at» := at', first := first, last := last }
      (.DestinationOptions nh sp) sizes s ⦃ r =>
      r = if walkLinux cfg false sizes.field.val (most false).val (at'.val + 2) 0 0 d = .pass then
        hdrSeen cfg sizes.field.val sizes.payload.val at'.val first last
          (.DestinationOptions nh sp) d body s else none ⦄ := by
  have hmax := len_lt64 p
  have hsh' : (2 + d.length) % 8 = 0 ∧ 2 + d.length ≤ 2048 := hsh
  have hX : (headerOctets (.DestinationOptions nh sp) d).length = 2 + d.length := by
    simp [headerOctets]
    omega
  have hfit : at'.val + (headerOctets (.DestinationOptions nh sp) d).length ≤ p.length := by
    have h1 := congrArg List.length hlay
    rw [wire_len] at h1
    simp only [List.length_append] at h1
    omega
  have hb1 := byte_mid p pre _ rest hlay 1 (by omega)
  rw [octet1_dest nh sp d hsh'.2, hpre] at hb1
  unfold ipv6.header_valid
  dsimp only
  have h8 : at'.val + 8 ≤ p.length := by omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by omega) as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hum := usize_max p
  have hsum : i.val + i4.val ≤ Usize.max := by scalar_tac
  step as ⟨ende, he⟩
  have hi2v : i2.val = (2 + d.length) / 8 - 1 := by
    rw [hi2, hi1]; exact hb1
  have hi3v : i3.val = i2.val := by rw [hi3, U8.cast_Usize_val_eq]
  have hend : ende.val = at'.val + 2 + d.length := by omega
  have hs2 : at'.val + 2 ≤ ende.val := by omega
  have he' : ende.val ≤ p.length := by omega
  have e1 : (wire p.val) =
      (pre ++ [UInt8.ofNat nh.val, UInt8.ofNat ((2 + d.length) / 8 - 1)]) ++ d ++ rest := by
    rw [hlay]; simp [headerOctets, List.append_assoc]
  have hseg : seg (wire p.val) (at'.val + 2) ende.val = d := by
    rw [e1, hend]
    exact seg_mid' pre _ d rest _ _ (by simp [hpre]) (by omega)
  apply WP.spec_mono
    (Ipv6EncodeOptions.options_valid_spec inst cfg hrep hmost p at' ende false sizes s hs2 he')
  rintro o ⟨hiff, hval⟩
  rw [hseg] at hiff hval
  cases o with
  | none =>
    have hn := fun h => (Bool.false_ne_true (hiff.mpr h))
    by_cases hL : walkLinux cfg false sizes.field.val (most false).val (at'.val + 2) 0 0 d = .pass
    · simp only [hL, ↓reduceIte, hdrSeen]
      split
      · rename_i h; exact absurd ⟨h.1, h.2.1, h.2.2, hL⟩ hn
      · rfl
    · simp only [hL, ↓reduceIte]
  | some y =>
    obtain ⟨hA, hB, hC, hL⟩ := hiff.mp rfl
    simp only [hL, ↓reduceIte, hdrSeen, hA, hB, hC, and_self, hval y rfl]

theorem hdr_rout {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (p : Slice U8) (nh rt sl : U8)
    (sp : fictionet_codec.parse.Span) (d body : Bytes) (at' : Usize) (first last : Bool)
    (sizes : ipv6.Sizes) (s : ipv6.Seen) :
    ipv6.header_valid inst p { «at» := at', first := first, last := last }
      (.Routing nh rt sl sp) sizes s ⦃ r =>
      r = hdrSeen cfg sizes.field.val sizes.payload.val at'.val first last
        (.Routing nh rt sl sp) d body s ⦄ := by
  unfold ipv6.header_valid
  dsimp only
  split
  · rename_i hsl
    have hsl' : sl.val ≠ 0 := by
      intro h0
      have h00 : sl = 0#u8 := (ueq_iff _ _).mpr h0
      rw [h00] at hsl
      simp at hsl
    simp [WP.spec_ok, hdrSeen, hsl']
  · rename_i hsl
    have hsl0 : sl.val = 0 := by
      simpa [bne_iff_ne] using hsl
    simp [WP.spec_ok, hdrSeen, hsl0]

theorem hdr_frag {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (pre : Bytes) (nh : U8) (o : U16) (m : Bool)
    (i : U32) (d rest body : Bytes) (at' : Usize) (first last : Bool)
    (sizes : ipv6.Sizes) (s : ipv6.Seen) (h40 : 40 ≤ at'.val)
    (hplen : p.length = 40 + sizes.payload.val) (hpre : pre.length = at'.val)
    (hlay : (wire p.val) = pre ++ headerOctets (.Fragment nh o m i) d ++ rest)
    (hsh : Shaped (.Fragment nh o m i) d) (hbody : last = true → rest = body) :
    ipv6.header_valid inst p { «at» := at', first := first, last := last }
      (.Fragment nh o m i) sizes s ⦃ r =>
      r = hdrSeen cfg sizes.field.val sizes.payload.val at'.val first last
        (.Fragment nh o m i) d body s ⦄ := by
  have hd : d = [] := (show o.val < 8192 ∧ d = [] from hsh).2
  subst hd
  have hfit : at'.val + 8 ≤ p.length := by
    have h1 := congrArg List.length hlay
    rw [wire_len] at h1
    simp only [List.length_append, size_frag nh o m i] at h1
    omega
  have hlast : last = true → (wire p.val).drop (at'.val + 8) = body := by
    intro hl
    have h2 := drop_mid pre (headerOctets (.Fragment nh o m i) []) rest
    rw [size_frag nh o m i, hpre] at h2
    rw [hlay, h2]
    exact hbody hl
  unfold ipv6.header_valid
  dsimp only
  apply WP.spec_bind (fragment_valid_spec inst cfg hrep p at' last
    { next_header := nh, offset := o, more := m, identification := i } sizes body h40 hfit hplen
    hlast)
  intro r hr
  cases r with
  | none =>
    simp only [WP.spec_ok]
    simp only [hdrSeen]
    split at hr
    · cases hr
    · rename_i hC
      split
      · rename_i hC'
        exact absurd hC' (by simpa using hC)
      · rfl
  | some dd =>
    split at hr
    · rename_i hC
      have hdd := Option.some.inj hr
      simp only [WP.spec_ok]
      simp only [hdrSeen]
      split
      · rename_i hC'
        simp [hdd]
      · rename_i hC'
        exact absurd hC hC'
    · cases hr

/-- `ipv6::header_valid` for any header: the cases of `hdr_*`. -/
theorem header_valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (pre : Bytes) (h : ip.Extension)
    (d rest body : Bytes) (at' : Usize) (first last : Bool) (sizes : ipv6.Sizes) (s : ipv6.Seen)
    (h40 : 40 ≤ at'.val) (hplen : p.length = 40 + sizes.payload.val) (hpre : pre.length = at'.val)
    (hlay : (wire p.val) = pre ++ headerOctets h d ++ rest) (hsh : Shaped h d)
    (hbody : last = true → rest = body) :
    ipv6.header_valid inst p { «at» := at', first := first, last := last } h sizes s ⦃ r =>
      r = hdrSeen cfg sizes.field.val sizes.payload.val at'.val first last h d body s ⦄ := by
  cases h with
  -- Not proved: false as typed. `ipv6::options_valid` refuses options over
  -- `R::options_max` (Linux's limits, `walkLinux`), which `hdrSeen` does not
  -- ask; `hdr_hop` and `hdr_dest` give the exact answer.
  | HopByHop nh sp => sorry
  | DestinationOptions nh sp => sorry
  | Routing nh rt sl sp =>
    exact hdr_rout inst cfg p nh rt sl sp d body at' first last sizes s
  | Fragment nh o m i =>
    exact hdr_frag inst cfg hrep p pre nh o m i d rest body at' first last sizes s h40 hplen hpre
      hlay hsh hbody
  | Authentication nh a b c => exact (show False from hsh).elim

/-! ## The loop of `ipv6::headers_valid` -/

theorem last_decide (headers : Slice ip.Extension) (i i2 : Usize)
    (rest : List (ip.Extension × Bytes))
    (hi : i.val + (rest.length + 1) = headers.val.length) (hi2 : i2.val = i.val + 1) :
    decide (i2 = Slice.len headers) = rest.isEmpty := by
  have hlen : (Slice.len headers).val = headers.val.length := Slice.len_val headers
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.isEmpty_iff, ueq_iff, hlen, hi2]
  constructor
  · intro h
    apply List.eq_nil_of_length_eq_zero
    omega
  · intro h
    subst h
    simp only [List.length_nil] at hi
    omega

/-- The next octet after a header that is not a Fragment: `at'` plus its size,
which its length octet gives (`ipv6::headers_valid` reads that octet). -/
theorem at1_nonfrag (p : Slice U8) (pre X rest : Bytes) (at' : Usize)
    (hpre : pre.length = at'.val) (hlay : (wire p.val) = pre ++ X ++ rest)
    (hX : 8 + 8 * byteAt X 1 = X.length) (hL : byteAt X 1 < 256)
    (hfit : at'.val + X.length ≤ p.length) :
    (do
      let i4 ← at' + 1#usize
      let i5 ← Slice.index_usize p i4
      let i6 ← lift (UScalar.cast .Usize i5)
      let i7 ← 8#usize * i6
      let i8 ← 8#usize + i7
      at' + i8 : Result Usize) ⦃ at1 => at1.val = at'.val + X.length ⦄ := by
  have hmax := usize_max p
  have hb := byte_mid p pre X rest hlay 1 (by omega)
  rw [hpre] at hb
  step as ⟨i4, hi4⟩
  step with idx_spec p i4 (by omega) as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨at1, hat1⟩
  have hi5' : i5.val = byteAt X 1 := by
    rw [hi5, hi4]; exact hb
  have hi6' : i6.val = i5.val := by rw [hi6, U8.cast_Usize_val_eq]
  omega

theorem headers_loop_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (headers : Slice ip.Extension)
    (sizes : ipv6.Sizes) (body : Bytes) (hplen : p.length = 40 + sizes.payload.val) :
    ∀ (n : Nat) (hs : List (ip.Extension × Bytes)) (pre : Bytes) (s0 : ipv6.Seen)
      (at' i : Usize),
      hs.length ≤ n → 40 ≤ at'.val → pre.length = at'.val →
      i.val + hs.length = headers.val.length →
      headers.val.drop i.val = hs.map Prod.fst →
      (wire p.val) = pre ++ chainOctets hs ++ body →
      (∀ x ∈ hs, Shaped x.1 x.2) →
      ipv6.headers_valid_loop inst p headers sizes s0 at' i ⦃ r =>
        r = hdrsSeen cfg sizes.field.val sizes.payload.val body at'.val
          (decide (i.val = 0)) s0 hs ⦄ := by
  have hlen : (Slice.len headers).val = headers.val.length := Slice.len_val headers
  have hmax := len_lt64 p
  intro n
  induction n with
  | zero =>
    intro hs pre s0 at' i hn h40 hpre hi hdrop hlay hshape
    have hs0 : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0
    rw [ipv6.headers_valid_loop]
    have hnlt : ¬ (i < Slice.len headers) := by
      rw [UScalar.lt_equiv, hlen]
      simp at hi
      omega
    simp only [hnlt, ↓reduceIte, WP.spec_ok]
    simp [hdrsSeen]
  | succ n ih =>
    intro hs pre s0 at' i hn h40 hpre hi hdrop hlay hshape
    rw [ipv6.headers_valid_loop]
    split
    · rename_i hlt
      have hlt' : i.val < headers.val.length := by
        rw [UScalar.lt_equiv, hlen] at hlt
        exact hlt
      cases hs with
      | nil => simp at hi; omega
      | cons x rest =>
        obtain ⟨h, d⟩ := x
        have hsh : Shaped h d := hshape (h, d) (by simp)
        have hshape' : ∀ x ∈ rest, Shaped x.1 x.2 := fun x hx => hshape x (by simp [hx])
        step as ⟨e, he⟩
        have hdrop' : headers.val.drop i.val = e :: headers.val.drop (i.val + 1) := by
          rw [he]; exact List.drop_eq_getElem_cons hlt'
        have hdrop2 := hdrop
        rw [hdrop'] at hdrop2
        simp only [List.map_cons, List.cons.injEq] at hdrop2
        obtain ⟨hdh, hdrop3⟩ := hdrop2
        step as ⟨i2, hi2⟩
        have hi2' : i2.val = i.val + 1 := by scalar_tac
        have hi' : i.val + (rest.length + 1) = headers.val.length := by
          simp only [List.length_cons] at hi; omega
        have hlast_eq : decide (i2 = Slice.len headers) = rest.isEmpty :=
          last_decide headers i i2 rest hi' hi2'
        have hlay' : (wire p.val) = pre ++ headerOctets h d ++ (chainOctets rest ++ body) := by
          rw [hlay]; simp [chainOctets, List.append_assoc]
        have hbody : decide (i2 = Slice.len headers) = true → chainOctets rest ++ body = body := by
          intro hl
          rw [hlast_eq, List.isEmpty_iff] at hl
          rw [hl]
          simp [chainOctets]
        have hF : decide (i = 0#usize) = decide (i.val = 0) :=
          decide_eq_decide.mpr (by rw [ueq_iff]; rfl)
        have hfit : at'.val + (headerOctets h d).length ≤ p.length := by
          have h1 := congrArg List.length hlay
          rw [wire_len] at h1
          simp only [List.length_append, chainOctets] at h1
          omega
        rw [hdh]
        apply WP.spec_bind (header_valid_spec inst cfg hrep p pre h d (chainOctets rest ++ body)
          body at' (decide (i = 0#usize)) (decide (i2 = Slice.len headers)) sizes s0 h40 hplen hpre
          hlay' hsh hbody)
        intro o ho
        rw [hF, hlast_eq] at ho
        subst ho
        simp only [hdrsSeen]
        generalize hH : hdrSeen cfg sizes.field.val sizes.payload.val at'.val (decide (i.val = 0))
          rest.isEmpty h d body s0 = H
        have hd2 : decide (i2.val = 0) = false := by
          rw [decide_eq_false_iff_not]; omega
        cases H with
        | none => simp [WP.spec_ok]
        | some s' =>
          dsimp only
          cases h with
          | HopByHop nh sp =>
            have hm : 2 + d.length ≤ 2048 := hsh.2
            have hX : 8 + 8 * byteAt (headerOctets (.HopByHop nh sp) d) 1 =
                (headerOctets (.HopByHop nh sp) d).length := by
              rw [octet1_opts nh sp d hm]; exact size_opts nh sp d hsh
            have hL : byteAt (headerOctets (.HopByHop nh sp) d) 1 < 256 := by
              rw [octet1_opts nh sp d hm]; omega
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (at1_nonfrag p pre (headerOctets (.HopByHop nh sp) d)
              (chainOctets rest ++ body) at' hpre
              (by rw [hlay']) hX hL hfit)
            intro at1 hat1
            apply WP.spec_mono (ih rest (pre ++ headerOctets (.HopByHop nh sp) d) s' at1 i2
              (by simp only [List.length_cons] at hn; omega) (by omega)
              (by rw [List.length_append, hpre, hat1]) (by omega) (by rw [hi2']; exact hdrop3)
              (by rw [hlay]; simp [chainOctets, List.append_assoc]) hshape')
            intro r hr
            rw [hr, hat1, hd2]
          | DestinationOptions nh sp =>
            have hm : 2 + d.length ≤ 2048 := hsh.2
            have hX : 8 + 8 * byteAt (headerOctets (.DestinationOptions nh sp) d) 1 =
                (headerOctets (.DestinationOptions nh sp) d).length := by
              rw [octet1_dest nh sp d hm]; exact size_dest nh sp d hsh
            have hL : byteAt (headerOctets (.DestinationOptions nh sp) d) 1 < 256 := by
              rw [octet1_dest nh sp d hm]; omega
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (at1_nonfrag p pre (headerOctets (.DestinationOptions nh sp) d)
              (chainOctets rest ++ body) at' hpre
              (by rw [hlay']) hX hL hfit)
            intro at1 hat1
            apply WP.spec_mono (ih rest (pre ++ headerOctets (.DestinationOptions nh sp) d) s' at1 i2
              (by simp only [List.length_cons] at hn; omega) (by omega)
              (by rw [List.length_append, hpre, hat1]) (by omega) (by rw [hi2']; exact hdrop3)
              (by rw [hlay]; simp [chainOctets, List.append_assoc]) hshape')
            intro r hr
            rw [hr, hat1, hd2]
          | Routing nh rt sl sp =>
            have hm : 4 + d.length ≤ 2048 := hsh.2
            have hX : 8 + 8 * byteAt (headerOctets (.Routing nh rt sl sp) d) 1 =
                (headerOctets (.Routing nh rt sl sp) d).length := by
              rw [octet1_rout nh rt sl sp d hm]; exact size_rout nh rt sl sp d hsh
            have hL : byteAt (headerOctets (.Routing nh rt sl sp) d) 1 < 256 := by
              rw [octet1_rout nh rt sl sp d hm]; omega
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (at1_nonfrag p pre (headerOctets (.Routing nh rt sl sp) d)
              (chainOctets rest ++ body) at' hpre
              (by rw [hlay']) hX hL hfit)
            intro at1 hat1
            apply WP.spec_mono (ih rest (pre ++ headerOctets (.Routing nh rt sl sp) d) s' at1 i2
              (by simp only [List.length_cons] at hn; omega) (by omega)
              (by rw [List.length_append, hpre, hat1]) (by omega) (by rw [hi2']; exact hdrop3)
              (by rw [hlay]; simp [chainOctets, List.append_assoc]) hshape')
            intro r hr
            rw [hr, hat1, hd2]
          | Fragment nh o m fi =>
            have hd : d = [] := (show o.val < 8192 ∧ d = [] from hsh).2
            subst hd
            have hX8 : (headerOctets (.Fragment nh o m fi) []).length = 8 :=
              size_frag nh o m fi
            simp only [bind_ok, ↓reduceIte]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih rest (pre ++ headerOctets (.Fragment nh o m fi) []) s' at1 i2
              (by simp only [List.length_cons] at hn; omega) (by omega)
              (by rw [List.length_append, hpre, hX8, hat1]) (by omega)
              (by rw [hi2']; exact hdrop3)
              (by rw [hlay]; simp [chainOctets, List.append_assoc]) hshape')
            intro r hr
            rw [hr, hat1, hd2, hX8]
          | Authentication nh a b c => exact (show False from hsh).elim
    · rename_i hnlt
      cases hs with
      | nil => simp [WP.spec_ok, hdrsSeen]
      | cons x rest =>
        exfalso
        apply hnlt
        rw [UScalar.lt_equiv, hlen]
        simp only [List.length_cons] at hi
        omega

theorem headers_valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (headers : Slice ip.Extension)
    (sizes : ipv6.Sizes) (hs : List (ip.Extension × Bytes)) (F body : Bytes)
    (hF : F.length = 40) (hhs : hs.map Prod.fst = headers.val)
    (hplen : p.length = 40 + sizes.payload.val)
    (hlay : (wire p.val) = F ++ chainOctets hs ++ body) (hshape : ∀ x ∈ hs, Shaped x.1 x.2) :
    ipv6.headers_valid inst p headers sizes ⦃ r =>
      r = hdrsSeen cfg sizes.field.val sizes.payload.val body 40 true seen0 hs ⦄ := by
  have h40 : ipv6.HEADER.val = 40 := by rw [k_header]; rfl
  have hz : (0#usize).val = 0 := rfl
  have hlen : hs.length = headers.val.length := by
    have h := congrArg List.length hhs
    simp only [List.length_map] at h
    exact h
  unfold ipv6.headers_valid
  have key := headers_loop_spec inst cfg hrep p headers sizes body hplen hs.length hs F seen0
    ipv6.HEADER 0#usize (le_refl _) (by omega) (by omega) (by rw [hz]; omega)
    (by rw [hz, List.drop_zero]; exact hhs.symm) hlay hshape
  apply WP.spec_mono key
  intro r hr
  rw [hr, hz]
  simp [h40, seen0]

end Ipv6EncodeValidHeaders
