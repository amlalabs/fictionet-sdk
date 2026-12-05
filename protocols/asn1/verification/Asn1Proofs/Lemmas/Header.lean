import Asn1.Facts.ProtoSpec
import Asn1Proofs.Lemmas.HeaderSteps

/-!
# The translated DER header reader meets X.690

`Header::parser(Der)`, fed octets one at a time through `Bytewise::byte` and
read with `Source::next`, against `Asn1Spec.readIdentifier` and
`Asn1Spec.readLength` (X.690 8.1.2, 8.1.3, 10.1):

* `header_decode_sound`: every header the reader gives is the one the
  standard reads, and the reader has taken exactly its octets;
* `header_decode_complete`: every header the standard reads, with a tag
  number up to `u32::MAX` and a length up to `usize::MAX`, the reader
  gives;
* `header_decode_rejects`: every header the standard rejects for a reason
  other than missing octets, the reader rejects.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec Asn1HeaderSteps

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Header

/-- An octet of the translation as an octet of the spec. -/
abbrev u (b : U8) : UInt8 := UInt8.ofNat b.val

theorem u_toNat (b : U8) : (u b).toNat = b.val := by
  have : b.val < 256 := b.bv.isLt
  simp [u, Nat.mod_eq_of_lt this]

/-! ## Facts about the spec's readers -/

theorem bigEndian_append (l : List UInt8) (x : UInt8) :
    Asn1Spec.bigEndian (l ++ [x]) = Asn1Spec.bigEndian l * 256 + x.toNat := by
  simp [Asn1Spec.bigEndian, List.foldl_append]

theorem bigEndian_le_append (l : List UInt8) : ∀ (m : List UInt8),
    Asn1Spec.bigEndian l ≤ Asn1Spec.bigEndian (l ++ m) := by
  intro m
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m x ih =>
    rw [← List.append_assoc, bigEndian_append]
    omega

theorem bigEndian_lt : ∀ (l : List UInt8), Asn1Spec.bigEndian l < 256 ^ l.length := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp [Asn1Spec.bigEndian]
  | append_singleton l x ih =>
    rw [bigEndian_append]
    have : x.toNat < 256 := x.toNat_lt
    simp only [List.length_append, List.length_singleton, Nat.pow_succ]
    have : Asn1Spec.bigEndian l + 1 ≤ 256 ^ l.length := ih
    nlinarith

theorem bigEndian_ge : ∀ (l : List UInt8) (x : UInt8), x.toNat ≠ 0 →
    256 ^ l.length ≤ Asn1Spec.bigEndian (x :: l) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro x hx
    simp [Asn1Spec.bigEndian]
    omega
  | append_singleton l y ih =>
    intro x hx
    have := ih x hx
    rw [← List.cons_append, bigEndian_append]
    simp only [List.length_append, List.length_singleton, Nat.pow_succ]
    nlinarith

theorem bigEndian_map_take_lt (bs : List U8) (k : Nat) :
    Asn1Spec.bigEndian ((bs.take k).map u) < 256 ^ k := by
  have := bigEndian_lt ((bs.take k).map u)
  have hl : ((bs.take k).map u).length ≤ k := by simp
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hl)

theorem readTagNumber_ge : ∀ (l : List UInt8) (acc n : Nat) (r : List UInt8),
    Asn1Spec.readTagNumber l acc = .ok (n, r) → acc ≤ n := by
  intro l
  induction l with
  | nil => intro acc n r h; simp [Asn1Spec.readTagNumber] at h
  | cons b rest ih =>
    intro acc n r h
    simp only [Asn1Spec.readTagNumber] at h
    split at h
    · have := ih _ _ _ h
      omega
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      omega

/-! ## The length field -/

/-- What the reader shows after a length field it is partway through. -/
structure LenCont (tag : asn1.Tag) (o : Nat) (k : Nat) (taken rest : List U8)
    (g' : asn1.GetHeader) : Prop where
  short : rest.length < k → g'.out = none ∨ ∃ e, g'.out = some (.Err e)
  bad : k ≤ rest.length →
    ((taken ++ rest.take k).head?.map (·.val) = some 0 ∨
      Asn1Spec.bigEndian ((taken ++ rest.take k).map u) < 128 ∨
      Usize.max < Asn1Spec.bigEndian ((taken ++ rest.take k).map u)) →
    ∃ e, g'.out = some (.Err e)
  good : k ≤ rest.length →
    (taken ++ rest.take k).head?.map (·.val) ≠ some 0 →
    128 ≤ Asn1Spec.bigEndian ((taken ++ rest.take k).map u) →
    Asn1Spec.bigEndian ((taken ++ rest.take k).map u) ≤ Usize.max →
    ∃ m : Usize, m.val = Asn1Spec.bigEndian ((taken ++ rest.take k).map u) ∧
      g'.out = some (.Ok (.Last (asn1.Header.mk tag (.Definite m)))) ∧ g'.octets.val = o + k

theorem err_idle (tag : asn1.Tag) (number : ber.Base128) (l : ber.Length) (o : Usize)
    (e : asn1.Error) (bs : List U8) :
    bs.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
      { ghAt 3#u8 tag number l o with out := some (.Err e) } =
      ok { ghAt 3#u8 tag number l o with out := some (.Err e) } :=
  gh_idle _ rfl bs

theorem len_cont_run (tag : asn1.Tag) (number : ber.Base128) :
    ∀ (rest : List U8) (k : U8) (taken : List U8) (first : Bool) (v : Usize) (o : Usize),
      1 ≤ k.val → k.val + taken.length ≤ 126 →
      v.val = Asn1Spec.bigEndian (taken.map u) → first = taken.isEmpty →
      (∀ x, taken.head? = some x → x.val ≠ 0) → o.val + k.val < 300 →
      ∃ g', rest.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
          (ghAt 2#u8 tag number (lenAt k first v) o) = ok g' ∧
        LenCont tag o.val k.val taken rest g' := by
  intro rest
  induction rest with
  | nil =>
    intro k taken first v o hk1 hk4 hv hfirst hhead ho
    exists ghAt 2#u8 tag number (lenAt k first v) o
    refine ⟨rfl, {
      short := fun _ => Or.inl rfl
      bad := fun h _ => by simp at h; omega
      good := fun h _ _ _ => by simp at h; omega
    }⟩
  | cons b rest ih =>
    intro k taken first v o hk1 hk4 hv hfirst hhead ho
    have hroom : o.val < Usize.max := by
      have : 4294967295 ≤ Usize.max := by scalar_tac
      omega
    by_cases hz : first = true ∧ b.val = 0
    · obtain ⟨hf, hb0⟩ := hz
      have hb : b = 0#u8 := UScalar.eq_of_val_eq (by simp [hb0])
      subst hb hf
      have htaken : taken = [] := by
        cases taken with
        | nil => rfl
        | cons _ _ => simp at hfirst
      subst htaken
      have hv0 : v = 0#usize := UScalar.eq_of_val_eq (by simp [hv, Asn1Spec.bigEndian])
      subst hv0
      obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o 0#u8 _ _ hroom
        (len_padded k (by omega)) rfl
      refine ⟨_, fold_step hstep (gh_idle _ rfl rest), {
        short := fun _ => Or.inr ⟨_, rfl⟩
        bad := fun _ _ => ⟨_, rfl⟩
        good := fun _ hh _ _ => by
          exfalso; apply hh
          obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
          rw [hj]; simp
      }⟩
    · have hnz : first = true → b.val ≠ 0 := fun hf hb => hz ⟨hf, hb⟩
      have hsub : (core.num.U8.saturating_sub k 1#u8).val = k.val - 1 := by
        have hk256 : k.val < 256 := k.bv.isLt
        change (BitVec.ofNat 8 (max 0 (k.val - 1))).toNat = _
        rw [BitVec.toNat_ofNat]; simp only [Nat.zero_max]; omega
      have hds : taken ++ (b :: rest).take k.val = (taken ++ [b]) ++ rest.take (k.val - 1) := by
        obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
        rw [hj]; simp
      have hwv0 : Asn1Spec.bigEndian ((taken ++ [b]).map u) = v.val * 256 + b.val := by
        rw [List.map_append, List.map_singleton, bigEndian_append, u_toNat, hv]
      by_cases hover : Usize.max < v.val * 256 + b.val
      · have hl := len_cont_large k first v b (by omega) hnz hover
        obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o b _ _ hroom hl rfl
        refine ⟨_, fold_step hstep (gh_idle _ rfl rest), {
          short := fun _ => Or.inr ⟨_, rfl⟩
          bad := fun _ _ => ⟨_, rfl⟩
          good := fun _ _ _ h => by
            exfalso
            rw [hds] at h
            have hle := bigEndian_le_append ((taken ++ [b]).map u) ((rest.take (k.val - 1)).map u)
            rw [← List.map_append] at hle
            omega
        }⟩
      have hfit : v.val * 256 + b.val ≤ Usize.max := by omega
      obtain ⟨w, hw, hlen⟩ := len_cont k first v b (by omega) hfit hnz
      have hwv : w.val = Asn1Spec.bigEndian ((taken ++ [b]).map u) := by
        rw [hw, List.map_append, List.map_singleton, bigEndian_append, u_toNat, hv]
      have hhead' : ∀ x, (taken ++ [b]).head? = some x → x.val ≠ 0 := by
        intro x hx
        cases taken with
        | nil => simp at hx; subst hx; exact hnz (by simpa using hfirst)
        | cons y ys => simp at hx; rw [← hx]; exact hhead y (by simp)
      by_cases hk : k.val = 1
      · simp only [hk, ↓reduceIte] at hlen
        have hds1 : taken ++ (b :: rest).take k.val = taken ++ [b] := by simp [hk]
        by_cases hsmall : w.val < 128
        · simp only [hsmall, ↓reduceIte] at hlen
          obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o b _ _ hroom hlen rfl
          refine ⟨_, fold_step hstep (gh_idle _ rfl rest), {
            short := fun h => by simp at h; omega
            bad := fun _ _ => ⟨_, rfl⟩
            good := fun _ _ h _ => by rw [hds1, ← hwv] at h; omega
          }⟩
        · simp only [hsmall, ↓reduceIte] at hlen
          obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o b _ _ hroom hlen rfl
          refine ⟨_, fold_step hstep (gh_idle _ rfl rest), {
            short := fun h => by simp at h; omega
            bad := fun _ h => by
              exfalso
              rw [hds1, ← hwv] at h
              rcases h with h | h | h
              · cases taken with
                | nil => simp at h; exact hnz (by simpa using hfirst) h
                | cons y ys => simp at h; exact hhead y (by simp) h
              · omega
              · have : w.val ≤ Usize.max := by scalar_tac
                omega
            good := fun _ _ _ _ => by
              refine ⟨w, by rw [hds1, hwv], by simp [lengthAnswer], ?_⟩
              simp [ghAt, ho', hk]
          }⟩
      · simp only [hk, ↓reduceIte] at hlen
        obtain ⟨o', ho', hstep⟩ := gh_length_none tag number _ o b _ hroom hlen rfl
        have hk' : 1 ≤ (core.num.U8.saturating_sub k 1#u8).val := by omega
        obtain ⟨g', hrun, hc⟩ := ih (core.num.U8.saturating_sub k 1#u8) (taken ++ [b]) false w o'
          hk' (by simp; omega) hwv (by simp) hhead' (by omega)
        exists g'
        refine ⟨fold_step hstep hrun, {
          short := fun h => hc.short (by simp at h; omega)
          bad := fun h hb => by rw [hds, ← hsub] at hb; exact hc.bad (by simp at h; omega) hb
          good := fun h h1 h2 h3 => by
            rw [hds, ← hsub] at h1 h2 h3
            obtain ⟨m, hm, hout, hoct⟩ := hc.good (by simp at h; omega) h1 h2 h3
            refine ⟨m, by rw [hm, hds, hsub], hout, ?_⟩
            rw [hoct, ho', hsub]; omega
        }⟩

/-- Soundness witness for `LenOk`. -/
structure LenSoundOut (tag : asn1.Tag) (o : Nat) (bs : List U8) (g' : asn1.GetHeader) (h : asn1.Header) where
  n : Usize
  k : Nat
  hdrEq : h = asn1.Header.mk tag (.Definite n)
  octetsEq : g'.octets.val = o + k
  specEq : Asn1Spec.readLength (bs.map u) = .ok (n.val, (bs.drop k).map u)

/-- What the reader shows after the whole of `bs` from the start of a
length field, against `Asn1Spec.readLength`. -/
structure LenOk (tag : asn1.Tag) (o : Nat) (bs : List U8) (g' : asn1.GetHeader) : Prop where
  sound : ∀ h, g'.out = some (.Ok (.Last h)) → Nonempty (LenSoundOut tag o bs g' h)
  complete : ∀ n r, Asn1Spec.readLength (bs.map u) = .ok (n, r) → n ≤ Usize.max →
    ∃ m : Usize, m.val = n ∧ g'.out = some (.Ok (.Last (asn1.Header.mk tag (.Definite m))))
  large : ∀ n r, Asn1Spec.readLength (bs.map u) = .ok (n, r) → Usize.max < n →
    ∃ e, g'.out = some (.Err e)
  rejects : ∀ e, Asn1Spec.readLength (bs.map u) = .error e → e ≠ .truncated →
    ∃ e', g'.out = some (.Err e')

theorem head_toNat (l : List U8) :
    (l.map u).head?.map UInt8.toNat = l.head?.map (·.val) := by
  cases l <;> simp [u_toNat]

theorem readLength_long (b : U8) (bs : List U8) (K : Nat) (h1 : 128 < b.val) (h2 : b.val ≠ 255)
    (hK : K = b.val - 128) :
    Asn1Spec.readLength ((b :: bs).map u) =
      if bs.length < K then .error .truncated
      else if (bs.take K).head?.map (·.val) = some 0 ∨
          Asn1Spec.bigEndian ((bs.take K).map u) < 128 then .error .lengthNotMinimal
      else .ok (Asn1Spec.bigEndian ((bs.take K).map u), (bs.drop K).map u) := by
  have e1 : ¬ b.val < 128 := by omega
  have e2 : ¬ b.val = 128 := by omega
  simp only [List.map_cons, Asn1Spec.readLength, u_toNat, e1, e2, h2, ↓reduceIte, ← hK,
    ← List.map_take, ← List.map_drop, List.length_map, List.length_take, head_toNat]
  by_cases hl : bs.length < K
  · have : min K bs.length < K := by omega
    simp only [this, hl, ↓reduceIte]
  · have : ¬ min K bs.length < K := by omega
    simp only [this, hl, ↓reduceIte]

theorem len_run (tag : asn1.Tag) (number : ber.Base128) (bs : List U8) (o : Usize)
    (ho : o.val < 90) :
    ∃ g', bs.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
        (ghAt 2#u8 tag number (lenAt 0#u8 false 0#usize) o) = ok g' ∧ LenOk tag o.val bs g' := by
  have hmax32 : 4294967295 ≤ Usize.max := by scalar_tac
  have hroom : o.val < Usize.max := by omega
  cases bs with
  | nil =>
    exists ghAt 2#u8 tag number (lenAt 0#u8 false 0#usize) o
    refine ⟨rfl, {
      sound := fun h hh => by simp [ghAt] at hh
      complete := fun n r h _ => by simp [Asn1Spec.readLength] at h
      large := fun n r h _ => by simp [Asn1Spec.readLength] at h
      rejects := fun e h he => by simp [Asn1Spec.readLength] at h; exact absurd h.symm he
    }⟩
  | cons b bs =>
    have hb256 : b.val < 256 := b.bv.isLt
    by_cases hs : b.val < 128
    · obtain ⟨n, hn, hl⟩ := len_short b hs
      obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o b _ _ hroom hl rfl
      have hspec : Asn1Spec.readLength ((b :: bs).map u) = .ok (b.val, bs.map u) := by
        simp [Asn1Spec.readLength, u_toNat, hs]
      refine ⟨_, fold_step hstep (gh_idle _ rfl bs), {
        sound := fun h hh => by
          simp only [ghAt, lengthAnswer, Option.some.injEq,
            core.result.Result.Ok.injEq, parse.Fed.Last.injEq] at hh
          exact ⟨{ n := n, k := 1, hdrEq := hh.symm, octetsEq := by simp [ho', ghAt], specEq := by rw [hspec, hn]; simp }⟩
        complete := fun m r h _ => by
          rw [hspec] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨n, by omega, by simp [lengthAnswer]⟩
        large := fun m r h hm => by
          rw [hspec] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; omega
        rejects := fun e h _ => by rw [hspec] at h; simp at h
      }⟩
    · by_cases h128 : b.val = 128
      · have hb : b = 128#u8 := UScalar.eq_of_val_eq (by simp [h128])
        subst hb
        obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o 128#u8 _ _ hroom
          len_indefinite rfl
        have hspec : Asn1Spec.readLength ((128#u8 :: bs).map u) = .error .indefiniteLength := by
          simp [Asn1Spec.readLength, u_toNat]
        refine ⟨_, fold_step hstep (gh_idle _ rfl bs), {
          sound := fun h hh => by simp [lengthAnswer] at hh
          complete := fun m r h _ => by rw [hspec] at h; simp at h
          large := fun m r h _ => by rw [hspec] at h; simp at h
          rejects := fun _ _ _ => ⟨_, rfl⟩
        }⟩
      · by_cases h255 : b.val = 255
        · have hb : b = 255#u8 := UScalar.eq_of_val_eq (by simp [h255])
          subst hb
          obtain ⟨o', ho', hstep⟩ := gh_length_some tag number _ o 255#u8 _ _ hroom
            len_reserved rfl
          have hspec : Asn1Spec.readLength ((255#u8 :: bs).map u) = .error .lengthReserved := by
            simp [Asn1Spec.readLength, u_toNat]
          refine ⟨_, fold_step hstep (gh_idle _ rfl bs), {
            sound := fun h hh => by simp [lengthAnswer] at hh
            complete := fun m r h _ => by rw [hspec] at h; simp at h
            large := fun m r h _ => by rw [hspec] at h; simp at h
            rejects := fun _ _ _ => ⟨_, rfl⟩
          }⟩
        · have hgt : 128 < b.val := by omega
          obtain ⟨K, hK, hl⟩ := len_long b hgt (by omega)
          obtain ⟨o', ho', hstep⟩ := gh_length_none tag number _ o b _ hroom hl rfl
          obtain ⟨g', hrun, hc⟩ := len_cont_run tag number bs K [] true 0#usize o'
            (by omega) (by simp; omega) (by simp [Asn1Spec.bigEndian]) rfl (by simp) (by omega)
          have hfold := fold_step hstep hrun
          have hshort := hc.short
          have hbad := hc.bad
          have hgood := hc.good
          simp only [List.nil_append] at hbad hgood
          have hspec' := readLength_long b bs K.val hgt h255 hK
          exists g'
          refine ⟨hfold, {
            sound := fun h hh => by
              by_cases hlen : bs.length < K.val
              · rcases hshort hlen with h0 | ⟨e, he⟩
                · rw [h0] at hh; simp at hh
                · rw [he] at hh; simp at hh
              · have hlen' : K.val ≤ bs.length := by omega
                by_cases hb : (bs.take K.val).head?.map (·.val) = some 0 ∨
                    Asn1Spec.bigEndian ((bs.take K.val).map u) < 128 ∨
                    Usize.max < Asn1Spec.bigEndian ((bs.take K.val).map u)
                · obtain ⟨e, he⟩ := hbad hlen' hb
                  rw [he] at hh; simp at hh
                · simp only [not_or] at hb
                  obtain ⟨m, hm, hout, hoct⟩ := hgood hlen' hb.1 (by omega) (by omega)
                  rw [hout] at hh
                  simp only [Option.some.injEq, core.result.Result.Ok.injEq,
                    parse.Fed.Last.injEq] at hh
                  have hnb : ¬ ((bs.take K.val).head?.map (·.val) = some 0 ∨
                      Asn1Spec.bigEndian ((bs.take K.val).map u) < 128) := by
                    simp only [not_or]; exact ⟨hb.1, hb.2.1⟩
                  exact ⟨{
                    n := m, k := K.val + 1, hdrEq := hh.symm
                    octetsEq := by rw [hoct, ho']; omega
                    specEq := by rw [hspec']; simp only [hlen, hnb, ↓reduceIte, hm]; simp
                  }⟩
            complete := fun n r h hn => by
              rw [hspec'] at h
              split at h
              · simp at h
              · split at h
                · simp at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rename_i hlen hmin
                  simp only [not_or] at hmin
                  obtain ⟨m, hm, hout, _⟩ := hgood (by omega) hmin.1 (by omega) (by omega)
                  exact ⟨m, by omega, hout⟩
            large := fun n r h hn => by
              rw [hspec'] at h
              split at h
              · simp at h
              · split at h
                · simp at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rename_i hlen hmin
                  exact hbad (by omega) (by right; right; omega)
            rejects := fun e h he => by
              rw [hspec'] at h
              split at h
              · simp at h; exact absurd h.symm he
              · split at h
                · rename_i hlen hmin
                  exact hbad (by omega) (by tauto)
                · simp at h
          }⟩

/-! ## The tag number -/

theorem readTagNumber_err : ∀ (l : List UInt8) (acc : Nat) (e : Asn1Spec.Error),
    Asn1Spec.readTagNumber l acc = .error e → e = .truncated := by
  intro l
  induction l with
  | nil => intro acc e h; simp [Asn1Spec.readTagNumber] at h; exact h.symm
  | cons b rest ih =>
    intro acc e h
    simp only [Asn1Spec.readTagNumber] at h
    split at h
    · exact ih _ _ h
    · simp at h

theorem readTagNumber_suffix : ∀ (l : List U8) (acc n : Nat) (r : List UInt8),
    Asn1Spec.readTagNumber (l.map u) acc = .ok (n, r) → ∃ k, r = (l.drop k).map u := by
  intro l
  induction l with
  | nil => intro acc n r h; simp [Asn1Spec.readTagNumber] at h
  | cons b rest ih =>
    intro acc n r h
    simp only [List.map_cons, Asn1Spec.readTagNumber] at h
    split at h
    · obtain ⟨k, hk⟩ := ih _ _ _ h
      exact ⟨k + 1, by simpa using hk⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨1, by simp [h.2]⟩

/-- The length reader `Header::parser(Der)` makes. -/
abbrev L0 : ber.Length := lenAt 0#u8 false 0#usize

/-- Where the reader stands inside a high tag number: at the first digit
(`o = 1`, nothing read) or after digits whose value grows by a factor of
128 per digit, so at most five digits fit below `u32::MAX`. -/
def NumInv (v : U128) (inside : Bool) (o : Usize) (rest : List U8) : Prop :=
  v.val ≤ 4294967295 ∧ 1 ≤ o.val ∧
    (inside = false → o.val = 1 ∧ v = 0#u128 ∧ ∀ x, rest.head? = some x → x ≠ 128#u8) ∧
    (inside = true → 2 ≤ o.val ∧ 128 ^ (o.val - 2) ≤ v.val)

theorem numInv_small {v : U128} {inside : Bool} {o : Usize} {rest : List U8}
    (h : NumInv v inside o rest) : o.val ≤ 6 := by
  have hv := h.1
  have ho := h.2.1
  cases inside
  · have := (h.2.2.1 rfl).1; omega
  · have ht := h.2.2.2 rfl
    have h2 := ht.1
    have hp := ht.2
    by_contra hc
    have : 128 ^ 5 ≤ 128 ^ (o.val - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have : (128 : Nat) ^ 5 = 34359738368 := by norm_num
    omega

/-- State reached after a valid high tag number. -/
structure NumGoodOut (tag : asn1.Tag) (o : Usize) (pre : List U8) (n : Nat) (g1 : asn1.GetHeader) where
  N' : ber.Base128
  num : U32
  o' : Usize
  numVal : num.val = n
  oVal : o'.val = o.val + pre.length
  oLe : o'.val ≤ 7
  gEq : g1 = ghAt 2#u8 { tag with number := num } N' L0 o'

/-- Split of `rest` after reading a high tag number. -/
structure NumOkStep (tag : asn1.Tag) (o : Usize) (rest : List U8) (g : asn1.GetHeader)
    (n : Nat) (r : List UInt8) where
  pre : List U8
  post : List U8
  g1 : asn1.GetHeader
  splitEq : rest = pre ++ post
  remEq : r = post.map u
  run : pre.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g = ok g1
  onBad : (n < 31 ∨ 4294967295 < n) → g1.phase = 3#u8 ∧ ∃ e, g1.out = some (.Err e)
  onGood : 31 ≤ n → n ≤ 4294967295 → Nonempty (NumGoodOut tag o pre n g1)

/-- What the reader shows after the digits of a high tag number. -/
structure NumOk (tag : asn1.Tag) (v : Nat) (o : Usize) (rest : List U8)
    (g : asn1.GetHeader) : Prop where
  err : ∀ e, Asn1Spec.readTagNumber (rest.map u) v = .error e →
    ∃ g', rest.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g = ok g' ∧
      (g'.out = none ∨ ∃ e', g'.out = some (.Err e'))
  ok : ∀ n r, Asn1Spec.readTagNumber (rest.map u) v = .ok (n, r) → Nonempty (NumOkStep tag o rest g n r)

theorem num_run (tag : asn1.Tag) :
    ∀ (rest : List U8) (v : U128) (inside : Bool) (o : Usize), NumInv v inside o rest →
      NumOk tag v.val o rest (ghAt 1#u8 tag (numAt v inside) L0 o) := by
  intro rest
  induction rest with
  | nil =>
    intro v inside o _
    exact {
      err := fun _ _ => ⟨_, rfl, Or.inl rfl⟩
      ok := fun _ _ h => by simp [Asn1Spec.readTagNumber] at h
    }
  | cons b rest ih =>
    intro v inside o hinv
    have hsmall := numInv_small hinv
    obtain ⟨hv, ho1, hf, ht⟩ := hinv
    have hroom : o.val < Usize.max := by
      have : 4294967295 ≤ Usize.max := by scalar_tac
      omega
    have hpad : inside = false → b ≠ 128#u8 := fun h => (hf h).2.2 b rfl
    obtain ⟨w, hw, hstep⟩ := num_digit v inside b hv hpad
    have hb256 : b.val < 256 := b.bv.isLt
    have hspec : Asn1Spec.readTagNumber ((b :: rest).map u) v.val =
        if 128 ≤ b.val then Asn1Spec.readTagNumber (rest.map u) w.val
        else .ok (w.val, rest.map u) := by
      simp only [List.map_cons, Asn1Spec.readTagNumber, u_toNat, hw]
    by_cases hbig : w.val > 4294967295
    · simp only [hbig, ↓reduceIte] at hstep
      obtain ⟨o', ho', hst⟩ := gh_number_some tag _ L0 o b _ _ hroom hstep rfl
      have hidle := fun (l : List U8) => gh_idle (numberAnswer tag
        { numAt v inside with given := true, out := none } L0 o' (.Err .Large)) rfl l
      exact {
        err := fun _ _ => ⟨_, fold_step hst (hidle rest), Or.inr ⟨_, rfl⟩⟩
        ok := fun n r h => by
          rw [hspec] at h
          by_cases hb : 128 ≤ b.val
          · simp only [hb, ↓reduceIte] at h
            have hge := readTagNumber_ge _ _ _ _ h
            obtain ⟨k, hk⟩ := readTagNumber_suffix _ _ _ _ h
            exact ⟨{
              pre := b :: rest.take k, post := rest.drop k, g1 := _
              splitEq := by simp, remEq := hk
              run := fold_step hst (hidle _)
              onBad := fun _ => ⟨rfl, _, rfl⟩
              onGood := fun _ hn => by omega
            }⟩
          · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            exact ⟨{
              pre := [b], post := rest, g1 := _
              splitEq := rfl, remEq := h.2.symm
              run := fold_step hst (hidle [])
              onBad := fun _ => ⟨rfl, _, rfl⟩
              onGood := fun _ hn => by omega
            }⟩
      }
    · simp only [hbig, ↓reduceIte] at hstep
      by_cases hb : 128 ≤ b.val
      · simp only [hb, ↓reduceIte] at hstep
        obtain ⟨o', ho', hst⟩ := gh_number_none tag _ L0 o b _ hroom hstep rfl
        have hinv' : NumInv w true o' rest := by
          refine ⟨by omega, by omega, by simp, ?_⟩
          intro _
          cases inside
          · obtain ⟨h1, h0, _⟩ := hf rfl
            subst h0
            have hb128 := hpad rfl
            have : b.val ≠ 128 := fun e => hb128 (UScalar.eq_of_val_eq (by simp [e]))
            refine ⟨by omega, ?_⟩
            rw [ho', h1]; simp at hw ⊢; omega
          · obtain ⟨h2, hp⟩ := ht rfl
            refine ⟨by omega, ?_⟩
            rw [ho', show o.val + 1 - 2 = (o.val - 2) + 1 by omega, Nat.pow_succ]
            have := Nat.mul_le_mul_right 128 hp
            omega
        have hih := ih w true o' hinv'
        exact {
          err := fun e h => by
            rw [hspec] at h; simp only [hb, ↓reduceIte] at h
            obtain ⟨g', hrun, hout⟩ := hih.err e h
            exact ⟨g', fold_step hst hrun, hout⟩
          ok := fun n r h => by
            rw [hspec] at h; simp only [hb, ↓reduceIte] at h
            obtain ⟨st⟩ := hih.ok n r h
            exact ⟨{
              pre := b :: st.pre, post := st.post, g1 := st.g1
              splitEq := by simp [st.splitEq]
              remEq := st.remEq
              run := fold_step hst st.run
              onBad := st.onBad
              onGood := fun h1 h2 => by
                obtain ⟨gd⟩ := st.onGood h1 h2
                exact ⟨{
                  N' := gd.N', num := gd.num, o' := gd.o'
                  numVal := gd.numVal
                  oVal := by simp [gd.oVal, ho']; omega
                  oLe := gd.oLe
                  gEq := gd.gEq
                }⟩
            }⟩
        }
      · simp only [hb, ↓reduceIte] at hstep
        obtain ⟨o', ho', hst⟩ := gh_number_some tag _ L0 o b _ _ hroom hstep rfl
        exact {
          err := fun e h => by rw [hspec] at h; simp [hb] at h
          ok := fun n r h => by
            rw [hspec] at h
            simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨hn, hr⟩ := h
            exact ⟨{
              pre := [b], post := rest, g1 := _
              splitEq := rfl, remEq := hr.symm
              run := fold_step hst rfl
              onBad := fun hc => by
                have : ¬ w.val > 4294967295 := hbig
                by_cases h31 : w.val < 31
                · simp [numberAnswer, h31, ghAt]
                · exfalso; omega
              onGood := fun h1 h2 => by
                have h31 : ¬ w.val < 31 := by omega
                exact ⟨{
                  N' := { numAt w false with given := true, out := none }
                  num := UScalar.cast .U32 w
                  o' := o'
                  numVal := by
                    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
                    · omega
                    · scalar_tac
                  oVal := by simp [ho']
                  oLe := by omega
                  gEq := by simp [numberAnswer, h31, hbig]
                }⟩
            }⟩
        }

/-! ## The whole header -/

/-- Soundness witness for `HdrOk`. -/
structure HdrSoundOut (input : List U8) (g : asn1.GetHeader) (h : asn1.Header) where
  t : Asn1Spec.Tag
  c : Bool
  r1 : List UInt8
  n : Usize
  idEq : Asn1Spec.readIdentifier (input.map u) = .ok (t, c, r1)
  lenEq : Asn1Spec.readLength r1 = .ok (n.val, (input.drop g.octets.val).map u)
  tagEq : t = ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant h.tag.class).val.toNat,
    h.tag.number.val⟩
  consEq : c = h.tag.constructed
  lenDef : h.length = .Definite n

/-- Completeness witness for `HdrOk`. -/
structure HdrCompleteOut (g : asn1.GetHeader) (t : Asn1Spec.Tag) (c : Bool) (n : Nat) where
  h : asn1.Header
  m : Usize
  outEq : g.out = some (.Ok (.Last h))
  tagEq : t = ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant h.tag.class).val.toNat,
    h.tag.number.val⟩
  consEq : c = h.tag.constructed
  lenDef : h.length = .Definite m
  mVal : m.val = n

/-- What the reader shows after the whole input, against the spec's
identifier and length readers. -/
structure HdrOk (input : List U8) (g : asn1.GetHeader) : Prop where
  sound : ∀ h, g.out = some (.Ok (.Last h)) → Nonempty (HdrSoundOut input g h)
  complete : ∀ t c r1 n r2, Asn1Spec.readIdentifier (input.map u) = .ok (t, c, r1) →
    Asn1Spec.readLength r1 = .ok (n, r2) → t.number ≤ 4294967295 → n ≤ Usize.max →
    Nonempty (HdrCompleteOut g t c n)
  rejectsId : ∀ e, Asn1Spec.readIdentifier (input.map u) = .error e → e ≠ .truncated →
    ∃ e', g.out = some (.Err e')
  rejectsLen : ∀ t c r1 e, Asn1Spec.readIdentifier (input.map u) = .ok (t, c, r1) →
    Asn1Spec.readLength r1 = .error e → e ≠ .truncated → ∃ e', g.out = some (.Err e')

theorem from_len (input rest : List U8) (tag : asn1.Tag) (t : Asn1Spec.Tag) (c : Bool)
    (o : Usize) (g : asn1.GetHeader) (hsplit : input.drop o.val = rest)
    (hid : Asn1Spec.readIdentifier (input.map u) = .ok (t, c, rest.map u))
    (ht : t = ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
      tag.number.val⟩)
    (hc : c = tag.constructed) (hl : LenOk tag o.val rest g) : HdrOk input g :=
  {
    sound := fun h hh => by
      obtain ⟨hs⟩ := hl.sound h hh
      have hh' := hs.hdrEq
      exact ⟨{
        t := t, c := c, r1 := rest.map u, n := hs.n
        idEq := hid
        lenEq := by rw [hs.specEq, hs.octetsEq, ← List.drop_drop, hsplit]
        tagEq := by rw [hh']; exact ht
        consEq := by rw [hh']; exact hc
        lenDef := congrArg asn1.Header.length hh'
      }⟩
    complete := fun t' c' r1 n r2 hid' hlen _ hn => by
      rw [hid] at hid'
      simp only [Except.ok.injEq, Prod.mk.injEq] at hid'
      obtain ⟨rfl, rfl, rfl⟩ := hid'
      obtain ⟨m, hm, hout⟩ := hl.complete n r2 hlen hn
      exact ⟨{ h := asn1.Header.mk tag (.Definite m), m := m, outEq := hout, tagEq := ht, consEq := hc, lenDef := rfl, mVal := hm }⟩
    rejectsId := fun e he _ => by rw [hid] at he; simp at he
    rejectsLen := fun t' c' r1 e hid' hlen he => by
      rw [hid] at hid'
      simp only [Except.ok.injEq, Prod.mk.injEq] at hid'
      obtain ⟨rfl, rfl, rfl⟩ := hid'
      exact hl.rejects e hlen he
  }

theorem form_bit (b : U8) : (b.val / 32 % 2 == 1) = decide (b.val / 32 % 2 = 1) := by
  by_cases h : b.val / 32 % 2 = 1 <;> simp [h]

/-- The DER header reader from its start, against the spec's readers. -/
theorem header_run (input : List U8) :
    ∃ g, input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
        (ghAt 0#u8 (asn1.Tag.mk .Universal false 0#u32) (numAt 0#u128 false) L0 0#usize) = ok g ∧
      HdrOk input g := by
  cases input with
  | nil =>
    exists ghAt 0#u8 (asn1.Tag.mk .Universal false 0#u32) (numAt 0#u128 false) L0 0#usize
    refine ⟨rfl, {
      sound := fun h hh => by simp [ghAt] at hh
      complete := fun t c r1 n r2 h _ _ _ => by simp [Asn1Spec.readIdentifier] at h
      rejectsId := fun e h he => by simp [Asn1Spec.readIdentifier] at h; exact absurd h.symm he
      rejectsLen := fun t c r1 e h _ _ => by simp [Asn1Spec.readIdentifier] at h
    }⟩
  | cons b rest =>
    have hroom : (0#usize : Usize).val < Usize.max := by scalar_tac
    obtain ⟨h1⟩ := gh_first (asn1.Tag.mk .Universal false 0#u32)
      (numAt 0#u128 false) L0 0#usize b hroom
    let o1 := h1.o'
    let num := h1.num
    have ho1' : o1.val = 1 := by simpa [o1] using h1.oVal
    have hnum : num.val = b.val % 32 := h1.numVal
    have hfirst := h1.call
    have hb256 : b.val < 256 := b.bv.isLt
    let tag : asn1.Tag := asn1.Tag.mk (classOf b) (decide (b.val / 32 % 2 = 1)) num
    have hcls : Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat =
        Asn1Spec.TagClass.ofBits (b.val / 64) := by
      simp only [tag, classOf_discriminant]
    by_cases hlong : b.val % 32 = 31
    · simp only [hlong, ↓reduceIte] at hfirst
      have hidl : ¬ b.val % 32 < 31 := by omega
      cases rest with
      | nil =>
        refine ⟨_, fold_step hfirst rfl, {
          sound := fun h hh => by simp [ghAt] at hh
          complete := fun t c r1 n r2 h _ _ _ => by simp [Asn1Spec.readIdentifier, hidl, u_toNat] at h
          rejectsId := fun e h he => by
            simp [Asn1Spec.readIdentifier, hidl, u_toNat] at h; exact absurd h.symm he
          rejectsLen := fun t c r1 e h _ _ => by simp [Asn1Spec.readIdentifier, hidl, u_toNat] at h
        }⟩
      | cons s rest2 =>
        have hs256 : s.val < 256 := s.bv.isLt
        by_cases hs0 : s.val % 128 = 0
        · have hspec : Asn1Spec.readIdentifier ((b :: s :: rest2).map u) =
              .error .tagNumberNotMinimal := by
            simp [Asn1Spec.readIdentifier, hidl, u_toNat, hs0, Nat.not_lt.mp hidl]
          have herr : ∃ g, (s :: rest2).foldlM
              asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
              (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok g ∧ ∃ e, g.out = some (.Err e) := by
            have hroom1 : o1.val < Usize.max := by
              have : 4294967295 ≤ Usize.max := by scalar_tac
              omega
            rcases (by omega : s.val = 0 ∨ s.val = 128) with h0 | h128
            · have hs : s = 0#u8 := UScalar.eq_of_val_eq (by simp [h0])
              subst hs
              obtain ⟨w, hw, hd⟩ := num_digit 0#u128 false 0#u8 (by simp) (by decide)
              have hw0 : w.val = 0 := by simp at hw; exact hw
              have hnb : ¬ w.val > 4294967295 := by omega
              have hnc : ¬ 128 ≤ (0#u8 : U8).val := by simp
              simp only [hnb, hnc, ↓reduceIte] at hd
              obtain ⟨o', _, hst⟩ := gh_number_some tag _ L0 o1 0#u8 _ _ hroom1 hd rfl
              have h31 : w.val < 31 := by omega
              refine ⟨_, fold_step hst (gh_idle _ (by simp [numberAnswer, h31, ghAt]) rest2), ?_⟩
              exact ⟨.Tag, by simp [numberAnswer, h31, ghAt]⟩
            · have hs : s = 128#u8 := UScalar.eq_of_val_eq (by simp [h128])
              subst hs
              obtain ⟨o', _, hst⟩ := gh_number_some tag _ L0 o1 128#u8 _ _ hroom1 num_padded rfl
              exact ⟨_, fold_step hst (gh_idle _ rfl rest2), .Tag, rfl⟩
          obtain ⟨g, hg, e, he⟩ := herr
          exists g
          refine ⟨fold_step hfirst hg, {
            sound := fun h hh => by rw [he] at hh; simp at hh
            complete := fun t c r1 n r2 h _ _ _ => by rw [hspec] at h; simp at h
            rejectsId := fun _ _ _ => ⟨e, he⟩
            rejectsLen := fun t c r1 e h _ _ => by rw [hspec] at h; simp at h
          }⟩
        · have hinv : NumInv 0#u128 false o1 (s :: rest2) := by
            refine ⟨by simp, by omega, ?_, by simp⟩
            intro _
            refine ⟨ho1', rfl, ?_⟩
            intro x hx; simp at hx; subst hx; intro he; subst he; simp at hs0
          have hnum_ok := num_run tag (s :: rest2) 0#u128 false o1 hinv
          have hidspec : Asn1Spec.readIdentifier ((b :: s :: rest2).map u) =
              match Asn1Spec.readTagNumber ((s :: rest2).map u) 0 with
              | .error e => .error e
              | .ok (n, r) => if n ≤ 30 then .error .highTagFormForLowNumber
                else .ok (⟨Asn1Spec.TagClass.ofBits (b.val / 64), n⟩,
                  b.val / 32 % 2 == 1, r) := by
            have h1 : ¬ (u b).toNat % 32 < 31 := by rw [u_toNat]; exact hidl
            have h2 : ¬ (u s).toNat % 128 = 0 := by rw [u_toNat]; exact hs0
            simp only [List.map_cons, Asn1Spec.readIdentifier, u_toNat, hidl, hs0, ↓reduceIte]
            rfl
          simp only [show (0#u128 : U128).val = 0 by simp] at hnum_ok
          cases htn : Asn1Spec.readTagNumber ((s :: rest2).map u) 0 with
          | error e =>
            have he := readTagNumber_err _ _ _ htn
            obtain ⟨g, hg, hout⟩ := hnum_ok.err e htn
            rw [htn] at hidspec
            exists g
            refine ⟨fold_step hfirst hg, {
              sound := fun h hh => by
                rcases hout with h0 | ⟨e', he'⟩
                · rw [h0] at hh; simp at hh
                · rw [he'] at hh; simp at hh
              complete := fun t c r1 n r2 h _ _ _ => by rw [hidspec] at h; simp at h
              rejectsId := fun e' h he' => by
                rw [hidspec] at h
                simp only [reduceCtorEq, Except.error.injEq] at h
                exact absurd (h ▸ he) he'
              rejectsLen := fun t c r1 e' h _ _ => by rw [hidspec] at h; simp at h
            }⟩
          | ok p =>
            obtain ⟨n, r⟩ := p
            rw [htn] at hidspec
            obtain ⟨st⟩ := hnum_ok.ok n r htn
            by_cases hlow : n ≤ 30
            · simp only [hlow, ↓reduceIte] at hidspec
              obtain ⟨h3, e, he⟩ := st.onBad (Or.inl (by omega))
              have hfold1 : (st.pre ++ st.post).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                  (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok st.g1 := by
                rw [List.foldlM_append, st.run, bind_tc_ok]; exact gh_idle st.g1 h3 st.post
              have hall : (s :: rest2).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                  (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok st.g1 :=
                (congrArg (fun l => l.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                    (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1)) st.splitEq).trans hfold1
              exists st.g1
              refine ⟨fold_step hfirst hall, {
                sound := fun h hh => by rw [he] at hh; simp at hh
                complete := fun t c r1 n r2 h _ _ _ => by rw [hidspec] at h; simp at h
                rejectsId := fun _ _ _ => ⟨e, he⟩
                rejectsLen := fun t c r1 e h _ _ => by rw [hidspec] at h; simp at h
              }⟩
            · simp only [hlow, ↓reduceIte] at hidspec
              by_cases hhuge : 4294967295 < n
              · obtain ⟨h3, e, he⟩ := st.onBad (Or.inr hhuge)
                have hfold2 : (st.pre ++ st.post).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                    (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok st.g1 := by
                  rw [List.foldlM_append, st.run, bind_tc_ok]; exact gh_idle st.g1 h3 st.post
                have hall : (s :: rest2).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                    (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok st.g1 :=
                  (congrArg (fun l => l.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                      (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1)) st.splitEq).trans hfold2
                exists st.g1
                refine ⟨fold_step hfirst hall, {
                  sound := fun h hh => by rw [he] at hh; simp at hh
                  complete := fun t c r1 n' r2 h _ ht _ => by
                    rw [hidspec] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rw [← h.1] at ht; simp at ht; omega
                  rejectsId := fun e' h _ => by rw [hidspec] at h; simp at h
                  rejectsLen := fun _ _ _ _ _ _ _ => ⟨e, he⟩
                }⟩
              · obtain ⟨gd⟩ := st.onGood (by omega) (by omega)
                have hrun1 := st.run; rw [gd.gEq] at hrun1
                obtain ⟨g, hg, hlen⟩ := len_run { tag with number := gd.num } gd.N' st.post gd.o'
                  (by have := gd.oLe; omega)
                have hfold3 : (st.pre ++ st.post).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                    (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok g := by
                  rw [List.foldlM_append, hrun1, bind_tc_ok]; exact hg
                have hall : (s :: rest2).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                    (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1) = ok g :=
                  (congrArg (fun l => l.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
                      (ghAt 1#u8 tag (numAt 0#u128 false) L0 o1)) st.splitEq).trans hfold3
                refine ⟨g, fold_step hfirst hall, from_len (b :: s :: rest2) st.post _
                  ⟨Asn1Spec.TagClass.ofBits (b.val / 64), n⟩ (b.val / 32 % 2 == 1) gd.o' g
                  ?_ ?_ ?_ ?_ hlen⟩
                · exact (congrArg (fun l => (b :: l).drop gd.o'.val) st.splitEq).trans (by
                    rw [gd.oVal, ho1']; simp [List.drop_append])
                · exact hidspec.trans (congrArg (fun r' => Except.ok
                    ((⟨Asn1Spec.TagClass.ofBits (b.val / 64), n⟩ : Asn1Spec.Tag),
                      b.val / 32 % 2 == 1, r')) st.remEq)
                · simp only [gd.numVal]; congr 1; exact hcls.symm
                · exact form_bit b
    · simp only [hlong, ↓reduceIte] at hfirst
      obtain ⟨g, hg, hlen⟩ := len_run tag (numAt 0#u128 false) rest o1 (by omega)
      have hid : Asn1Spec.readIdentifier ((b :: rest).map u) =
          .ok (⟨Asn1Spec.TagClass.ofBits (b.val / 64), b.val % 32⟩,
            b.val / 32 % 2 == 1, rest.map u) := by
        have h1 : b.val % 32 < 31 := by omega
        simp only [List.map_cons, Asn1Spec.readIdentifier, u_toNat, h1, ↓reduceIte]
      refine ⟨g, fold_step hfirst hg, from_len (b :: rest) rest tag _ _ o1 g ?_ hid ?_ ?_ hlen⟩
      · rw [ho1']; rfl
      · simp only [tag, hnum]; congr 1; exact hcls.symm
      · exact form_bit b

theorem run_der (input : List U8) :
    (do let p ← asn1.Header.parser .Der
        input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte p) =
      input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte
        (ghAt 0#u8 (asn1.Tag.mk .Universal false 0#u32) (numAt 0#u128 false) L0 0#usize) := by
  simp only [parser_der, bind_tc_ok, bind_ok]

theorem next_eq (s : asn1.GetHeader) :
    asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
      ok (s.out, { s with out := none }) := rfl

/-! ## The top theorems -/

/-- X.690 8.1.2, 8.1.3, 10.1, receiver side. Whatever header the translated
DER reader gives after the octets `input` is the identifier and length
`Asn1Spec.readIdentifier` and `Asn1Spec.readLength` read from them, and the
octets after the header are exactly those the reader has not counted. -/
theorem header_decode_sound (input : List U8) (s s' : asn1.GetHeader) (h : asn1.Header)
    (hrun : (do let p ← asn1.Header.parser .Der
                input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte p) = ok s)
    (hnext : asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
      ok (some (.Ok (.Last h)), s')) :
    ∃ t c r1 n, Asn1Spec.readIdentifier (input.map fun b => UInt8.ofNat b.val) = .ok (t, c, r1) ∧
      Asn1Spec.readLength r1 = .ok (n, (input.drop s.octets.val).map fun b => UInt8.ofNat b.val) ∧
      t = ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant h.tag.class).val.toNat,
        h.tag.number.val⟩ ∧
      c = h.tag.constructed ∧ ∃ m : Usize, h.length = .Definite m ∧ m.val = n := by
  obtain ⟨g, hg, hok⟩ := header_run input
  rw [run_der, hg] at hrun
  simp only [ok.injEq] at hrun
  subst hrun
  rw [next_eq] at hnext
  simp only [ok.injEq, Prod.mk.injEq] at hnext
  obtain ⟨hs⟩ := hok.sound h hnext.1
  exists hs.t, hs.c, hs.r1, hs.n.val
  have h1 := hs.idEq; have h2 := hs.lenEq; have h3 := hs.tagEq; have h4 := hs.consEq
  have h5 : ∃ m : Usize, h.length = .Definite m ∧ m.val = hs.n.val := ⟨hs.n, hs.lenDef, rfl⟩
  tauto

/-- X.690 8.1.2, 8.1.3, 10.1, receiver side. Every identifier and length
`Asn1Spec.readIdentifier` and `Asn1Spec.readLength` read, with a tag number
up to `u32::MAX` and a length up to `usize::MAX`, the translated DER reader
gives, having taken exactly the header's octets. -/
theorem header_decode_complete (input : List U8) (t : Asn1Spec.Tag) (c : Bool)
    (r1 r2 : List UInt8) (n : Nat)
    (hid : Asn1Spec.readIdentifier (input.map fun b => UInt8.ofNat b.val) = .ok (t, c, r1))
    (hlen : Asn1Spec.readLength r1 = .ok (n, r2))
    (ht : t.number ≤ 4294967295) (hn : n ≤ Usize.max) :
    ∃ s s' : asn1.GetHeader, ∃ h : asn1.Header,
      (do let p ← asn1.Header.parser .Der
          input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
        ok (some (.Ok (.Last h)), s') ∧
      t = ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant h.tag.class).val.toNat,
        h.tag.number.val⟩ ∧
      c = h.tag.constructed ∧ (∃ m : Usize, h.length = .Definite m ∧ m.val = n) ∧
      (input.drop s.octets.val).map (fun b => UInt8.ofNat b.val) = r2 := by
  obtain ⟨g, hg, hok⟩ := header_run input
  obtain ⟨hc⟩ := hok.complete t c r1 n r2 hid hlen ht hn
  obtain ⟨hs⟩ := hok.sound hc.h hc.outEq
  have hid2 := hs.idEq
  have hlen2 := hs.lenEq
  rw [hid] at hid2
  simp only [Except.ok.injEq, Prod.mk.injEq] at hid2
  obtain ⟨_, _, rfl⟩ := hid2
  rw [hlen] at hlen2
  simp only [Except.ok.injEq, Prod.mk.injEq] at hlen2
  refine ⟨g, { g with out := none }, hc.h, ?_⟩
  have h1 : (asn1.Header.parser .Der >>= fun p =>
      input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte p) = ok g :=
    (run_der input).trans hg
  have h2 : asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next g =
      ok (some (.Ok (.Last hc.h)), { g with out := none }) := by
    rw [next_eq, hc.outEq]
  have h3 := hc.tagEq
  have h4 := hc.consEq
  have h5 : ∃ m : Usize, hc.h.length = .Definite m ∧ m.val = n := ⟨hc.m, hc.lenDef, hc.mVal⟩
  have h6 : (input.drop g.octets.val).map (fun b => UInt8.ofNat b.val) = r2 := hlen2.2.symm
  tauto

/-- X.690 8.1.2.2, 8.1.2.4.2 c), 8.1.3.5 c), 10.1, receiver side. When
`Asn1Spec.readIdentifier` or `Asn1Spec.readLength` rejects the octets for
any reason but missing octets (a high tag number with a leading zero digit
or for a number below 31, an indefinite length, the reserved length octet,
a length not in the fewest octets), the translated DER reader rejects them. -/
theorem header_decode_rejects (input : List U8) (e : Asn1Spec.Error)
    (he : e ≠ .truncated)
    (hbad : Asn1Spec.readIdentifier (input.map fun b => UInt8.ofNat b.val) = .error e ∨
      ∃ t c r1, Asn1Spec.readIdentifier (input.map fun b => UInt8.ofNat b.val) = .ok (t, c, r1) ∧
        Asn1Spec.readLength r1 = .error e) :
    ∃ s s' : asn1.GetHeader, ∃ err : asn1.Error,
      (do let p ← asn1.Header.parser .Der
          input.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
        ok (some (.Err err), s') := by
  obtain ⟨g, hg, hok⟩ := header_run input
  have hout : ∃ e', g.out = some (.Err e') := by
    rcases hbad with h | ⟨t, c, r1, hpair⟩
    · exact hok.rejectsId e h he
    · exact hok.rejectsLen t c r1 e hpair.1 hpair.2 he
  obtain ⟨e', he'⟩ := hout
  exists g, { g with out := none }, e'
  exact ⟨by rw [run_der, hg], by rw [next_eq, he']⟩

#print axioms header_decode_sound
#print axioms header_decode_complete
#print axioms header_decode_rejects

end Asn1Header
