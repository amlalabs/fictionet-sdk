import KdfProofs.Lemmas.Crypto

/-! # The TLS 1.3 key schedule, over the translation

Theorems about the Aeneas translation of `crypto/kdf/src/tls13.rs`, one per
translated function, for every input. Each function is `CryptoSpec`'s
function of the same name (RFC 8446 section 7 and 4.4.4) for every hash
that meets `HashHyp`, and refuses exactly where it says it does.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec

variable {Hty σ : Type}

/-! ## The labels -/

theorem derived_val : fictionet_kdf.tls13.DERIVED.val = ascii "derived" := by decide +kernel
theorem traffic_upd_val : fictionet_kdf.tls13.TRAFFIC_UPD.val = ascii "traffic upd" := by decide +kernel
theorem key_val : fictionet_kdf.tls13.KEY.val = ascii "key" := by decide +kernel
theorem iv_val : fictionet_kdf.tls13.IV.val = ascii "iv" := by decide +kernel
theorem exporter_val : fictionet_kdf.tls13.EXPORTER.val = ascii "exporter" := by decide +kernel
theorem finished_val : fictionet_kdf.tls13.FINISHED.val = ascii "finished" := by decide +kernel

/-- The spec's name for each Derive-Secret label. -/
def labelOf : fictionet_kdf.tls13.ScheduleLabel → ScheduleLabel
  | .ExtBinder => .extBinder
  | .ResBinder => .resBinder
  | .ClientEarlyTraffic => .clientEarlyTraffic
  | .EarlyExporter => .earlyExporter
  | .ClientHandshakeTraffic => .clientHandshakeTraffic
  | .ServerHandshakeTraffic => .serverHandshakeTraffic
  | .ClientApplicationTraffic => .clientApplicationTraffic
  | .ServerApplicationTraffic => .serverApplicationTraffic
  | .ExporterMaster => .exporterMaster
  | .ResumptionMaster => .resumptionMaster

/-- `span`: where each label's text is in `SCHEDULE_LABELS`. -/
theorem span_spec (l : fictionet_kdf.tls13.ScheduleLabel) :
    fictionet_kdf.tls13.ScheduleLabel.span l ⦃ p =>
      p.1.val + p.2.val ≤ 111 ∧ 1 ≤ p.2.val ∧ p.2.val ≤ 249 ∧
      fictionet_kdf.tls13.SCHEDULE_LABELS.val.slice p.1.val (p.1.val + p.2.val) = (labelOf l).text ⦄ := by
  cases l <;> simp only [fictionet_kdf.tls13.ScheduleLabel.span, labelOf, ScheduleLabel.text,
    WP.spec_ok] <;> refine ⟨by decide, by decide, by decide, by decide +kernel⟩

attribute [step] span_spec

/-! ## The functions -/

section Schedule

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

theorem expandLabelOk_of (H : HashFn) (label context : Wire.Bytes) (l : Nat)
    (h1 : 1 ≤ label.length) (h2 : label.length ≤ 249) (h3 : context.length ≤ 255)
    (h4 : l < 2 ^ 16) (h5 : l ≤ 255 * H.outLen) : ExpandLabelOk H label context l :=
  ⟨⟨h1, h2, h3, h4⟩, h5⟩

/-- A buffer of `MAX_BLOCK` octets whose first `i` octets a call filled, read
back. -/
theorem read_back (a : Array U8 128#usize) (i : Usize) (hi : i.val ≤ 128) (s1 : Slice U8)
    (hs1 : s1.val.length = i.val) (back : Slice U8 → Array U8 128#usize)
    (hback : ∀ s', (back s').val = a.val.setSlice! 0 s'.val) :
    ((back s1).to_slice.val).slice 0 i.val = s1.val := by
  rw [Array.val_to_slice, hback, setSlice_eq _ _ _ (by simp; omega), slice_zero]
  simp only [List.take_zero, List.nil_append]
  exact List.take_left' hs1

/-- The `out.len() != H::OUT` test. -/
theorem bne_len (out : Slice U8) (i : Usize) (n : Nat) (hi : i.val = n) :
    (out.len != i) = true ↔ out.val.length ≠ n := by
  rw [bne_iff_ne, ne_eq, ne_eq, ← hi]
  constructor
  · intro h1 h2; apply h1; apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact h2
  · intro h1 h2; apply h1; rw [← h2, Slice.len_val]

theorem length_of_array (n : Usize) (a : Array U8 n) : a.to_slice.val.length = n.val := by
  rw [Array.val_to_slice]; exact a.property

/-- `empty_hash`: Hash(""), the digest of no octets. -/
theorem empty_hash_spec (h : HashHyp inst I H) (out : Slice U8)
    (hout : out.val.length = H.outLen) :
    fictionet_kdf.tls13.empty_hash inst out ⦃ r => r.val = H.digest [] ⦄ := by
  have hs := h.start_spec'
  have hf := h.finish_spec'
  unfold fictionet_kdf.tls13.empty_hash
  step* by scalar_tac
  rw [r_post, state_post]
  simpa [absorbed] using h.take_digest _ (parts := []) rfl (by simp [Fits])

attribute [step] empty_hash_spec

/-- `derive_secret`: Derive-Secret(Secret, Label, Messages) (RFC 8446 7.1),
with the transcript hash given; refused unless the output has Hash.length
octets and the label and context fit HkdfLabel. -/
theorem derive_secret_spec (h : HashHyp inst I H) (secret label th out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.derive_secret inst secret label th out ⦃ r =>
      Answers (out.val.length = H.outLen ∧ ExpandLabelOk H label.val th.val H.outLen)
        (deriveSecret H secret.val label.val th.val) r ⦄ := by
  have ho := h.out_spec
  unfold fictionet_kdf.tls13.derive_secret
  step as ⟨i, hi⟩
  split
  · rename_i hne
    have hne' : out.val.length ≠ H.outLen := (bne_len out i _ hi).mp hne
    simp [Answers, hne']
  · rename_i heq
    have heq' : out.val.length = H.outLen := by
      by_contra hc; exact heq ((bne_len out i _ hi).mpr hc)
    apply WP.spec_mono (expand_label_spec h secret label th out hs)
    intro r hr
    rw [heq'] at hr
    exact ⟨fun hok => hr.1 hok.2, fun hnok => hr.2 (fun x => hnok ⟨heq', x⟩)⟩

attribute [step] derive_secret_spec

/-- `early_secret`: HKDF-Extract(0, PSK), or HKDF-Extract(0, 0) without a PSK
(RFC 8446 7.1). -/
theorem early_secret_spec (h : HashHyp inst I H) (psk : Option (Slice U8)) (out : Slice U8)
    (hpsk : ∀ p ∈ psk, p.val.length ≤ sliceMax) (hout : out.val.length = H.outLen) :
    fictionet_kdf.tls13.early_secret inst psk out ⦃ r =>
      r.val = earlySecret H (psk.map (·.val)) ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hz : ∀ z : Slice U8, z.val = zeros H.outLen → z.val.length ≤ sliceMax := by
    intro z hz; rw [hz]; exact fits_short (by simp; omega)
  unfold fictionet_kdf.tls13.early_secret
  cases psk with
  | none =>
    simp only
    step as ⟨i, hi⟩
    step as ⟨z, hz1, hz2⟩ by scalar_tac
    step as ⟨z', hz1', hz2'⟩ by scalar_tac
    have hzv : z.val = zeros H.outLen := by
      rw [hz1, Array.val_to_slice, Array.repeat_val, hi]; exact zeros_slice _ _ (by simp; omega)
    have hzv' : z'.val = zeros H.outLen := by
      rw [hz1', Array.val_to_slice, Array.repeat_val, hi]; exact zeros_slice _ _ (by simp; omega)
    step with hkdf_extract_spec h (some z) z' out (by simpa using hz z hzv) (hz z' hzv') hout
      as ⟨r, hr⟩
    rw [hr]; simp only [Option.map_some]; rw [hzv, hzv']
    simp [earlySecret, secretOrZero]
  | some p =>
    simp only
    step as ⟨i, hi⟩
    step as ⟨z, hz1, hz2⟩ by scalar_tac
    have hzv : z.val = zeros H.outLen := by
      rw [hz1, Array.val_to_slice, Array.repeat_val, hi]; exact zeros_slice _ _ (by simp; omega)
    step with hkdf_extract_spec h (some z) p out (by simpa using hz z hzv) (hpsk p rfl) hout
      as ⟨r, hr⟩
    rw [hr]; simp only [Option.map_some]; rw [hzv]
    simp [earlySecret, secretOrZero]

/-- `derived_salt`: Derive-Secret(Secret, "derived", "") (RFC 8446 7.1);
refused unless the output has Hash.length octets. -/
theorem derived_salt_spec (h : HashHyp inst I H) (secret out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.derived_salt inst secret out ⦃ r =>
      Answers (out.val.length = H.outLen) (derivedSalt H secret.val) r ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.tls13.derived_salt
  step as ⟨i, hi⟩
  step as ⟨s, back, hs1, hs2, hback⟩
  step with empty_hash_spec h s (by have := hs2; simp only [Slice.length] at this; omega)
    as ⟨e, he⟩
  step as ⟨d, hd⟩
  step as ⟨e', he1, he2⟩
  have he'v : e'.val = H.digest [] := by
    rw [he1, read_back _ _ (by omega) e (by rw [he, hlen, hi]) back hback, he]
  apply WP.spec_mono (derive_secret_spec h secret d e' out hs)
  intro r hr
  have hdv : d.val = ascii "derived" := by rw [hd, Array.val_to_slice, derived_val]
  have hdl : d.val.length = 7 := by rw [hd, length_of_array]; rfl
  rw [hdv, he'v] at hr
  have hok : ExpandLabelOk H (ascii "derived") (H.digest []) H.outLen :=
    expandLabelOk_of H _ _ _ (by rw [← hdv]; omega) (by rw [← hdv]; omega)
      (by rw [hlen]; omega) (by omega) (by omega)
  refine ⟨fun hl => hr.1 ⟨hl, hok⟩, fun hnl => hr.2 (fun x => hnl x.1)⟩

attribute [step] derived_salt_spec

/-- `handshake_secret`: HKDF-Extract(Derive-Secret(Early Secret, "derived", ""),
(EC)DHE), the 0-value without (EC)DHE (RFC 8446 7.1). -/
theorem handshake_secret_spec (h : HashHyp inst I H) (early : Slice U8) (dhe : Option (Slice U8))
    (out : Slice U8) (he : early.val.length ≤ sliceMax) (hd : ∀ d ∈ dhe, d.val.length ≤ sliceMax)
    (hout : out.val.length = H.outLen) :
    fictionet_kdf.tls13.handshake_secret inst early dhe out ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = handshakeSecret H early.val (dhe.map (·.val)) ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.tls13.handshake_secret
  step as ⟨i, hi⟩
  step as ⟨s, back, hs1, hs2, hback⟩
  have hsl : s.val.length = H.outLen := by have := hs2; simp only [Slice.length] at this; omega
  apply WP.spec_bind (derived_salt_spec h early s he)
  rintro ⟨r, s1⟩ hr
  obtain ⟨hr1, hr2⟩ := hr.1 hsl
  simp only at hr1 hr2
  rw [hr1]
  have hsalt : ∀ s2 : Slice U8, s2.val = ((back s1).to_slice.val).slice 0 i.val →
      s2.val = derivedSalt H early.val := by
    intro s2 h2
    rw [h2, read_back _ _ (by omega) s1 (by rw [hr2, derivedSalt, length_deriveSecret h.valid, hi])
      back hback, hr2]
  have hsaltl : (derivedSalt H early.val).length ≤ sliceMax := by
    rw [derivedSalt, length_deriveSecret h.valid]
    have := sliceMax_ge
    omega
  cases dhe with
  | none =>
    simp only
    step as ⟨s2, hs21, hs22⟩
    step as ⟨z, hz1, hz2⟩ by scalar_tac
    have hzv : z.val = zeros H.outLen := by
      rw [hz1, Array.val_to_slice, Array.repeat_val, hi]; exact zeros_slice _ _ (by simp; omega)
    have hs2v := hsalt s2 hs21
    step with hkdf_extract_spec h (some s2) z out (by simpa [hs2v] using hsaltl)
      (by rw [hzv]; exact fits_short (by simp; omega)) hout as ⟨o, hoo⟩
    rw [hoo]; simp only [Option.map_some]; rw [hs2v, hzv]
    simp [handshakeSecret, secretOrZero]
  | some d =>
    simp only
    step as ⟨s2, hs21, hs22⟩
    have hs2v := hsalt s2 hs21
    step with hkdf_extract_spec h (some s2) d out (by simpa [hs2v] using hsaltl) (hd d rfl) hout
      as ⟨o, hoo⟩
    rw [hoo]; simp only [Option.map_some]; rw [hs2v]
    simp [handshakeSecret, secretOrZero]

/-- `master_secret`: HKDF-Extract(Derive-Secret(Handshake Secret, "derived",
""), 0) (RFC 8446 7.1). -/
theorem master_secret_spec (h : HashHyp inst I H) (hs : Slice U8) (out : Slice U8)
    (hsl : hs.val.length ≤ sliceMax) (hout : out.val.length = H.outLen) :
    fictionet_kdf.tls13.master_secret inst hs out ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = masterSecret H hs.val ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.tls13.master_secret
  step as ⟨i, hi⟩
  step as ⟨s, back, hs1, hs2, hback⟩
  have hsl' : s.val.length = H.outLen := by have := hs2; simp only [Slice.length] at this; omega
  apply WP.spec_bind (derived_salt_spec h hs s hsl)
  rintro ⟨r, s1⟩ hr
  obtain ⟨hr1, hr2⟩ := hr.1 hsl'
  simp only at hr1 hr2
  rw [hr1]
  step as ⟨s2, hs21, hs22⟩
  step as ⟨z, hz1, hz2⟩
  have hzv : z.val = zeros H.outLen := by
    rw [hz1, Array.val_to_slice, Array.repeat_val, hi]; exact zeros_slice _ _ (by simp; omega)
  have hs2v : s2.val = derivedSalt H hs.val := by
    rw [hs21, read_back _ _ (by omega) s1 (by rw [hr2, derivedSalt, length_deriveSecret h.valid, hi])
      back hback, hr2]
  step with hkdf_extract_spec h (some s2) z out
    (by simp [hs2v, derivedSalt, length_deriveSecret h.valid]; have := sliceMax_ge; omega)
    (by rw [hzv]; exact fits_short (by simp; omega)) hout as ⟨o, hoo⟩
  rw [hoo]; simp only [Option.map_some]; rw [hs2v, hzv]
  simp [masterSecret]

/-- `schedule_secret`: Derive-Secret with the label's text (RFC 8446 7.1);
refused unless the output has Hash.length octets and the transcript hash at
most 255. -/
theorem schedule_secret_spec (h : HashHyp inst I H) (secret : Slice U8)
    (l : fictionet_kdf.tls13.ScheduleLabel) (th out : Slice U8) (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.schedule_secret inst secret l th out ⦃ r =>
      Answers (out.val.length = H.outLen ∧ th.val.length ≤ 255)
        (scheduleSecret H secret.val (labelOf l) th.val) r ⦄ := by
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  unfold fictionet_kdf.tls13.schedule_secret
  step as ⟨st, len, hsp1, hsp2, hsp3, hsp4⟩
  step as ⟨e, he⟩
  step as ⟨lab, hlab1, hlab2⟩
  apply WP.spec_mono (derive_secret_spec h secret lab th out hs)
  intro r hr
  have hlv : lab.val = (labelOf l).text := by
    rw [hlab1, Array.val_to_slice, he, hsp4]
  rw [hlv] at hr
  have hll : (labelOf l).text.length = len.val := by
    rw [← hlv, hlab1, Array.val_to_slice, List.slice, List.length_take, List.length_drop, he]
    simp; omega
  refine ⟨fun hok => hr.1 ⟨hok.1, expandLabelOk_of H _ _ _ (by omega) (by omega) hok.2
      (by omega) (by omega)⟩,
    fun hnok => hr.2 (fun x => hnok ⟨x.1, x.2.1.2.2.1⟩)⟩

/-- `next_traffic_secret`: HKDF-Expand-Label(Secret, "traffic upd", "",
Hash.length) (RFC 8446 7.2); refused unless the output has Hash.length
octets. -/
theorem next_traffic_secret_spec (h : HashHyp inst I H) (secret out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.next_traffic_secret inst secret out ⦃ r =>
      Answers (out.val.length = H.outLen) (nextTrafficSecret H secret.val) r ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  unfold fictionet_kdf.tls13.next_traffic_secret
  step as ⟨i, hi⟩
  split
  · rename_i hne
    have hne' : out.val.length ≠ H.outLen := (bne_len out i _ hi).mp hne
    simp [Answers, hne']
  · rename_i heq
    have heq' : out.val.length = H.outLen := by
      by_contra hc; exact heq ((bne_len out i _ hi).mpr hc)
    step as ⟨lab, hlab⟩
    step as ⟨c, hc⟩
    apply WP.spec_mono (expand_label_spec h secret lab c out hs)
    intro r hr
    have hlv : lab.val = ascii "traffic upd" := by rw [hlab, Array.val_to_slice, traffic_upd_val]
    have hcv : c.val = [] := by rw [hc]; rfl
    have hll : lab.val.length = 11 := by rw [hlab, length_of_array]; rfl
    rw [hlv, hcv, heq'] at hr
    rw [hlv] at hll
    have hok : ExpandLabelOk H (ascii "traffic upd") [] H.outLen :=
      expandLabelOk_of H _ _ _ (by omega) (by omega) (by simp) (by omega) (by omega)
    exact ⟨fun _ => hr.1 hok, fun hnok => absurd heq' hnok⟩

/-- `traffic_key`: HKDF-Expand-Label(Secret, "key", "", key_length) (RFC 8446
7.3), with key_length the output's. -/
theorem traffic_key_spec (h : HashHyp inst I H) (secret out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.traffic_key inst secret out ⦃ r =>
      Answers (ExpandLabelOk H (ascii "key") [] out.val.length)
        (trafficKey H secret.val out.val.length) r ⦄ := by
  unfold fictionet_kdf.tls13.traffic_key
  step as ⟨lab, hlab⟩
  step as ⟨c, hc⟩
  apply WP.spec_mono (expand_label_spec h secret lab c out hs)
  intro r hr
  have hlv : lab.val = ascii "key" := by rw [hlab, Array.val_to_slice, key_val]
  have hcv : c.val = [] := by rw [hc]; rfl
  rw [hlv, hcv] at hr
  exact hr

/-- `traffic_iv`: HKDF-Expand-Label(Secret, "iv", "", iv_length) (RFC 8446
7.3), with iv_length the output's. -/
theorem traffic_iv_spec (h : HashHyp inst I H) (secret out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.traffic_iv inst secret out ⦃ r =>
      Answers (ExpandLabelOk H (ascii "iv") [] out.val.length)
        (trafficIv H secret.val out.val.length) r ⦄ := by
  unfold fictionet_kdf.tls13.traffic_iv
  step as ⟨lab, hlab⟩
  step as ⟨c, hc⟩
  apply WP.spec_mono (expand_label_spec h secret lab c out hs)
  intro r hr
  have hlv : lab.val = ascii "iv" := by rw [hlab, Array.val_to_slice, iv_val]
  have hcv : c.val = [] := by rw [hc]; rfl
  rw [hlv, hcv] at hr
  exact hr

/-- `exporter`: TLS-Exporter(label, context_value, key_length) (RFC 8446 7.5),
with key_length the output's. -/
theorem exporter_spec (h : HashHyp inst I H) (secret label ctx out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) (hc : ctx.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.exporter inst secret label ctx out ⦃ r =>
      Answers (ExpandLabelOk H label.val (H.digest []) H.outLen ∧
          ExpandLabelOk H (ascii "exporter") (H.digest ctx.val) out.val.length)
        (CryptoSpec.exporter H secret.val label.val ctx.val out.val.length) r ⦄ := by
  have ho := h.out_spec
  have hst := h.start_spec'
  have hu := h.update_spec'
  have hf := h.finish_spec'
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.tls13.exporter
  step as ⟨i, hi⟩
  step as ⟨s, back, hs1, hs2, hback⟩
  step with empty_hash_spec h s (by have := hs2; simp only [Slice.length] at this; omega)
    as ⟨e, he⟩
  step as ⟨e', he1, he2⟩
  have he'v : e'.val = H.digest [] := by
    rw [he1, read_back _ _ (by omega) e (by rw [he, hlen, hi]) back hback, he]
  step as ⟨d, back1, hd1, hd2, hback1⟩
  have hdl : d.val.length = H.outLen := by have := hd2; simp only [Slice.length] at this; omega
  apply WP.spec_bind (derive_secret_spec h secret label e' d hs)
  rintro ⟨r, d1⟩ hr
  rw [he'v] at hr
  by_cases hok1 : ExpandLabelOk H label.val (H.digest []) H.outLen
  · obtain ⟨hr1, hr2⟩ := hr.1 ⟨hdl, hok1⟩
    simp only at hr1 hr2
    rw [hr1]
    step as ⟨st, hst'⟩
    step as ⟨st1, hst1⟩
    step as ⟨c, back2, hc1, hc2, hback2⟩
    step with hf st1 c (by have := hc2; simp only [Slice.length] at this; omega) as ⟨ch, hch⟩
    have hchv : ch.val = H.digest ctx.val := by
      rw [hch, hst1, hst']; simpa [absorbed] using h.take_digest _ _ rfl (fits_singleton hc)
    step as ⟨ds, hds1, hds2⟩ by scalar_tac
    have hdsv : ds.val = deriveSecret H secret.val label.val (H.digest []) := by
      rw [hds1, read_back _ _ (by omega) d1 (by rw [hr2, length_deriveSecret h.valid, hi]) back1
        hback1, hr2]
    step as ⟨lab, hlab⟩
    step as ⟨cs, hcs1, hcs2⟩ by scalar_tac
    have hcsv : cs.val = H.digest ctx.val := by
      rw [hcs1, read_back _ _ (by omega) ch (by rw [hchv, hlen, hi]) back2 hback2, hchv]
    apply WP.spec_mono (expand_label_spec h ds lab cs out
      (by rw [hdsv, length_deriveSecret h.valid]; have := sliceMax_ge; omega))
    intro q hq
    have hlv : lab.val = ascii "exporter" := by rw [hlab, Array.val_to_slice, exporter_val]
    rw [hlv, hcsv, hdsv] at hq
    exact ⟨fun hok => hq.1 hok.2, fun hnok => hq.2 (fun x => hnok ⟨hok1, x⟩)⟩
  · have hr1 := hr.2 (fun x => hok1 x.2)
    simp only at hr1
    rw [hr1]
    simp [Answers, hok1]

attribute [step] early_secret_spec handshake_secret_spec master_secret_spec schedule_secret_spec
  next_traffic_secret_spec traffic_key_spec traffic_iv_spec exporter_spec

/-- `finished_key`: HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)
(RFC 8446 4.4.4); refused unless the output has Hash.length octets. -/
theorem finished_key_spec (h : HashHyp inst I H) (base out : Slice U8)
    (hs : base.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.finished_key inst base out ⦃ r =>
      Answers (out.val.length = H.outLen) (finishedKey H base.val) r ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  unfold fictionet_kdf.tls13.finished_key
  step as ⟨i, hi⟩
  split
  · rename_i hne
    have hne' : out.val.length ≠ H.outLen := (bne_len out i _ hi).mp hne
    simp [Answers, hne']
  · rename_i heq
    have heq' : out.val.length = H.outLen := by
      by_contra hc; exact heq ((bne_len out i _ hi).mpr hc)
    step as ⟨lab, hlab⟩
    step as ⟨c, hc⟩
    apply WP.spec_mono (expand_label_spec h base lab c out hs)
    intro r hr
    have hlv : lab.val = ascii "finished" := by rw [hlab, Array.val_to_slice, finished_val]
    have hcv : c.val = [] := by rw [hc]; rfl
    have hll : lab.val.length = 8 := by rw [hlab, length_of_array]; rfl
    rw [hlv, hcv, heq'] at hr
    rw [hlv] at hll
    have hok : ExpandLabelOk H (ascii "finished") [] H.outLen :=
      expandLabelOk_of H _ _ _ (by omega) (by omega) (by simp) (by omega) (by omega)
    exact ⟨fun _ => hr.1 hok, fun hnok => absurd heq' hnok⟩

attribute [step] finished_key_spec

/-- `verify_data`: HMAC(finished_key, transcript hash) (RFC 8446 4.4.4);
refused unless the output has Hash.length octets. -/
theorem verify_data_spec (h : HashHyp inst I H) (base th out : Slice U8)
    (hs : base.val.length ≤ sliceMax) (ht : th.val.length ≤ sliceMax) :
    fictionet_kdf.tls13.verify_data inst base th out ⦃ r =>
      Answers (out.val.length = H.outLen) (verifyData H base.val th.val) r ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.tls13.verify_data
  step as ⟨i, hi⟩
  split
  · rename_i hne
    have hne' : out.val.length ≠ H.outLen := (bne_len out i _ hi).mp hne
    simp [Answers, hne']
  · rename_i heq
    have heq' : out.val.length = H.outLen := by
      by_contra hc; exact heq ((bne_len out i _ hi).mpr hc)
    step as ⟨s, back, hs1, hs2, hback⟩
    have hsl : s.val.length = H.outLen := by have := hs2; simp only [Slice.length] at this; omega
    apply WP.spec_bind (finished_key_spec h base s hs)
    rintro ⟨r, s1⟩ hr
    obtain ⟨hr1, hr2⟩ := hr.1 hsl
    simp only at hr1 hr2
    rw [hr1]
    step as ⟨k, hk1, hk2⟩
    have hkv : k.val = finishedKey H base.val := by
      rw [hk1, read_back _ _ (by omega) s1 (by rw [hr2, finishedKey, length_expandLabel h.valid, hi])
        back hback, hr2]
    step with hmac_spec h k th out
      (by rw [hkv, finishedKey, length_expandLabel h.valid]; have := sliceMax_ge; omega) ht heq'
      as ⟨o, hoo⟩
    refine ⟨fun _ => ⟨rfl, ?_⟩, fun hnok => absurd heq' hnok⟩
    rw [hoo, hkv]
    rfl

end Schedule

end CryptoProofs
