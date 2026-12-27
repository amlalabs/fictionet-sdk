import KdfProofs.Lemmas.Tls13
import Entropy

/-! # The constructions' obligations, for the translation

`translated` is the spec's `Constructions` with each function the
translation of its Rust function (`fictionet_kdf.hmac`, `fictionet_kdf.hkdf_extract`,
`fictionet_kdf.hkdf_expand`, `fictionet_kdf.expand_label`, `fictionet_kdf.xor_nonce`,
`fictionet_kdf.ssh_key`). The glue is conversion only: an octet string becomes a
slice, a Lean incremental hash becomes a trait instance (`instOf`), the
output buffer is a fresh one of the requested length, and `Ok`/`Err` become
`some`/`none`. `translated_obligations` proves every field of
`Constructions.Obligations` for it: for every hash state that computes a
valid hash with a block of at most `blockMax` octets, and every input that
fits in a slice, each function is its RFC definition. It assumes nothing
else.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec

variable {σ : Type}

/-- An octet string as a slice. A string too long for a slice, which no
obligation reaches, becomes the empty slice. -/
def toSlice (b : Wire.Bytes) : Slice U8 :=
  if h : b.length ≤ Usize.max then Slice.from b h else Slice.from [] (by simp)

/-- A length as a `usize`, when it fits. -/
def usizeOf (n : Nat) : Result Usize :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then ok (UScalar.ofNatCore n h) else fail .panic

/-- The trait instance of a Lean incremental hash: `finish` writes the first
`out.len()` octets of the digest into `out`. -/
def instOf (I : CryptoSpec.IncrementalHash σ) : fictionet_kdf.IncrementalHash Unit σ where
  OUT := usizeOf I.outLen
  BLOCK := usizeOf I.blockLen
  start := ok I.init
  update s d := ok (I.update s d.val)
  finish s out := ok (Slice.from ((I.finish s).take out.val.length) (by
    have := out.property; simp only [List.length_take]; omega))

/-- The output of a call that returns its buffer. -/
def output (r : Result (Slice U8)) : Wire.Bytes :=
  match EntropyProofs.toOption r with
  | some s => s.val
  | none => []

/-- The output of a call that returns `Result<(), Refused>` and its buffer. -/
def answer (r : Result (core.result.Result Unit fictionet_kdf.Refused × Slice U8)) : Option Wire.Bytes :=
  match EntropyProofs.toOption r with
  | some (.Ok (), s) => some s.val
  | _ => none

/-- The Rust name of each SSH key use. -/
def useBack : SshKeyUse → fictionet_kdf.SshKeyUse
  | .ivClientToServer => .IvClientToServer
  | .ivServerToClient => .IvServerToClient
  | .encClientToServer => .EncClientToServer
  | .encServerToClient => .EncServerToClient
  | .macClientToServer => .MacClientToServer
  | .macServerToClient => .MacServerToClient

theorem useOf_useBack (u : SshKeyUse) : useOf (useBack u) = u := by cases u <;> rfl

/-- The Rust label corresponding to each schedule label. -/
def labelBack : ScheduleLabel → fictionet_kdf.tls13.ScheduleLabel
  | .extBinder => .ExtBinder
  | .resBinder => .ResBinder
  | .clientEarlyTraffic => .ClientEarlyTraffic
  | .earlyExporter => .EarlyExporter
  | .clientHandshakeTraffic => .ClientHandshakeTraffic
  | .serverHandshakeTraffic => .ServerHandshakeTraffic
  | .clientApplicationTraffic => .ClientApplicationTraffic
  | .serverApplicationTraffic => .ServerApplicationTraffic
  | .exporterMaster => .ExporterMaster
  | .resumptionMaster => .ResumptionMaster

theorem labelOf_labelBack (l : ScheduleLabel) : labelOf (labelBack l) = l := by cases l <;> rfl

/-- The TLS schedule's translation with byte and output-buffer conversions. -/
def translatedSchedule (I : CryptoSpec.IncrementalHash σ) : Tls13Schedule where
  earlySecret p := output (fictionet_kdf.tls13.early_secret (instOf I) (p.map toSlice)
    (toSlice (zeros I.outLen)))
  derivedSalt s := answer (fictionet_kdf.tls13.derived_salt (instOf I) (toSlice s)
    (toSlice (zeros I.outLen)))
  handshakeSecret s d := answer (fictionet_kdf.tls13.handshake_secret (instOf I) (toSlice s)
    (d.map toSlice) (toSlice (zeros I.outLen)))
  masterSecret s := answer (fictionet_kdf.tls13.master_secret (instOf I) (toSlice s)
    (toSlice (zeros I.outLen)))
  deriveSecret s l t := answer (fictionet_kdf.tls13.derive_secret (instOf I) (toSlice s) (toSlice l)
    (toSlice t) (toSlice (zeros I.outLen)))
  scheduleSecret s l t := answer (fictionet_kdf.tls13.schedule_secret (instOf I) (toSlice s) (labelBack l)
    (toSlice t) (toSlice (zeros I.outLen)))
  nextTrafficSecret s := answer (fictionet_kdf.tls13.next_traffic_secret (instOf I) (toSlice s)
    (toSlice (zeros I.outLen)))
  trafficKey s l := answer (fictionet_kdf.tls13.traffic_key (instOf I) (toSlice s) (toSlice (zeros l)))
  trafficIv s l := answer (fictionet_kdf.tls13.traffic_iv (instOf I) (toSlice s) (toSlice (zeros l)))
  exporter s label context l := answer (fictionet_kdf.tls13.exporter (instOf I) (toSlice s)
    (toSlice label) (toSlice context) (toSlice (zeros l)))
  finishedKey s := answer (fictionet_kdf.tls13.finished_key (instOf I) (toSlice s)
    (toSlice (zeros I.outLen)))
  verifyData s t := answer (fictionet_kdf.tls13.verify_data (instOf I) (toSlice s) (toSlice t)
    (toSlice (zeros I.outLen)))

/-- The constructions of `crypto/kdf/src/lib.rs`, through the translation. -/
def translated : Constructions where
  tls13 := translatedSchedule
  hmac I key text :=
    output (fictionet_kdf.hmac (instOf I) (toSlice key) (toSlice text) (toSlice (zeros I.outLen)))
  hkdfExtract I salt ikm :=
    output (fictionet_kdf.hkdf_extract (instOf I) (salt.map toSlice) (toSlice ikm)
      (toSlice (zeros I.outLen)))
  hkdfExpand I prk info l :=
    answer (fictionet_kdf.hkdf_expand (instOf I) (toSlice prk) (toSlice info) (toSlice (zeros l)))
  expandLabel I secret label context l :=
    answer (fictionet_kdf.expand_label (instOf I) (toSlice secret) (toSlice label) (toSlice context)
      (toSlice (zeros l)))
  xorNonce iv n :=
    output (fictionet_kdf.xor_nonce (toSlice iv) (EntropyProofs.u64Of n) (toSlice (zeros iv.length)))
  sshKey I k h use sessionId need :=
    output (fictionet_kdf.ssh_key (instOf I) (toSlice k) (toSlice h) (useBack use) (toSlice sessionId)
      (toSlice (zeros need)))

/-! ## The glue is conversion -/

theorem sliceMax_le : sliceMax ≤ Usize.max := by
  simp [sliceMax, Usize.max, Usize.numBits]

theorem toSlice_val {b : Wire.Bytes} (h : b.length ≤ sliceMax) : (toSlice b).val = b := by
  simp [toSlice, le_trans h sliceMax_le, Slice.from_val]

theorem small_lt (n : Nat) (h : n ≤ sliceMax) : n < 2 ^ UScalarTy.Usize.numBits := by
  have : sliceMax < 2 ^ UScalarTy.Usize.numBits := by
    simp only [sliceMax]
    rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]
  omega

theorem instOf_refines (I : CryptoSpec.IncrementalHash σ) (hb : I.blockLen ≤ sliceMax)
    (ho : I.outLen ≤ sliceMax) : Refines (instOf I) I where
  out := ⟨UScalar.ofNatCore I.outLen (small_lt _ ho),
    by simp only [instOf, usizeOf, small_lt _ ho, ↓reduceDIte], UScalar.ofNatCore_val_eq _⟩
  block := ⟨UScalar.ofNatCore I.blockLen (small_lt _ hb),
    by simp only [instOf, usizeOf, small_lt _ hb, ↓reduceDIte], UScalar.ofNatCore_val_eq _⟩
  start := rfl
  update _ _ := rfl
  finish s out hout := ⟨_, rfl, by simp [Slice.from_val, hout]⟩

/-- The hash assumptions of an obligation give the translation's. -/
theorem hashHyp_of (I : CryptoSpec.IncrementalHash σ) (H : HashFn) (hv : H.Valid)
    (hb : H.blockLen ≤ blockMax) (hc : I.Computes H) : HashHyp (instOf I) I H where
  refines := instOf_refines I
    (by rw [hc.2.1]; have := sliceMax_ge; simp only [blockMax] at hb; omega)
    (by rw [hc.1]; have := hv.outLen_le_blockLen; have := sliceMax_ge
        simp only [blockMax] at hb; omega)
  valid := hv
  block_le := hb
  computes := hc

theorem output_of {r : Result (Slice U8)} {v : Wire.Bytes} (h : r ⦃ s => s.val = v ⦄) :
    output r = v := by
  obtain ⟨s, hs, hv⟩ := TableProofs.ok_of_spec h
  rw [hs, output, EntropyProofs.toOption_ok]
  exact hv

theorem answer_of {r : Result (core.result.Result Unit fictionet_kdf.Refused × Slice U8)} {p : Prop}
    [Decidable p] {v : Wire.Bytes} (h : r ⦃ q => Answers p v q ⦄) :
    answer r = if p then some v else none := by
  obtain ⟨⟨a, s⟩, hs, h1, h2⟩ := TableProofs.ok_of_spec h
  rw [hs, answer, EntropyProofs.toOption_ok]
  by_cases hp : p
  · obtain ⟨ha, hv⟩ := h1 hp
    simp only at ha hv
    simp [ha, hv, hp]
  · have ha := h2 hp
    simp only at ha
    simp [ha, hp]

theorem length_zeros_le {n : Nat} (h : n ≤ sliceMax) : (zeros n).length ≤ sliceMax := by
  simpa using h

theorem optionSlice_val (p : Option Wire.Bytes) (hp : ∀ b ∈ p, b.length ≤ sliceMax) :
    (p.map toSlice).map (·.val) = p := by
  cases p with
  | none => rfl
  | some b => simp [toSlice_val (hp b rfl)]

theorem optionSlice_fits (p : Option Wire.Bytes) (hp : ∀ b ∈ p, b.length ≤ sliceMax) :
    ∀ b ∈ p.map toSlice, b.val.length ≤ sliceMax := by
  cases p with
  | none => simp
  | some b => simpa [toSlice_val (hp b rfl)] using hp b rfl

theorem answer_of_ok {r : Result (core.result.Result Unit fictionet_kdf.Refused × Slice U8)}
    {v : Wire.Bytes} (h : r ⦃ q => q.1 = .Ok () ∧ q.2.val = v ⦄) : answer r = some v := by
  obtain ⟨⟨a, s⟩, hs, ha, hv⟩ := TableProofs.ok_of_spec h
  simp only at ha hv
  simp [answer, hs, EntropyProofs.toOption_ok, ha, hv]

/-- Every field of the schedule interface follows from the individual
translation theorems, assuming only the hash obligations. -/
theorem translatedSchedule_obligations (I : CryptoSpec.IncrementalHash σ) (H : HashFn)
    (hv : H.Valid) (hb : H.blockLen ≤ blockMax) (hc : I.Computes H) :
    (translatedSchedule I).Obligations H := by
  have h := hashHyp_of I H hv hb hc
  have houtBound : I.outLen ≤ sliceMax := by
    rw [hc.1]; have := hv.outLen_le_blockLen; have := sliceMax_ge
    simp only [blockMax] at hb; omega
  have hout : (toSlice (zeros I.outLen)).val.length = H.outLen := by
    rw [toSlice_val (length_zeros_le houtBound), length_zeros, hc.1]
  refine {
    earlySecret_eq := ?_
    derivedSalt_eq := ?_
    handshakeSecret_eq := ?_
    masterSecret_eq := ?_
    deriveSecret_eq := ?_
    scheduleSecret_eq := ?_
    nextTrafficSecret_eq := ?_
    trafficKey_eq := ?_
    trafficIv_eq := ?_
    exporter_eq := ?_
    finishedKey_eq := ?_
    verifyData_eq := ?_ }
  · intro p hp
    exact output_of (by
      simpa only [optionSlice_val p hp] using
        (early_secret_spec h (p.map toSlice) _ (optionSlice_fits p hp) hout))
  · intro s hs _
    have proof := derived_salt_spec h (toSlice s) (toSlice (zeros I.outLen))
      (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, hout] at proof
    simpa [translatedSchedule] using answer_of proof
  · intro s d hs hd _
    apply answer_of_ok
    simpa [optionSlice_val d hd, toSlice_val hs] using
      handshake_secret_spec h (toSlice s) (d.map toSlice) _
        (by rw [toSlice_val hs]; exact hs) (optionSlice_fits d hd) hout
  · intro s hs _
    apply answer_of_ok
    simpa [toSlice_val hs] using master_secret_spec h (toSlice s) _
      (by rw [toSlice_val hs]; exact hs) hout
  · intro s l t hs hl ht _
    have proof := derive_secret_spec h (toSlice s) (toSlice l) (toSlice t)
      (toSlice (zeros I.outLen)) (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, toSlice_val hl, toSlice_val ht, hout] at proof
    simpa [translatedSchedule] using answer_of proof
  · intro s l t hs ht _
    have proof := schedule_secret_spec h (toSlice s) (labelBack l) (toSlice t)
      (toSlice (zeros I.outLen)) (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, toSlice_val ht, labelOf_labelBack, hout] at proof
    simpa [translatedSchedule] using answer_of proof
  · intro s hs _
    have proof := next_traffic_secret_spec h (toSlice s) (toSlice (zeros I.outLen))
      (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, hout] at proof
    simpa [translatedSchedule] using answer_of proof
  · intro s l hs hl _
    have proof := traffic_key_spec h (toSlice s) (toSlice (zeros l))
      (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, toSlice_val (length_zeros_le hl), length_zeros] at proof
    exact answer_of proof
  · intro s l hs hl _
    have proof := traffic_iv_spec h (toSlice s) (toSlice (zeros l))
      (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, toSlice_val (length_zeros_le hl), length_zeros] at proof
    exact answer_of proof
  · intro s l c n hs hl hctx hn _
    have proof := exporter_spec h (toSlice s) (toSlice l) (toSlice c) (toSlice (zeros n))
      (by rw [toSlice_val hs]; exact hs) (by rw [toSlice_val hctx]; exact hctx)
    rw [toSlice_val hs, toSlice_val hl, toSlice_val hctx,
      toSlice_val (length_zeros_le hn), length_zeros] at proof
    exact answer_of proof
  · intro s hs _
    have proof := finished_key_spec h (toSlice s) (toSlice (zeros I.outLen))
      (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, hout] at proof
    simpa [translatedSchedule] using answer_of proof
  · intro s t hs ht _
    have proof := verify_data_spec h (toSlice s) (toSlice t) (toSlice (zeros I.outLen))
      (by rw [toSlice_val hs]; exact hs) (by rw [toSlice_val ht]; exact ht)
    rw [toSlice_val hs, toSlice_val ht, hout] at proof
    simpa [translatedSchedule] using answer_of proof

#print axioms translatedSchedule_obligations

/-- The constructions of `crypto/kdf/src/lib.rs` meet every obligation of
`Constructions.Obligations`, through their Aeneas translation. -/
theorem translated_obligations : translated.Obligations where
  tls13_obligations := translatedSchedule_obligations
  hmac_eq I H hv hb hc key text hk ht := by
    have h := hashHyp_of I H hv hb hc
    have hl : H.outLen ≤ sliceMax := by
      have := hv.outLen_le_blockLen; have := sliceMax_ge
      simp only [blockMax] at hb; omega
    show output _ = _
    apply output_of
    have := hmac_spec h (toSlice key) (toSlice text) (toSlice (zeros I.outLen))
      (by rw [toSlice_val hk]; exact hk) (by rw [toSlice_val ht]; exact ht)
      (by rw [hc.1, toSlice_val (length_zeros_le hl)]; simp)
    rwa [toSlice_val hk, toSlice_val ht] at this
  hkdfExtract_eq I H hv hb hc salt ikm hs hi := by
    have h := hashHyp_of I H hv hb hc
    have hl : H.outLen ≤ sliceMax := by
      have := hv.outLen_le_blockLen; have := sliceMax_ge
      simp only [blockMax] at hb; omega
    show output _ = _
    apply output_of
    have hsalt : (salt.map toSlice).map (·.val) = salt := by
      cases salt with
      | none => rfl
      | some s => simp [toSlice_val (hs s rfl)]
    have := hkdf_extract_spec h (salt.map toSlice) (toSlice ikm) (toSlice (zeros I.outLen))
      (by
        intro s hsm
        cases salt with
        | none => simp at hsm
        | some s' =>
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hsm
          rw [← hsm, toSlice_val (hs s' rfl)]; exact hs s' rfl)
      (by rw [toSlice_val hi]; exact hi)
      (by rw [hc.1, toSlice_val (length_zeros_le hl)]; simp)
    rwa [hsalt, toSlice_val hi] at this
  hkdfExpand_eq I H hv hb hc prk info l hp hi hl _ := by
    have h := hashHyp_of I H hv hb hc
    show answer _ = _
    have := hkdf_expand_spec h (toSlice prk) (toSlice info) (toSlice (zeros l))
      (by rw [toSlice_val hp]; exact hp) (by rw [toSlice_val hi]; exact hi)
    rw [toSlice_val hp, toSlice_val hi, toSlice_val (length_zeros_le hl), length_zeros] at this
    exact answer_of this
  expandLabel_eq I H hv hb hc secret label context l hs hla hco hl _ := by
    have h := hashHyp_of I H hv hb hc
    show answer _ = _
    have := expand_label_spec h (toSlice secret) (toSlice label) (toSlice context)
      (toSlice (zeros l)) (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, toSlice_val hla, toSlice_val hco, toSlice_val (length_zeros_le hl),
      length_zeros] at this
    exact answer_of this
  xorNonce_eq iv n _ hi hn := by
    show output _ = _
    apply output_of
    have := xor_nonce_spec (toSlice iv) (EntropyProofs.u64Of n) (toSlice (zeros iv.length))
      (by rw [toSlice_val hi, toSlice_val (length_zeros_le hi)]; simp)
    have hu : (EntropyProofs.u64Of n).val = n := EntropyProofs.u64Of_val n hn
    rwa [toSlice_val hi, hu] at this
  sshKey_eq I H hv hb hc k hh use sid need hk hhl hs hn := by
    have h := hashHyp_of I H hv hb hc
    show output _ = _
    apply output_of
    have := ssh_key_spec h (toSlice k) (toSlice hh) (useBack use) (toSlice sid)
      (toSlice (zeros need)) (by rw [toSlice_val hk]; exact hk) (by rw [toSlice_val hhl]; exact hhl)
      (by rw [toSlice_val hs]; exact hs) (by rw [toSlice_val (length_zeros_le hn)]; simpa using hn)
    rwa [toSlice_val hk, toSlice_val hhl, toSlice_val hs, toSlice_val (length_zeros_le hn),
      length_zeros, useOf_useBack] at this

#print axioms translated_obligations

end CryptoProofs
