import TlsRustControl

open Aeneas Aeneas.Std Result
open fictionet_engine_tls
open TableProofs (ok_of_spec)

namespace TlsRust.Exporter

open Control

private abbrev labelValid (label : Slice U8) : Prop :=
  0 < (bytes label).length ∧ (bytes label).length + 6 ≤ 255 ∧
    ∀ b ∈ bytes label, 0 < b.toNat ∧ b.toNat < 128

private abbrev fits (hash : Tls.HashAlg) (label : Slice U8) (len : Usize) : Prop :=
  labelValid label ∧ len.val ≤ 255 * hash.length

private def ascii (b : U8) : Bool := decide (0 < b.val ∧ b.val < 128)

private theorem ascii_loop (label : Slice U8) (pos : Usize) (bound : pos.val ≤ label.val.length) :
    exporter.label_ascii_loop label pos = ok ((label.val.drop pos.val).all ascii) := by
  generalize count : label.val.length - pos.val = n
  induction n using Nat.strong_induction_on generalizing pos with
  | _ n ih =>
    rw [exporter.label_ascii_loop]
    by_cases inside : pos.val < label.val.length
    · have h : pos < Slice.len label := by scalar_tac
      obtain ⟨b, read, byteEq⟩ := ok_of_spec (Slice.index_usize_spec label pos inside)
      have test : ((decide (b = 0#u8)) || (decide (b ≥ 128#u8))) = !ascii b := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ascii, decide_eq_false_iff_not]
        scalar_tac
      rw [List.drop_eq_getElem_cons inside, ← byteEq]
      simp only [h, ↓reduceIte, read, bind_ok, test, List.all_cons]
      cases hb : ascii b
      · simp
      · obtain ⟨next, advance, hv⟩ :=
          ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
        have val : next.val = pos.val + 1 := by simpa using hv
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, advance, bind_ok, Bool.true_and]
        rw [ih (label.val.length - next.val) (by omega) next (by omega) rfl, val]
    · have h : ¬ pos < Slice.len label := by scalar_tac
      have end_ : pos.val = label.val.length := by omega
      simp [h, end_]

theorem label_ascii (label : Slice U8) :
    ∃ good, exporter.label_ascii label = ok good ∧
      (good = true ↔ ∀ b ∈ bytes label, 0 < b.toNat ∧ b.toNat < 128) := by
  refine ⟨label.val.all ascii, ?_, ?_⟩
  · simpa [exporter.label_ascii] using ascii_loop label 0#usize (by simp)
  · simp [List.all_eq_true, bytes, ascii]

private abbrev contextBytes (context : Option (Slice U8)) : Option Tls.Bytes := context.map bytes

private def keyingMaterial (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (hash : Tls.HashAlg)
    (secret label context : Tls.Bytes) (len : Nat) : Tls.Bytes :=
  TlsEngine.expandLabel w k hash
    (TlsEngine.expandLabel w k hash secret label (k.hash hash []) hash.length)
    (TlsEngine.text "exporter") (k.hash hash context) len

/-- Only the crypto primitives cross the contract boundary. The Rust
implementation selects the key, checks the input, hashes the two contexts,
and makes the two specific expansions. -/
structure HkdfOk {C : Type} (api : exporter.Hkdf C) (crypto : C)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) : Prop where
  hash : ∀ h input, ∃ d, api.hash crypto h input = ok d ∧
    bytes (digestSlice d) = k.hash (exportHash h) (bytes input)
  expandDigest : ∀ h secret label context,
    (bytes secret).length = (exportHash h).length →
    0 < (bytes label).length → (bytes label).length + 6 ≤ 255 → (bytes context).length ≤ 255 →
    ∃ d, api.expand_digest crypto h secret label context = ok d ∧
      bytes (digestSlice d) =
        TlsEngine.expandLabel w k (exportHash h) (bytes secret) (bytes label) (bytes context)
          (exportHash h).length
  expand : ∀ h secret label context len,
    (bytes secret).length = (exportHash h).length →
    0 < (bytes label).length → (bytes label).length + 6 ≤ 255 → (bytes context).length ≤ 255 →
    len.val ≤ 255 * (exportHash h).length →
    ∃ v, api.expand crypto h secret label context len = ok v ∧
      vecBytes v =
        TlsEngine.expandLabel w k (exportHash h) (bytes secret) (bytes label) (bytes context) len.val

private def empty : Slice U8 := (Aeneas.Std.Array.empty U8).to_slice

private def exporterLabel : Slice U8 :=
  (Array.make 8#usize [101#u8, 120#u8, 112#u8, 111#u8, 114#u8, 116#u8, 101#u8, 114#u8]).to_slice

private theorem digest_hash (d : exporter.Digest) :
    exporter.Digest.hash d = ok (digestHash d) := by
  cases d <;> rfl

private theorem digest_size (d : exporter.Digest) :
    (bytes (digestSlice d)).length = (exportHash (digestHash d)).length := by
  cases d with
  | Sha256 v => simp [bytes, digestSlice, digestHash, exportHash, Tls.HashAlg.length, v.property]
  | Sha384 v => simp [bytes, digestSlice, digestHash, exportHash, Tls.HashAlg.length, v.property]

private theorem digest_bytes (d : exporter.Digest) : exporter.Digest.bytes d = ok (digestSlice d) := by
  cases d <;> rfl

private theorem hash_small (hash : exporter.Hash) : (exportHash hash).length ≤ 48 := by
  cases hash <;> decide

variable {C : Type} {api : exporter.Hkdf C} {crypto : C}
  {w : TlsEngine.Codec} {k : TlsEngine.Crypto}

private theorem derive (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    (key : exporter.Digest) (label : Slice U8) (context : Option (Slice U8)) (len : Usize)
    (secretSize : (bytes (digestSlice key)).length = (exportHash (digestHash key)).length)
    (okLabel : fits (exportHash (digestHash key)) label len) :
    ∃ v, exporter.Digest.derive api key crypto label context len = ok v ∧
      vecBytes v = keyingMaterial w k (exportHash (digestHash key)) (bytes (digestSlice key)) (bytes label)
        ((contextBytes context).getD []) len.val := by
  obtain ⟨emptyHash, hashEmpty, emptyHashBytes⟩ := service.hash (digestHash key) empty
  have verifiedEmpty : bytes empty = [] := rfl
  have ctxSize (input : Slice U8) : (k.hash (exportHash (digestHash key)) (bytes input)).length ≤ 255 := by
    rw [fixed.hashLength]
    exact (hash_small (digestHash key)).trans (by decide)
  obtain ⟨derived, makeDerived, derivedBytes⟩ :=
    service.expandDigest (digestHash key) (digestSlice key) label (digestSlice emptyHash)
      secretSize okLabel.1.1
      okLabel.1.2.1 (by rw [emptyHashBytes]; exact ctxSize empty)
  have performed : ∃ ctxHash, (match context with
      | none => ok emptyHash | some ctx => api.hash crypto (digestHash key) ctx) = ok ctxHash ∧
      bytes (digestSlice ctxHash) = k.hash (exportHash (digestHash key)) ((contextBytes context).getD []) := by
    cases context with
    | none => exact ⟨emptyHash, rfl, emptyHashBytes⟩
    | some ctx => exact service.hash (digestHash key) ctx
  obtain ⟨ctxHash, hashContext, ctxHashBytes⟩ := performed
  have hctx : (bytes (digestSlice ctxHash)).length ≤ 255 := by
    rw [ctxHashBytes, fixed.hashLength]
    exact (hash_small (digestHash key)).trans (by decide)
  have derivedSize : (bytes (digestSlice derived)).length = (exportHash (digestHash key)).length := by
    rw [derivedBytes, TlsEngine.expandLabel, fixed.expandLength]
  obtain ⟨v, expanded, expandedBytes⟩ := service.expand (digestHash key) (digestSlice derived)
    exporterLabel (digestSlice ctxHash) len derivedSize (by decide +kernel) (by decide +kernel)
    hctx okLabel.2
  refine ⟨v, ?_, ?_⟩
  · simp only [empty, exporterLabel] at hashEmpty expanded
    simp only [exporter.Digest.derive, digest_hash, lift, bind_ok, hashEmpty, digest_bytes,
      makeDerived]
    cases context <;> simp only at hashContext ⊢ <;> rw [hashContext] <;>
      simp only [bind_ok, expanded]
  · have labelBytes : bytes exporterLabel = TlsEngine.text "exporter" := by decide +kernel
    rw [expandedBytes, derivedBytes, emptyHashBytes, verifiedEmpty, labelBytes, ctxHashBytes,
      keyingMaterial]

private def Reply (admitted : Prop) (expected : Tls.Bytes)
    (run : Result (Option (alloc.vec.Vec U8))) : Prop :=
  (admitted → ∃ v, run = ok (some v) ∧ vecBytes v = expected) ∧ (¬ admitted → run = ok none)

private theorem checked (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    (key : exporter.Digest) (label : Slice U8) (context : Option (Slice U8)) (len : Usize)
    (secretSize : (bytes (digestSlice key)).length = (exportHash (digestHash key)).length) :
    Reply (fits (exportHash (digestHash key)) label len)
      (keyingMaterial w k (exportHash (digestHash key)) (bytes (digestSlice key)) (bytes label)
        ((contextBytes context).getD []) len.val)
      (exporter.Digest.checked api key crypto label context len) := by
  let hashLen : Usize := match (digestHash key) with | .Sha256 => 32#usize | .Sha384 => 48#usize
  have outputLen : exporter.Hash.output_len (digestHash key) = ok hashLen := by
    unfold hashLen
    cases (digestHash key) <;> rfl
  have hashSize : hashLen.val = (exportHash (digestHash key)).length := by
    unfold hashLen
    cases (digestHash key) <;> rfl
  obtain ⟨limit, mul, cap⟩ := ok_of_spec (Usize.mul_spec (x := 255#usize) (y := hashLen) (by
    have := hash_small (digestHash key)
    scalar_tac))
  have capEq : limit.val = 255 * (exportHash (digestHash key)).length := by simpa [hashSize] using cap
  obtain ⟨good, asciiRun, asciiOk⟩ := label_ascii label
  have lengths : (bytes label).length = label.val.length := by simp [bytes]
  have labelSize : (0 < (bytes label).length ∧ (bytes label).length + 6 ≤ 255) ↔
      ¬ (label.val = [] ∨ 249 < label.val.length) := by
    rw [← List.length_eq_zero_iff, lengths]
    omega
  have sizeCheck : len.val ≤ limit.val ↔ len.val ≤ 255 * (exportHash (digestHash key)).length := by
    rw [capEq]
  refine ⟨?_, ?_⟩
  · intro eligible
    have lenOk : len.val ≤ limit.val := sizeCheck.mpr eligible.2
    have labelOk := labelSize.mp ⟨eligible.1.1, eligible.1.2.1⟩
    obtain ⟨v, run, correct⟩ := derive service fixed key label context len secretSize eligible
    refine ⟨v, ?_, correct⟩
    simp [exporter.Digest.checked, digest_hash, outputLen, mul, Nat.not_lt.mpr lenOk,
      core.slice.Slice.is_empty, Slice.length, labelOk, asciiRun, asciiOk.mpr eligible.1.2.2, run]
  · intro refused
    by_cases lenOk : len.val ≤ limit.val
    · have room : ¬ limit.val < len.val := Nat.not_lt.mpr lenOk
      by_cases labelOk : 0 < (bytes label).length ∧ (bytes label).length + 6 ≤ 255
      · have notAscii : good = false := Bool.eq_false_iff.mpr (fun hg =>
          refused ⟨⟨labelOk.1, labelOk.2, asciiOk.mp hg⟩, sizeCheck.mp lenOk⟩)
        simp [exporter.Digest.checked, digest_hash, outputLen, mul, core.slice.Slice.is_empty,
          Slice.length, asciiRun, notAscii]
      · have bad : label.val = [] ∨ 249 < label.val.length := by
          by_contra! h
          exact labelOk (labelSize.mpr (by simp [h.1, h.2]))
        simp [exporter.Digest.checked, digest_hash, outputLen, mul, core.slice.Slice.is_empty,
          Slice.length, bad]
    · have above : limit.val < len.val := Nat.lt_of_not_ge lenOk
      simp [exporter.Digest.checked, digest_hash, outputLen, mul, above]

private abbrev ready (early : Bool) (c : TlsEngine.State) (label : Slice U8) (len : Usize) : Prop :=
  (if early then c.earlyExporterMaster ≠ [] else c.clientFinished = true ∧ c.exporterMaster ≠ []) ∧
    fits (if early then c.earlyHash else c.hash) label len

private theorem gate {admitted : Prop} [Decidable admitted] {valid : Prop}
    {expected : Tls.Bytes} {run : Result (Option (alloc.vec.Vec U8))}
    (reply : admitted → Reply valid expected run) :
    Reply (admitted ∧ valid) expected (if admitted then run else ok none) := by
  by_cases yes : admitted
  · simpa only [yes, ite_true, true_and] using reply yes
  · simp [Reply, yes]

private theorem live_export (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    {B S : Type} (rust : control.Connection B S) (c : TlsEngine.State)
    (keys : ExportKeys rust.exporters c) (finished : rust.progress.client_finished = c.clientFinished)
    (early : Bool) (label : Slice U8) (context : Option (Slice U8)) (len : Usize) :
    Reply (ready early c label len)
      (TlsEngine.exporter w k c early (bytes label) (contextBytes context) len.val)
      (exporter.Connection.export api rust crypto early label context len) := by
  rcases keys with ⟨normal, earlyKey⟩
  cases early
  · cases hn : rust.exporters.normal with
    | none =>
      have absent : c.exporterMaster = [] := by simpa [ExportSlot, hn] using normal
      simp [Reply, ready, absent, exporter.Connection.export, hn]
    | some d =>
      have slot : exportHash (digestHash d) = c.hash ∧ bytes (digestSlice d) = c.exporterMaster := by
        simpa [ExportSlot, hn] using normal
      have present : c.exporterMaster ≠ [] := by
        intro absent
        have size := digest_size d
        rw [slot.2, absent] at size
        cases d <;> simp [exportHash, digestHash, Tls.HashAlg.length] at size
      have good := gate (admitted := c.clientFinished = true) (fun _ =>
        checked service fixed d label context len (digest_size d))
      simpa [ready, present, TlsEngine.exporter, keyingMaterial, exporter.Connection.export,
        hn, finished, slot.1, slot.2] using good
  · cases he : rust.exporters.early with
    | none =>
      have absent : c.earlyExporterMaster = [] := by simpa [ExportSlot, he] using earlyKey
      simp [Reply, ready, absent, exporter.Connection.export, he]
    | some d =>
      have slot : exportHash (digestHash d) = c.earlyHash ∧ bytes (digestSlice d) = c.earlyExporterMaster := by
        simpa [ExportSlot, he] using earlyKey
      have present : c.earlyExporterMaster ≠ [] := by
        intro absent
        have size := digest_size d
        rw [slot.2, absent] at size
        cases d <;> simp [exportHash, digestHash, Tls.HashAlg.length] at size
      have good := checked service fixed d label context len (digest_size d)
      simpa [ready, present, TlsEngine.exporter, keyingMaterial, exporter.Connection.export,
        he, slot.1, slot.2] using good

private abbrev allowed (cfg : TlsEngine.Config) (s : TlsEngine.Endpoint) (early : Bool)
    (label : Slice U8) (len : Usize) : Prop :=
  s.connection.failed = false ∧ s.output.length + 1 ≤ cfg.outputLimit ∧
    ready early s.connection label len

private def input (early : Bool) (label : Slice U8) (context : Option (Slice U8)) (len : Usize) :
    TlsEngine.Input :=
  if early then .earlyExporter (bytes label) (contextBytes context) len.val
  else .exporter (bytes label) (contextBytes context) len.val

private theorem spec_step (cfg : TlsEngine.Config) (s : TlsEngine.Endpoint) (early : Bool)
    (label : Slice U8) (context : Option (Slice U8)) (len : Usize)
    (can : allowed cfg s early label len) :
    TlsEngine.Transition w k cfg s (.input (input early label context len)) .silent
      ⟨s.connection, s.output ++ [
        .exported (TlsEngine.exporter w k s.connection early (bytes label) (contextBytes context)
          len.val) early]⟩ := by
  let c := s.connection
  have action : TlsEngine.Step w k cfg c (input early label context len) c [
      .exported (TlsEngine.exporter w k c early (bytes label) (contextBytes context) len.val) early] := by
    rcases can.2.2 with ⟨available, ⟨nonempty, short, ascii⟩, length⟩
    cases early
    · exact .exporter c _ _ _ can.1 available.1 available.2 nonempty short ascii length
    · exact .earlyExporter c _ _ _ can.1 available nonempty short ascii length
  simpa [c, TlsEngine.queueAfter, can.1] using (TlsEngine.Transition.input c c s.output _ _ action
    (by simpa [c, TlsEngine.queueAfter, can.1] using can.2.1) :
    TlsEngine.Transition w k cfg ⟨c, s.output⟩ (.input (input early label context len)) .silent _)

private theorem spec_requires (cfg : TlsEngine.Config) (s target : TlsEngine.Endpoint)
    (early : Bool) (label : Slice U8) (context : Option (Slice U8)) (len : Usize)
    (step : TlsEngine.Transition w k cfg s (.input (input early label context len)) .silent target) :
    allowed cfg s early label len := by
  rcases s with ⟨c, pending⟩
  cases early
  · change TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input (.exporter _ _ _)) .silent target at step
    cases step with
    | input _ _ _ _ _ step capacity =>
      cases step
      rename_i active progress secret nonempty short ascii length
      exact ⟨active, by simpa [TlsEngine.queueAfter, active] using capacity,
        ⟨progress, secret⟩, ⟨nonempty, short, ascii⟩, length⟩
  · change TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input (.earlyExporter _ _ _)) .silent target at step
    cases step with
    | input _ _ _ _ _ step capacity =>
      cases step
      rename_i active secret nonempty short ascii length
      exact ⟨active, by simpa [TlsEngine.queueAfter, active] using capacity,
        secret, ⟨nonempty, short, ascii⟩, length⟩

section Endpoint

open transport control

variable {B S P E : Type} {T N : Usize}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : S → tickets.Tickets P T → TlsEngine.State → Prop} {other : E → TlsEngine.Effect}
  {cfg : TlsEngine.Config} {spec : TlsEngine.Endpoint}
  {rust : Transport (Session (Connection B S) P T) (Output E) N}

private theorem export_value (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    (rep : Related octets rest other cfg rust spec)
    (early : Bool) (label : Slice U8) (context : Option (Slice U8)) (len : Usize) :
    Reply (allowed cfg spec early label len)
      (TlsEngine.exporter w k spec.connection early (bytes label) (contextBytes context) len.val)
      (exporter.TransportSessionConnectionPTOutputN.export_value api rust crypto early label context
        len) := by
  have queue : Transport.output_room rust 1#usize =
      ok (decide (spec.output.length + 1 ≤ cfg.outputLimit)) := output_room rep 1#usize
  have read := rep.2.2.1.2
  by_cases room : spec.output.length + 1 ≤ cfg.outputLimit
  · cases h : rust.read with
    | Open s =>
      simp only [h] at read
      rcases read with ⟨active, _, _, _, finished, _, _, _, keys, _⟩
      have r := live_export service fixed s.state spec.connection keys
        finished early label context len
      simpa [allowed, active, room, exporter.TransportSessionConnectionPTOutputN.export_value,
        Transport.read_state, queue, h] using r
    | Closed s =>
      simp only [h] at read
      rcases read with ⟨active, _, _, _, finished, _, _, _, keys, _⟩
      have r := live_export service fixed s.state spec.connection keys
        finished early label context len
      simpa [allowed, active, room, exporter.TransportSessionConnectionPTOutputN.export_value,
        Transport.read_state, queue, h] using r
    | Failed =>
      simp only [h] at read
      have dead : spec.connection.failed = true := congrArg TlsEngine.State.failed read
      simp [Reply, allowed, dead, exporter.TransportSessionConnectionPTOutputN.export_value,
        Transport.read_state, queue, h, room]
  · simp [Reply, allowed, exporter.TransportSessionConnectionPTOutputN.export_value, queue, room]

/-- Both exporter inputs take precisely when the matching key is available,
the label and length meet the spec, and the queue can append the exported
material. Refusal preserves the exact endpoint. -/
theorem export_step (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    (rep : Related octets rest other cfg rust spec)
    (early : Bool) (label : Slice U8) (context : Option (Slice U8)) (len : Usize) :
    InputResult (Related octets rest other cfg) w k cfg rust spec (input early label context len)
      (exporter.TransportSessionConnectionPTOutputN.export_keying_material api rust crypto early
        label context len) := by
  obtain ⟨take, refuse⟩ := export_value service fixed rep early label context len
  by_cases can : allowed cfg spec early label len
  · obtain ⟨v, ran, value⟩ := take can
    have room : spec.output.length < cfg.outputLimit := can.2.1
    obtain ⟨next, append, related⟩ := (emit rep can.1 (Output.Exported v early)).1 room
    refine Or.inl ⟨next, _, ?_, spec_step cfg spec early label context len can, ?_⟩
    · simp [exporter.TransportSessionConnectionPTOutputN.export_keying_material, ran, append,
        core.result.Result.is_ok]
    · simpa [Related, TransportProofs.effect, output, value] using related
  · have unchanged := refuse can
    refine Or.inr ⟨?_, fun _ step => can (spec_requires cfg spec _ early label context len step)⟩
    simp [exporter.TransportSessionConnectionPTOutputN.export_keying_material, unchanged]

theorem exporter_step (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    (rep : Related octets rest other cfg rust spec)
    (label : Slice U8) (context : Option (Slice U8)) (len : Usize) :
    InputResult (Related octets rest other cfg) w k cfg rust spec
      (.exporter (bytes label) (context.map bytes) len.val)
      (exporter.TransportSessionConnectionPTOutputN.export_keying_material api rust crypto false
        label context len) :=
  export_step service fixed rep false label context len

theorem early_exporter_step (service : HkdfOk api crypto w k) (fixed : TlsEngine.RecordServicesOk w k)
    (rep : Related octets rest other cfg rust spec)
    (label : Slice U8) (context : Option (Slice U8)) (len : Usize) :
    InputResult (Related octets rest other cfg) w k cfg rust spec
      (.earlyExporter (bytes label) (context.map bytes) len.val)
      (exporter.TransportSessionConnectionPTOutputN.export_keying_material api rust crypto true
        label context len) :=
  export_step service fixed rep true label context len

end Endpoint

end TlsRust.Exporter
