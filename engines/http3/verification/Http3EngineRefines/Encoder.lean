import Http3EngineRefines.Terminal

/-! # An encoder-stream instruction from the peer

Both sides of `prepare_live` for `encoder` (RFC 9204 sections 3.2.3 and 4.3,
`receiveEncoder`), each plan with its successor named
(`receiveEncoder c a w (encoderInstr i)`). The instruction must arrive on a
stream the reader still reads whose type is the encoder stream
(`ParserSource`); otherwise the spec has no step and `prepare_live` gives
none. On an encoder-typed stream that is not the peer's encoder stream it is
H3_FRAME_UNEXPECTED.

On the peer's encoder stream: with a maximum table capacity of zero every
instruction is QPACK_ENCODER_STREAM_ERROR (section 3.2.3). Set Dynamic Table
Capacity up to the maximum resizes the decoder's table (section 4.3.1), past
it is QPACK_ENCODER_STREAM_ERROR. The decoder's table holds no entry
(`Unfilled.qpack`: the engine reads no insert yet), so a Duplicate names no
entry (section 4.3.4) and is QPACK_ENCODER_STREAM_ERROR, and a resize evicts
nothing. The two inserts carry octets; the Rust `Event` cannot name them yet
(`Representable`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The decoder's table holds no entry (`Unfilled.qpack`). -/
theorem decoding_empty (h : Core c s a) : a.qpack.decoding.entries = [] := by
  rw [h.unfilled.qpack]

/-- The connection after Set Dynamic Table Capacity `n`. -/
def capacitySet (a : Http3Engine.Connection) (n : Nat) : Http3Engine.Connection :=
  { a with qpack := { a.qpack with decoding := a.qpack.decoding.resize n } }

/-- `receiveEncoder` on the peer's encoder stream, with the table empty. -/
theorem receive_encoder_named (h : Core c s a) {w : Nat} (named : a.peerEncoder = some w)
    (i : fictionet_engine_http3.EncoderInstruction) :
    Http3Engine.receiveEncoder c a w (encoderInstr i) =
      if s.config.table_capacity_bytes.val = 0 then Http3Engine.connectionError a (error .EncoderStream)
      else match i with
        | .SetCapacity n =>
          if n.val ≤ s.config.table_capacity_bytes.val then capacitySet a n.val
          else Http3Engine.connectionError a (error .EncoderStream)
        | .Duplicate _ => Http3Engine.connectionError a (error .EncoderStream) := by
  have he := decoding_empty h
  have ht := h.config.table
  unfold Http3Engine.receiveEncoder
  simp only [named, ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases z : s.config.table_capacity_bytes.val = 0
  · simp [Http3Engine.applyEncoder, ht, z, error]
  · simp only [z, ↓reduceIte]
    cases i with
    | SetCapacity n =>
      by_cases le : n.val ≤ s.config.table_capacity_bytes.val
      · simp [Http3Engine.applyEncoder, encoderInstr, ht, z, le, capacitySet, named]
      · simp [Http3Engine.applyEncoder, encoderInstr, ht, z, le, error]
    | Duplicate r =>
      simp [Http3Engine.applyEncoder, encoderInstr, ht, z, Http3Engine.nameReference, he, error]

/-- A resize changes no output and no charge. -/
theorem capacity_charge (h : Core c s a) (n : Nat) : ChargeOf s.charge (capacitySet a n) :=
  charge_same (a' := a) h rfl rfl rfl rfl

/-- `commit` of `Capacity n`: the engine keeps the capacity, the spec
resizes the empty table. -/
theorem capacity_core (h : Rel c s a) (n : U64) :
    Core c { s with decoder_capacity := n } (capacitySet a n.val) := by
  have he := decoding_empty h.toCore
  have hfit : Http3Engine.fitEntries n.val a.qpack.decoding.entries = [] := by
    rw [he]; simp [Http3Engine.fitEntries, Admission.trimOldest]
  exact { h.toCore with
    decoderCapacity := rfl
    unfilled := { h.unfilled with
      qpack := by
        simp only [capacitySet, Http3Engine.Table.resize, hfit]
        have hq := h.unfilled.qpack
        generalize a.qpack = q at hq ⊢
        rw [hq]
        } }

/-- `encoder`: an instruction on a stream that is not an encoder stream the
reader still reads has no step; on one that is not the peer's encoder stream
it closes the connection with H3_FRAME_UNEXPECTED; on the peer's encoder
stream, `receive_encoder_named`. Every plan steps to
`receiveEncoder c a w (encoderInstr i)`. -/
theorem live_encoder (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (i : fictionet_engine_http3.EncoderInstruction)
    (ready : Http3Engine.InputReady c a (.encoder w.val (encoderInstr i))) :
    ∃ o, Http3.prepare_live s (.Encoder w i) = ok o ∧ Prepared c s a (.encoder w.val (encoderInstr i)) o ∧
      ∀ p, o = some p →
        PreparedTo c s a (.encoder w.val (encoderInstr i)) p
          (Http3Engine.receiveEncoder c a w.val (encoderInstr i)) := by
  simp only [Http3.prepare_live, Http3.prepare_encoder]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ hp => by cases hp⟩
    cases hc with
    | encoder _ _ source =>
      obtain ⟨r, hr, _⟩ := source
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
    cases hro : rs[k.val].2.receiving_open with
    | false =>
      refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ hp => by cases hp⟩
      cases hc with
      | encoder _ _ source =>
        obtain ⟨r, hr, hro', _⟩ := source
        rw [hs] at hr; cases hr
        simp [row, hro] at hro'
    | true =>
      simp only [↓reduceIte]
      cases hkd : rs[k.val].2.kind
      case Encoder =>
        have source : Http3Engine.ParserSource a w.val .encoder :=
          ⟨_, hs, by simpa [row] using hro, by simp [row, hkd, kind]⟩
        have cstep := Http3Engine.CoreStep.encoder (c := c) a w.val (encoderInstr i) source
        simp only [fictionet_engine_http3.is_encoder, ↓reduceIte, holds_stream_spec, bind_ok]
        -- an error plan, with its successor named
        have err : ∀ (x : fictionet_engine_http3.Error),
            Http3Engine.receiveEncoder c a w.val (encoderInstr i) = Http3Engine.connectionError a (error x) →
            ∃ p, Http3.error s x = ok p ∧
              PreparedTo c s a (.encoder w.val (encoderInstr i)) p
                (Http3Engine.receiveEncoder c a w.val (encoderInstr i)) := by
          intro x e
          rw [e] at cstep ⊢
          exact error_to h closed ready x cstep
        by_cases named : s.peer_encoder.map (·.val) = some w.val
        · have named' : a.peerEncoder = some w.val := by rw [h.peerEncoder]; exact named
          have hre := receive_encoder_named h.toCore named' i
          simp only [named, ↓reduceIte]
          by_cases z : s.config.table_capacity_bytes = 0#u64
          · have zv : s.config.table_capacity_bytes.val = 0 := by rw [z]; rfl
            simp only [zv, ↓reduceIte] at hre
            obtain ⟨p, hp, pt⟩ := err _ hre
            exact ⟨some p, by simp [z, hp], pt.prepared, fun q hq => by cases hq; exact pt⟩
          have zv : s.config.table_capacity_bytes.val ≠ 0 := fun e => z (u64_val_inj (by rw [e]; rfl))
          simp only [zv, ↓reduceIte] at hre
          simp only [z, ↓reduceIte]
          cases i with
          | SetCapacity n =>
            by_cases le : n.val ≤ s.config.table_capacity_bytes.val
            · simp only [le, ↓reduceIte] at hre
              have hle : (n ≤ s.config.table_capacity_bytes) = True := by simp [u64_le, le]
              have cs : Http3Engine.CoreStep c a (.encoder w.val (encoderInstr (.SetCapacity n)))
                  (capacitySet a n.val) := by rw [← hre]; exact cstep
              have pt := some_to (t := .Capacity n) h closed ready cs (Or.inl closed)
                (capacity_charge h.toCore n.val)
                fun _ => ⟨{ s with decoder_capacity := n }, by simp [Http3.commit], rfl, capacity_core h n⟩
              refine ⟨some (.Capacity n, s.charge), by simp [le, u64_le], pt.prepared, fun q hq => ?_⟩
              cases hq; rw [hre]; exact pt
            · simp only [le, ↓reduceIte] at hre
              obtain ⟨p, hp, pt⟩ := err _ hre
              have hgt : ¬ (n ≤ s.config.table_capacity_bytes) := by simpa [u64_le] using le
              exact ⟨some p, by simp [hgt, hp], pt.prepared, fun q hq => by cases hq; exact pt⟩
          | Duplicate r =>
            obtain ⟨p, hp, pt⟩ := err _ hre
            exact ⟨some p, by simp [hp], pt.prepared, fun q hq => by cases hq; exact pt⟩
        · have e : Http3Engine.receiveEncoder c a w.val (encoderInstr i) =
              Http3Engine.connectionError a (error .FrameUnexpected) := by
            have : a.peerEncoder ≠ some w.val := by rw [h.peerEncoder]; exact named
            simp [Http3Engine.receiveEncoder, this, error]
          obtain ⟨p, hp, pt⟩ := err _ e
          exact ⟨some p, by simp [named, hp], pt.prepared, fun q hq => by cases hq; exact pt⟩
      all_goals
        simp only [fictionet_engine_http3.is_encoder, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ hp => by cases hp⟩
        cases hc with
        | encoder _ _ source =>
          obtain ⟨r, hr, _, hkr⟩ := source
          rw [hs] at hr; cases hr
          simp [row, hkd, kind] at hkr

#print axioms live_encoder

end Http3EngineRefines
