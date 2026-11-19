import Http3EngineRefines.Encoder

/-! # An encoder instruction from the application

Both sides of `prepare_live` for `encode` (RFC 9204 sections 3.2.3 and 4.3,
`CanEncodeInstruction` and `encodeInstruction`), the plan with its successor
named. The spec steps only with the local encoder stream open and a nonzero
maximum table capacity from the peer: Set Dynamic Table Capacity up to that
maximum resizes the encoder's table and queues the instruction on the local
encoder stream, an application command (`Output.Mandatory` is false for it).
The encoder's table holds no entry (`Unfilled.qpack`: the engine sends no
insert yet), so a resize evicts nothing (`EvictionAllowed` holds) and a
Duplicate names no entry: no step. Set Dynamic Table Capacity names no field
line, so the spec's `source` is `none`. The two inserts carry octets; the
Rust `Event` cannot name them yet (`Representable`). So this is two-sided
for Set Dynamic Table Capacity on the empty table only: the Duplicate arm's
"no step" and `EvictionAllowed` both rest on the table pinned empty by
`Unfilled.qpack`, and a Duplicate that succeeds or a resize that evicts
(RFC 9204 section 2.1.1) waits for 3d, which relates the entries. The
witness run is `encode_run` (`EncodeRuns.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The encoder's table holds no entry (`Unfilled.qpack`). -/
theorem encoding_empty (h : Core c s a) : a.qpack.encoding = { capacity := a.qpack.encoding.capacity } := by
  have hq := h.unfilled.qpack
  generalize a.qpack = q at hq ⊢
  rw [hq]

/-- The encoder's table after Set Dynamic Table Capacity `n`, before the
instruction is queued. -/
def encoderSized (a : Http3Engine.Connection) (n : Nat) : Http3Engine.Connection :=
  { a with qpack := { a.qpack with encoding := a.qpack.encoding.resize n } }

/-- The successor of `encode (.setCapacity n) none` on local encoder stream `e`. -/
theorem encode_eq {e : Nat} (he : a.localEncoder = some e) (n : Nat) :
    Http3Engine.encodeInstruction a (.setCapacity n) (a.qpack.encoding.resize n) =
      Http3Engine.emit (encoderSized a n) [.encoder e (.setCapacity n)] [] := by
  simp [Http3Engine.encodeInstruction, encoderSized, he]

/-- Resizing a table with no entry evicts nothing. -/
theorem resize_empty (k n : Nat) : (({ capacity := k } : Http3Engine.Table).resize n) = { capacity := n } := by
  rfl

theorem sized_qpack (h : Core c s a) (n : Nat) :
    (encoderSized a n).qpack = { a.qpack with encoding := { capacity := n } } := by
  simp only [encoderSized]
  rw [encoding_empty h, resize_empty]

/-- The resize keeps the relation: the engine keeps the capacity. -/
theorem sized_core (h : Core c s a) (n : U64) :
    Core c { s with encoder_capacity := n } (encoderSized a n.val) := by
  have hs := sized_qpack h n.val
  exact { h with
    encoderCapacity := by rw [hs]
    unfilled := { h.unfilled with
      qpack := by
        rw [hs]
        have hq := h.unfilled.qpack
        generalize a.qpack = q at hq ⊢
        rw [hq] } }

theorem sized_charge (h : Core c s a) (n : Nat) : ChargeOf s.charge (encoderSized a n) := by
  obtain ⟨cA, cM, cU, cO, cAI, cUI⟩ := charge_same (a' := a) h rfl rfl rfl rfl
  have hd : Output.deferred (encoderSized a n) = Output.deferred a := by
    simp [Output.deferred, encoderSized]
  exact ⟨cA, by rw [hd]; exact cM, cU, cO, cAI, cUI⟩

theorem encode_lower (c : Http3Engine.Config) (e n : U64) :
    lower c (.Encoder e (.SetCapacity n)) = .encoder e.val (.setCapacity n.val) := rfl

/-- The queued instruction costs one in the application budget and one
application descriptor. -/
theorem encode_charges (l : List Http3Engine.Lower) (e n : Nat) :
    Output.applicationCharge (l ++ [.encoder e (.setCapacity n)]) = Output.applicationCharge l + 1 ∧
      Output.applicationItems (l ++ [.encoder e (.setCapacity n)]) = Output.applicationItems l + 1 ∧
      Output.mandatoryCharge (l ++ [.encoder e (.setCapacity n)]) = Output.mandatoryCharge l := by
  refine ⟨?_, ?_, ?_⟩
  · rw [app_snoc]; simp [Output.Mandatory, Output.lower]
  · rw [items_snoc]; simp [Output.Mandatory]
  · rw [man_snoc]; simp [Output.Mandatory]

/-- The charge of the successor. -/
theorem encode_chargeOf (h : Core c s a) {e : Nat} (n : Nat) (ch : fictionet_engine_http3.Charge)
    (hA : ch.application.val = s.charge.application.val + 1)
    (hI : ch.application_items.val = s.charge.application_items.val + 1)
    (hM : ch.mandatory = s.charge.mandatory) (hU : ch.upper = s.charge.upper)
    (hUI : ch.upper_items = s.charge.upper_items) :
    ChargeOf ch (Http3Engine.emit (encoderSized a n) [.encoder e (.setCapacity n)] []) := by
  obtain ⟨cA, cM, cU, cO, cAI, cUI⟩ := sized_charge h n
  obtain ⟨oA, oI, oM⟩ := encode_charges (encoderSized a n).lower e n
  have hd : Output.deferred (Http3Engine.emit (encoderSized a n) [.encoder e (.setCapacity n)] []) =
      Output.deferred (encoderSized a n) := by
    simp [Output.deferred, Http3Engine.emit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Http3Engine.emit]; rw [oA, hA, cA]
  · rw [hd]; simp only [Http3Engine.emit]; rw [oM, hM, cM]
  · simp only [Http3Engine.emit, List.append_nil]; rw [hU, cU]
  · simpa [Http3Engine.emit] using cO
  · simp only [Http3Engine.emit]; rw [oI, hI, cAI]
  · simp only [Http3Engine.emit, List.append_nil]; rw [hUI, cUI]

/-- `commit` of `EncoderCapacity`: the engine keeps the capacity and queues
the instruction. -/
theorem encode_commit (h : Core c s a) (e n : U64)
    (bnd : Output.Bounded (capacity s.config)
      (Http3Engine.emit (encoderSized a n.val) [.encoder e.val (.setCapacity n.val)] [])) :
    ∃ s', Http3.commit s (.EncoderCapacity e n) = ok s' ∧ s'.config = s.config ∧
      Core c s' (Http3Engine.emit (encoderSized a n.val) [.encoder e.val (.setCapacity n.val)] []) := by
  have hc := sized_core h n
  obtain ⟨b1, b2, _, _, b5, _⟩ := bnd
  have hd : Output.deferred (Http3Engine.emit (encoderSized a n.val) [.encoder e.val (.setCapacity n.val)] []) =
      Output.deferred (encoderSized a n.val) := by
    simp [Output.deferred, Http3Engine.emit]
  rw [hd] at b2
  simp only [Http3Engine.emit] at b1 b2 b5
  obtain ⟨s', hs', hcfg, hcore⟩ := command_core hc (.Encoder e (.SetCapacity n))
    ⟨by rw [encode_lower]; exact b1, by rw [encode_lower]; exact b2, by rw [encode_lower]; exact b5⟩
    (fun _ => by rw [encode_lower]; rfl)
  rw [encode_lower] at hcore
  exact ⟨s', by simp [Http3.commit, hs'], hcfg, hcore⟩

/-- `encode`: no step without the local encoder stream, with a peer maximum
of zero, for a capacity past it, or for a Duplicate (the table holds no
entry); otherwise Set Dynamic Table Capacity is taken to `encodeInstruction`.
-/
theorem live_encode (h : Rel c s a) (closed : a.closed = false)
    (i : fictionet_engine_http3.EncoderInstruction)
    (ready : Http3Engine.InputReady c a (.encode (encoderInstr i) none)) :
    ∃ o, Http3.prepare_live s (.Encode i) = ok o ∧ Prepared c s a (.encode (encoderInstr i) none) o ∧
      ∀ p, o = some p → ∃ next,
        PreparedTo c s a (.encode (encoderInstr i) none) p (Http3Engine.encodeInstruction a (encoderInstr i) next) := by
  have nostep : (∀ next, ¬ Http3Engine.CanEncodeInstruction c a (encoderInstr i) none next) →
      Prepared c s a (.encode (encoderInstr i) none) none := fun hn =>
    none_of (fun a' hc => by
      cases hc with
      | encode _ _ next valid => exact hn next valid) (by simp) (by simp)
  have he := encoding_empty h.toCore
  have hps := h.peerSettings
  simp only [Http3.prepare_live, Http3.prepare_encode]
  cases hl : s.local_encoder with
  | none =>
    have hle : a.localEncoder = none := by rw [h.localEncoder, hl]; rfl
    exact ⟨none, rfl, nostep (fun _ v => v.1 hle), fun _ hp => by cases hp⟩
  | some e =>
    have hle : a.localEncoder = some e.val := by rw [h.localEncoder, hl]; rfl
    simp only
    have htab : a.peerSettings.table = s.peer_settings.table.val := by rw [hps]; rfl
    by_cases z : s.peer_settings.table = 0#u64
    · have zv : a.peerSettings.table = 0 := by rw [htab, z]; rfl
      refine ⟨none, by simp [z], nostep (fun _ v => ?_), fun _ hp => by cases hp⟩
      have happ := v.2.1
      simp [Http3Engine.applyEncoder, zv] at happ
    have zv : a.peerSettings.table ≠ 0 := fun e' => z (u64_val_inj (by rw [← htab, e']; rfl))
    have zv' : s.peer_settings.table.val ≠ 0 := by rw [← htab]; exact zv
    simp only [z, ↓reduceIte]
    cases i with
    | SetCapacity n =>
      by_cases le : n.val ≤ s.peer_settings.table.val
      · have hle' : (n ≤ s.peer_settings.table) = True := by simp [u64_le, le]
        have happ : Http3Engine.applyEncoder c.staticTable a.peerSettings.table a.qpack.encoding
            (encoderInstr (.SetCapacity n)) = some (a.qpack.encoding.resize n.val) := by
          simp [Http3Engine.applyEncoder, encoderInstr, zv, zv', htab, le]
        have evict : Http3Engine.EvictionAllowed a.qpack (a.qpack.encoding.resize n.val) := by
          intro x hx; rw [he] at hx; cases hx
        have valid : Http3Engine.CanEncodeInstruction c a (encoderInstr (.SetCapacity n)) none
            (a.qpack.encoding.resize n.val) :=
          ⟨by rw [hle]; simp, happ, evict, fun _ hf => by cases hf⟩
        have cs := Http3Engine.CoreStep.encode (c := c) a _ none _ valid
        rw [show encoderInstr (.SetCapacity n) = .setCapacity n.val from rfl, encode_eq hle] at cs
        obtain ⟨ha', _, _⟩ := bounded_lt h
        have hitems : s.charge.application_items.val < 2 ^ 62 := by
          have := h.applicationItems
          have := h.bounded.2.2.2.2.1
          have := h.fits.lowerItems
          simp only [capacity] at *
          omega
        obtain ⟨i1, hi1, hi1v⟩ := u64_add s.charge.application 1#u64 (by simp; omega)
        obtain ⟨i2, hi2, hi2v⟩ := u64_add s.charge.application_items 1#u64 (by simp; omega)
        have pt := some_to (t := .EncoderCapacity e n)
          (ch := { s.charge with application := i1, application_items := i2 }) h closed ready cs
          (Or.inr (by simp [Http3Engine.emit, encoderSized]))
          (encode_chargeOf h.toCore n.val _ (by rw [hi1v]; rfl) (by rw [hi2v]; rfl) rfl rfl rfl)
          (encode_commit h.toCore e n)
        refine ⟨some (.EncoderCapacity e n, { s.charge with application := i1, application_items := i2 }),
          by simp [le, u64_le, hi1, hi2], pt.prepared, fun q hq => ⟨a.qpack.encoding.resize n.val, ?_⟩⟩
        cases hq
        rw [show encoderInstr (.SetCapacity n) = .setCapacity n.val from rfl, encode_eq hle]
        exact pt
      · have hgt : ¬ (n ≤ s.peer_settings.table) := by simpa [u64_le] using le
        refine ⟨none, by simp [hgt], nostep (fun _ v => ?_), fun _ hp => by cases hp⟩
        have happ := v.2.1
        simp [Http3Engine.applyEncoder, encoderInstr, zv, zv', htab, le] at happ
    | Duplicate r =>
      refine ⟨none, by simp, nostep (fun _ v => ?_), fun _ hp => by cases hp⟩
      have happ := v.2.1
      rw [he] at happ
      simp [Http3Engine.applyEncoder, encoderInstr, zv, Http3Engine.nameReference] at happ

#print axioms live_encode

end Http3EngineRefines
