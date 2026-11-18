import Http3EngineRefines.Startup

/-! # A critical stream opens

The provider completes the request for the control, encoder or decoder
stream: its row is added and its stream type queued, the control stream's
SETTINGS right after it and ahead of everything else (RFC 9114 sections
6.2.1 and 7.2.4.2, RFC 9204 section 4.2). -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem critical_of_ticket_spec (t : U64) :
    fictionet_engine_http3.critical_of_ticket t =
      ok (if t.val = 0 then some .Control else if t.val = 1 then some .Encoder
        else if t.val = 2 then some .Decoder else none) := by
  unfold fictionet_engine_http3.critical_of_ticket
  by_cases h0 : t.val = 0
  · have : t = 0#u64 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
    simp [this]
  · have n0 : t ≠ 0#u64 := fun e => h0 (by rw [e]; rfl)
    by_cases h1 : t.val = 1
    · have : t = 1#u64 := UScalar.eq_of_val_eq (by rw [h1]; rfl)
      simp [this]
    · have n1 : t ≠ 1#u64 := fun e => h1 (by rw [e]; rfl)
      by_cases h2 : t.val = 2
      · have : t = 2#u64 := UScalar.eq_of_val_eq (by rw [h2]; rfl)
        simp [this]
      · have n2 : t ≠ 2#u64 := fun e => h2 (by rw [e]; rfl)
        simp [n0, n1, n2, h0, h1, h2]

theorem critical_of_ticket_some {t : U64} {k : fictionet_engine_http3.Critical}
    (h : (if t.val = 0 then some fictionet_engine_http3.Critical.Control else if t.val = 1 then some .Encoder
        else if t.val = 2 then some .Decoder else none) = some k) :
    t.val = (critical k).ticket := by
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · cases h

theorem varint_le (w : U64) :
    ∃ v : U64, fictionet_engine_http3.VARINT_MAX = ok v ∧ ((w ≤ v) ↔ Http3Engine.VarInt w.val) := by
  obtain ⟨v, hv, hvv⟩ := varint_max
  refine ⟨v, hv, ?_⟩
  rw [u64_le, hvv]
  simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

/-- `FreshUni`, as the engine decides it. -/
theorem fresh_uni_spec (h : Rel c s a) (w : U64) :
    ∃ b, Http3.fresh_uni s w = ok b ∧ (b = true ↔ Http3Engine.FreshUni c a w.val) := by
  obtain ⟨v, hv, hvv⟩ := varint_le w
  obtain ⟨m, hm, hmv⟩ := u64_rem4 w
  unfold Http3.fresh_uni
  have hparity : ((if decide (role s.config.role = Http3Spec.Role.client) = true then
      (ok 2#u64 : Result U64) else ok 3#u64)) =
      ok (if c.role = .client then 2#u64 else 3#u64) := by
    rw [h.config.role]; split <;> simp_all
  simp only [client_spec, bind_ok, hparity, absent_spec s h.distinct, hv, holds_stream_spec, hm]
  refine ⟨_, rfl, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Option.isNone_iff_eq_none]
  unfold Http3Engine.FreshUni
  rw [h.streams, h.availableUni]
  constructor
  · rintro ⟨⟨⟨hle, hl⟩, hav⟩, hpar⟩
    refine ⟨hvv.mp hle, by rw [hl]; rfl, hav, ?_⟩
    rw [u64_eq, hmv] at hpar
    split <;> simp_all
  · rintro ⟨hle, hl, hav, hpar⟩
    refine ⟨⟨⟨hvv.mpr hle, ?_⟩, hav⟩, ?_⟩
    · cases hlk : lookup s.rows.rows.val w.val with
      | none => rfl
      | some _ => rw [hlk] at hl; cases hl
    · rw [u64_eq, hmv]
      split <;> simp_all

theorem dispatched_spec (h : Rel c s a) (r : fictionet_engine_http3.OpenRequest) :
    ∃ b, Http3.dispatched s r = ok b ∧ (b = true ↔ Http3Engine.Lower.requestOpen (request r) ∉ a.lower) := by
  obtain ⟨xs, hxs, hxa, _⟩ := lower_length h
  refine ⟨_, unqueued_spec c s.lower xs hxs _, ?_⟩
  rw [request_not_queued c xs r, hxa]

end Http3EngineRefines
