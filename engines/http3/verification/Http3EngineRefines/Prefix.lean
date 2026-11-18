import Http3EngineRefines.Peers

/-! # A peer stream's type, and row retirement

`CoreStep.prefix` (`peerPrefix`, RFC 9114 sections 6.2 and 6.2.1 to 6.2.3,
RFC 9204 section 4.2) and `CoreStep.retireStream`. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- A waiting row given its type. -/
theorem retype (h : Rel c s a) (w : U64) (r : fictionet_engine_http3.Row)
    (hl : lookup s.rows.rows.val w.val = some r) (hk : r.kind = .Prefix)
    (k : fictionet_engine_http3.Kind) (hq : kind k ≠ .request) :
    ∃ s', Http3.set_row s w { r with kind := k } = ok s' ∧
      Rel c s' (Http3Engine.putStream a w.val { row r with kind := kind k }) := by
  obtain ⟨t, ht, hd, hlook, hkeys⟩ := set_row_ok s h.distinct w r hl { r with kind := k }
  refine ⟨_, ht, rel_put_old h w r _ t hl hd hlook hkeys ?_ (fun e => absurd e hq)⟩
  simp [hk, kind]
  cases k <;> simp_all [kind]

/-- The spec's `peerPrefix` on a waiting row, by type. -/
theorem peer_prefix_eq (hs : a.streams w = some r) (hk : r.kind = .prefix) (n : Nat) (stop : Bool) :
    Http3Engine.peerPrefix c a w n stop =
      if n = 0 then
        (if a.peerControl ≠ none then Http3Engine.connectionError a .streamCreation
         else { Http3Engine.putStream a w { r with kind := .control } with peerControl := some w })
      else if n = 1 then
        (if c.role = .server then Http3Engine.connectionError a .streamCreation
         else Http3Engine.putStream a w { r with kind := .pushPrefix })
      else if n = 2 then
        (if a.peerEncoder ≠ none then Http3Engine.connectionError a .streamCreation
         else { Http3Engine.putStream a w { r with kind := .encoder } with peerEncoder := some w })
      else if n = 3 then
        (if a.peerDecoder ≠ none then Http3Engine.connectionError a .streamCreation
         else { Http3Engine.putStream a w { r with kind := .decoder } with peerDecoder := some w })
      else Http3Engine.emit (Http3Engine.putStream a w { r with kind := .ignored })
        (if stop then [.stop w .streamCreation] else []) [] := by
  unfold Http3Engine.peerPrefix
  rw [hs]
  simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> simp_all

theorem is_server_spec (h : Rel c s a) :
    Http3.is_server s = ok (decide (c.role = .server)) := by
  unfold Http3.is_server
  rw [client_spec, h.config.role]
  cases s.config.role <;> simp [role]

/-- A type named on a waiting row: the spec's choice for each type value. -/
theorem prefix_valid (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w k : U64) (stop : Bool) (r : fictionet_engine_http3.Row)
    (hl : lookup s.rows.rows.val w.val = some r) (hk : r.kind = .Prefix)
    (hvar : Http3Engine.VarInt k.val) (hro : r.receiving_open = true) :
    ∃ s', Http3.prefix s w k stop = ok (true, s') ∧
      Rel c s' (Http3Engine.peerPrefix c a w.val k.val stop) := by
  obtain ⟨v, hv, hvv⟩ := varint_le k
  have hs := stream_of_lookup h w r hl
  have hrk : (row r).kind = .prefix := by simp [row, hk, kind]
  rw [peer_prefix_eq (c := c) (stop := stop) hs hrk k.val]
  unfold Http3.prefix
  simp only [row_spec, hl, bind_ok, hk, hv, eq_true (hvv.mpr hvar), decide_true, hro, Bool.and_self,
    ↓reduceIte]
  have err := connection_error_rel h roomL roomU .StreamCreation
  have k0 : (k = 0#u64) ↔ k.val = 0 := by rw [u64_eq]; rfl
  have k1 : (k = 1#u64) ↔ k.val = 1 := by rw [u64_eq]; rfl
  have k2 : (k = 2#u64) ↔ k.val = 2 := by rw [u64_eq]; rfl
  have k3 : (k = 3#u64) ↔ k.val = 3 := by rw [u64_eq]; rfl
  by_cases e0 : k.val = 0
  · simp only [eq_true (k0.mpr e0), e0, ↓reduceIte, holds_some_spec, bind_ok]
    by_cases hp : s.peer_control.isSome = true
    · have hp' : a.peerControl ≠ none := by rw [h.peerControl]; cases hc : s.peer_control <;> simp_all
      obtain ⟨s', hs', hr⟩ := err
      exact ⟨s', by simp [hp, hs'], by simpa [hp', error] using hr⟩
    · have hp' : a.peerControl = none := by rw [h.peerControl]; cases hc : s.peer_control <;> simp_all
      obtain ⟨s1, hs1, hr1⟩ := retype h w r hl hk .Control (by simp [kind])
      simp only [hro] at hs1
      refine ⟨{ s1 with peer_control := some w }, by simp [hp, hs1], ?_⟩
      simp only [hp', ne_eq, not_true_eq_false, ↓reduceIte]
      exact { hr1 with peerControl := rfl }
  · simp only [eq_false ((not_congr k0).mpr e0), e0, ↓reduceIte]
    by_cases e1 : k.val = 1
    · simp only [eq_true (k1.mpr e1), e1, ↓reduceIte, is_server_spec h, bind_ok]
      by_cases hsv : c.role = .server
      · obtain ⟨s', hs', hr⟩ := err
        exact ⟨s', by simp [hsv, hs'], by simpa [hsv, error] using hr⟩
      · obtain ⟨s1, hs1, hr1⟩ := retype h w r hl hk .PushPrefix (by simp [kind])
        exact ⟨s1, by simp only [hro] at hs1; simp [hsv, hs1], by simpa [hsv, kind] using hr1⟩
    · simp only [eq_false ((not_congr k1).mpr e1), e1, ↓reduceIte]
      by_cases e2 : k.val = 2
      · simp only [eq_true (k2.mpr e2), e2, ↓reduceIte, holds_some_spec, bind_ok]
        by_cases hp : s.peer_encoder.isSome = true
        · have hp' : a.peerEncoder ≠ none := by rw [h.peerEncoder]; cases hc : s.peer_encoder <;> simp_all
          obtain ⟨s', hs', hr⟩ := err
          exact ⟨s', by simp [hp, hs'], by simpa [hp', error] using hr⟩
        · have hp' : a.peerEncoder = none := by rw [h.peerEncoder]; cases hc : s.peer_encoder <;> simp_all
          obtain ⟨s1, hs1, hr1⟩ := retype h w r hl hk .Encoder (by simp [kind])
          simp only [hro] at hs1
          refine ⟨{ s1 with peer_encoder := some w }, by simp [hp, hs1], ?_⟩
          simp only [hp', ne_eq, not_true_eq_false, ↓reduceIte]
          exact { hr1 with peerEncoder := rfl }
      · simp only [eq_false ((not_congr k2).mpr e2), e2, ↓reduceIte]
        by_cases e3 : k.val = 3
        · simp only [eq_true (k3.mpr e3), e3, ↓reduceIte, holds_some_spec, bind_ok]
          by_cases hp : s.peer_decoder.isSome = true
          · have hp' : a.peerDecoder ≠ none := by rw [h.peerDecoder]; cases hc : s.peer_decoder <;> simp_all
            obtain ⟨s', hs', hr⟩ := err
            exact ⟨s', by simp [hp, hs'], by simpa [hp', error] using hr⟩
          · have hp' : a.peerDecoder = none := by rw [h.peerDecoder]; cases hc : s.peer_decoder <;> simp_all
            obtain ⟨s1, hs1, hr1⟩ := retype h w r hl hk .Decoder (by simp [kind])
            simp only [hro] at hs1
            refine ⟨{ s1 with peer_decoder := some w }, by simp [hp, hs1], ?_⟩
            simp only [hp', ne_eq, not_true_eq_false, ↓reduceIte]
            exact { hr1 with peerDecoder := rfl }
        · simp only [eq_false ((not_congr k3).mpr e3), e3, ↓reduceIte]
          obtain ⟨s1, hs1, hr1⟩ := retype h w r hl hk .Ignored (by simp [kind])
          simp only [hro] at hs1
          cases stop with
          | false =>
            refine ⟨s1, by simp [hs1], ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, emit_nil]
            simpa [kind] using hr1
          | true =>
            obtain ⟨d, hd, hr2⟩ := command_rel hr1 (by simpa [Http3Engine.putStream] using roomL)
              (.Stop w .StreamCreation) rfl
            refine ⟨{ s1 with lower := d }, by simp [hs1, hd], ?_⟩
            simpa [kind, lower, error] using hr2

/-- `CoreStep.prefix`. -/
theorem prefix_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w k : U64) (stop : Bool) :
    ∃ b s', Http3.prefix s w k stop = ok (b, s') ∧ Took c s a (.prefix w.val k.val stop) b s' := by
  obtain ⟨v, hv, hvv⟩ := varint_le k
  cases hl : lookup s.rows.rows.val w.val with
  | none =>
    refine ⟨false, s, ?_, took_refused⟩
    unfold Http3.prefix
    simp [row_spec, hl]
  | some r =>
    by_cases hgo : Http3Engine.VarInt k.val ∧ r.receiving_open = true ∧ r.kind = .Prefix
    · obtain ⟨hvar, hro, hk⟩ := hgo
      obtain ⟨s', hrun, hr⟩ := prefix_valid h roomL roomU w k stop r hl hk hvar hro
      have source : Http3Engine.ParserSource a w.val .prefix :=
        ⟨row r, stream_of_lookup h w r hl, hro, by simp [row, hk, kind]⟩
      exact ⟨true, s', hrun, took_step (.prefix a w.val k.val stop hvar source) hr⟩
    · refine ⟨false, s, ?_, took_refused⟩
      unfold Http3.prefix
      simp only [row_spec, hl, bind_ok, hv]
      cases hk : r.kind with
      | Request | Control | Encoder | Decoder | PushPrefix | Ignored => simp
      | Prefix =>
        have hn : ¬ (decide (k ≤ v) && r.receiving_open) = true := by
          intro hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hgo ⟨hvv.mp hc.1, hc.2, hk⟩
        simp only [bind_ok, Bool.and_true, eq_false hn, Bool.false_eq_true, ↓reduceIte]

end Http3EngineRefines
