import Http3EngineRefines.Terminal

/-! # Peer streams

A peer opens a stream (`peerOpen`: RFC 9000 sections 2.1 and 4.6, RFC
9114 section 6.1) and names a unidirectional stream's type (`prefix`: RFC
9114 sections 6.2, 6.2.1 to 6.2.3, RFC 9204 section 4.2). -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem peer_parity_spec (h : Rel c s a) :
    Http3.peer_parity s = ok (if c.role = .client then 1#u64 else 0#u64) := by
  unfold Http3.peer_parity
  rw [client_spec, h.config.role]
  cases s.config.role <;> simp [role]

theorem peer_credit_spec (h : Rel c s a) (bidi : Bool) :
    Http3.peer_credit s bidi = ok (decide (Http3Engine.peerRowCount c a bidi <
      if bidi then c.maxBidirectional else c.maxUnidirectional)) := by
  unfold Http3.peer_credit
  cases bidi <;> simp [u64_lt, h.peerBidi, h.peerUni, h.config.maxBidirectional,
    h.config.maxUnidirectional]

/-- Request rows are peer bidirectional rows, so the engine's request count
is at most its peer bidirectional count. -/
theorem messages_le (h : Rel c s a) : s.messages.val ≤ s.peer_bidi.val := by
  rw [h.messages, h.peerBidi, peerRowCount_eq]
  apply List.countP_mono_left
  intro id _ hreq
  simp only [isRequest] at hreq
  cases hs : a.streams id with
  | none => simp [hs] at hreq
  | some r =>
    simp [hs] at hreq
    obtain ⟨_, hb, hl⟩ := h.requestsOpen id r hs hreq
    simp [peerPred, hb, hl]

/-- `CoreStep.peerOpen`. -/
theorem peer_open_took (h : Rel c s a) (roomL : a.lower.length < LOWER.val)
    (roomU : a.upper.length < UPPER.val) (w : U64) :
    ∃ b s', Http3.peer_open s w = ok (b, s') ∧ Took c s a (.peerOpen w.val) b s' := by
  obtain ⟨v, hv, hvv⟩ := varint_le w
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  obtain ⟨m2, hm2, hm2v⟩ := u64_rem2 w
  unfold Http3.peer_open
  have hlt2 : (m4 < 2#u64) ↔ w.val % 4 < 2 := by rw [u64_lt, hm4v]; rfl
  simp only [peer_parity_spec h, absent_spec s h.distinct, hm4, peer_credit_spec h, hv, hm2, bind_ok]
  have hbidi : decide (m4 < 2#u64) = decide (w.val % 4 < 2) := decide_eq_decide.mpr hlt2
  rw [hbidi]
  by_cases hgo : Http3Engine.ProviderPeerStream c w.val ∧
      lookup s.rows.rows.val w.val = none ∧ Http3Engine.PeerOpenCredit c a w.val
  · obtain ⟨⟨hvar, hpar⟩, hl, hcredit⟩ := hgo
    have hpar' : m2 = (if c.role = .client then 1#u64 else 0#u64) := by
      apply UScalar.eq_of_val_eq; rw [hm2v, hpar]; split <;> rfl
    have hcond : (decide (w ≤ v) && decide (m2 = if c.role = .client then 1#u64 else 0#u64) &&
        (lookup s.rows.rows.val w.val).isNone &&
        decide (Http3Engine.peerRowCount c a (decide (w.val % 4 < 2)) <
          if decide (w.val % 4 < 2) = true then c.maxBidirectional else c.maxUnidirectional)) = true := by
      have hc' : Http3Engine.peerRowCount c a (decide (w.val % 4 < 2)) <
          if decide (w.val % 4 < 2) = true then c.maxBidirectional else c.maxUnidirectional := by
        have hc0 := hcredit
        unfold Http3Engine.PeerOpenCredit at hc0
        by_cases hb : w.val % 4 < 2
        · simp only [hb, decide_true, ↓reduceIte] at hc0 ⊢; exact hc0
        · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢; exact hc0
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
      exact ⟨⟨⟨hvv.mpr hvar, hpar'⟩, hl⟩, hcredit⟩
    simp only [hcond, ↓reduceIte]
    have fresh : Http3Engine.ProviderFreshStream a w.val :=
      ⟨stream_none h w hl, fun push _ hp => by rw [h.pushes push] at hp; cases hp⟩
    have step := Http3Engine.CoreStep.peerOpen (c := c) a w.val ⟨hvar, hpar⟩ fresh hcredit
    have hvarN : w.val ≤ 4611686018427387903 := by
      simpa [Http3Engine.ProviderStreamId, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max] using hvar
    have hnotlocal : ¬ (w.val % 2 = if c.role = .client then 0 else 1) := by
      rw [hpar]; split <;> simp
    by_cases h1 : m4 = 1#u64
    · have h1v : w.val % 4 = 1 := by rw [← hm4v, h1]; rfl
      obtain ⟨s', hs', hr⟩ := connection_error_rel h roomL roomU .StreamCreation
      refine ⟨true, s', by simp [h1, hs'], took_step step ?_⟩
      have e : Http3Engine.peerOpen c a w.val = Http3Engine.connectionError a (error .StreamCreation) := by
        unfold Http3Engine.peerOpen
        simp [stream_none h w hl, hvar, hnotlocal, h1v, error]
      rw [e]; exact hr
    · have h1v : w.val % 4 ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [hm4v, e]; rfl))
      simp only [h1, ↓reduceIte, has_vacancy_spec, bind_ok]
      cases hvac : (s.rows.rows.val.findIdx? Option.isNone).isSome with
      | false => exact ⟨false, s, by simp, took_refused⟩
      | true =>
        simp only [↓reduceIte]
        by_cases hb : w.val % 4 < 2
        · -- A client-initiated bidirectional stream at a server: a request.
          have hb' : m4 < 2#u64 := hlt2.mpr hb
          have h0 : w.val % 4 = 0 := by omega
          have hserver : c.role = .server := by
            by_contra hc
            have : c.role = .client := by cases hr : c.role <;> simp_all
            rw [this] at hpar; simp at hpar; omega
          let rowv : fictionet_engine_http3.Row := ⟨.Request, false, true, true, false⟩
          obtain ⟨t, ht, hd, hlook, hperm⟩ := add_row_ok s h.distinct w hl hvac rowv
          have hpb : s.peer_bidi.val + 1 < 2 ^ 64 := by
            have := s.config.max_bidirectional.hmax
            have hc := hcredit; unfold Http3Engine.PeerOpenCredit at hc
            simp only [hb, decide_true, ↓reduceIte] at hc
            rw [← h.peerBidi, h.config.maxBidirectional] at hc
            scalar_tac
          obtain ⟨pb, hpbo, hpbv⟩ := u64_add s.peer_bidi 1#u64 (by simpa using hpb)
          have hml := messages_le h
          obtain ⟨mm, hmmo, hmmv⟩ := u64_add s.messages 1#u64 (by simp; omega)
          have hlocal : Http3Engine.localStreamId c w.val = false := by
            simp [Http3Engine.localStreamId, hserver]; omega
          have hr := rel_put_new h w rowv t hd hlook hperm hl pb s.peer_uni mm
            (by rw [hpbv]; simp [peerPred, hlocal, hb])
            (by simp [peerPred, hlocal, hb])
            (by rw [hmmv]; simp [rowv, kind])
            (fun _ => ⟨hserver, rfl, hb, hlocal⟩)
          refine ⟨true, { { s with rows := t } with peer_bidi := pb, messages := mm },
            by simp only [rowv] at ht; simp [hb', ht, hpbo, hmmo], took_step step ?_⟩
          have e : Http3Engine.peerOpen c a w.val =
              Http3Engine.putStream a w.val (row rowv) := by
            unfold Http3Engine.peerOpen
            simp [stream_none h w hl, hvarN, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max,
              hnotlocal, h1v, h0, h.sentGoaway, row, rowv, kind]
          rw [e]; exact hr
        · -- A peer unidirectional stream: its type is still to come.
          have hb' : ¬ m4 < 2#u64 := fun e => hb (hlt2.mp e)
          let rowv : fictionet_engine_http3.Row := ⟨.Prefix, false, true, false, false⟩
          obtain ⟨t, ht, hd, hlook, hperm⟩ := add_row_ok s h.distinct w hl hvac rowv
          have hpu : s.peer_uni.val + 1 < 2 ^ 64 := by
            have := s.config.max_unidirectional.hmax
            have hc := hcredit; unfold Http3Engine.PeerOpenCredit at hc
            simp only [hb, decide_false, ↓reduceIte] at hc
            rw [← h.peerUni, h.config.maxUnidirectional] at hc
            scalar_tac
          obtain ⟨pu, hpuo, hpuv⟩ := u64_add s.peer_uni 1#u64 (by simpa using hpu)
          have hlocal : Http3Engine.localStreamId c w.val = false := by
            simp only [Http3Engine.localStreamId, beq_eq_false_iff_ne]
            exact hnotlocal
          have hr := rel_put_new h w rowv t hd hlook hperm hl s.peer_bidi pu s.messages
            (by simp [peerPred, hlocal, hb])
            (by rw [hpuv]; simp [peerPred, hlocal, hb])
            (by simp [rowv, kind])
            (fun hk => by simp [rowv, kind] at hk)
          refine ⟨true, { { s with rows := t } with peer_uni := pu },
            by simp only [rowv] at ht; simp [hb', ht, hpuo], took_step step ?_⟩
          have e : Http3Engine.peerOpen c a w.val =
              Http3Engine.putStream a w.val (row rowv) := by
            unfold Http3Engine.peerOpen
            have h0 : w.val % 4 ≠ 0 := by omega
            simp [stream_none h w hl, hvarN, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max,
              hnotlocal, h1v, h0, row, rowv, kind]
          rw [e]; exact hr
  · have hcond : (decide (w ≤ v) && decide (m2 = if c.role = .client then 1#u64 else 0#u64) &&
        (lookup s.rows.rows.val w.val).isNone &&
        decide (Http3Engine.peerRowCount c a (decide (w.val % 4 < 2)) <
          if decide (w.val % 4 < 2) = true then c.maxBidirectional else c.maxUnidirectional)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨⟨hle, hpar⟩, hl⟩, hcr⟩ := hc
      refine ⟨⟨hvv.mp hle, ?_⟩, hl, ?_⟩
      · rw [← hm2v, hpar]; split <;> rfl
      · simpa [Http3Engine.PeerOpenCredit] using hcr
    exact ⟨false, s, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], took_refused⟩

end Http3EngineRefines
