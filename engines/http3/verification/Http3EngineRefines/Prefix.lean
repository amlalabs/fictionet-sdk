import Http3EngineRefines.Retire

/-! # The stream type of a peer unidirectional stream

Both sides of `prepare_live` for `prefix` (`peerPrefix`): the control,
push, encoder and decoder types, a second critical stream of one type
(H3_STREAM_CREATION_ERROR), a push stream to a server, and unknown types,
which are read and discarded or stopped (RFC 9114 sections 6.2 and 9; RFC
9204 section 4.2). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- A stream whose type has not arrived gets one. -/
theorem set_type_rows (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hp : kind rs[k.val].2.kind = .prefix) (K : fictionet_engine_http3.Kind) (hK : kind K ≠ .request) :
    ∃ r', fictionet_engine_http3.rows.Rows.set fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows k
        { rs[k.val].2 with kind := K } = ok r' ∧
      Core c { s with rows := r' } (Http3Engine.putStream a rs[k.val].1.val { row rs[k.val].2 with kind := kind K }) := by
  have hold : a.streams rs[k.val].1.val = some (row rs[k.val].2) := by
    rw [hst]; exact lookup_at rs hnd k.val hk
  exact set_core h rs hrs hnd hids hst k hk { rs[k.val].2 with kind := K }
    (by simp [hp, hK]) (fun e => absurd e hK)
    (fun hl => by
      have := h.localCritical _ _ hold hl
      simp [row, hp] at this)
    (fun hq => absurd (held_empty h hnd hst k.val hk (by rw [hp]; simp)) (by simpa using hq))
    (by simpa using held_valid h hnd hst k.val hk)

theorem set_type_spec (s : Engine ROWS LOWER UPPER) (k : Usize) (w : U64) (K : fictionet_engine_http3.Kind)
    (v : fictionet_engine_http3.Row) (hv : fictionet_engine_http3.rows.Rows.get fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows k = ok v)
    (r' : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (hr : fictionet_engine_http3.rows.Rows.set fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows k { v with kind := K } = ok r') :
    Http3.set_type s k w K false = ok { s with
      rows := r'
      peer_control := (match K with | .Control => some w | _ => s.peer_control),
      peer_encoder := (match K with | .Encoder => some w | _ => s.peer_encoder),
      peer_decoder := (match K with | .Decoder => some w | _ => s.peer_decoder) } := by
  unfold Http3.set_type
  rw [hv, bind_ok, hr, bind_ok]
  cases K <;> simp

theorem live_prefix (h : Rel c s a) (closed : a.closed = false) (w kd : U64) (stop : Bool)
    (ready : Http3Engine.InputReady c a (.prefix w.val kd.val stop)) :
    ∃ o, Http3.prepare_live s (.Prefix w kd stop) = ok o ∧ Prepared c s a (.prefix w.val kd.val stop) o := by
  simp only [Http3.prepare_live, Http3.prepare_prefix]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | «prefix» _ _ _ _ source =>
      obtain ⟨r, hr, _⟩ := source
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_prefix_spec]
    by_cases hgo : Http3Engine.VarInt kd.val ∧ rs[k.val].2.receiving_open = true ∧
        kind rs[k.val].2.kind = .prefix
    · obtain ⟨hvar, hro, hpk⟩ := hgo
      have hcond : (decide (kd ≤ fictionet_engine_http3.VARINT_MAX) && rs[k.val].2.receiving_open &&
          decide (kind rs[k.val].2.kind = .prefix)) = true := by
        simp [(varint_le kd).mpr hvar, hro, hpk]
      rw [hcond]
      simp only [↓reduceIte]
      have cstep := Http3Engine.CoreStep.prefix (c := c) a w.val kd.val stop hvar
        ⟨row rs[k.val].2, hs, hro, hpk⟩
      have hpp : Http3Engine.peerPrefix c a w.val kd.val stop =
          match kd.val with
          | 0 => if a.peerControl ≠ none then Http3Engine.connectionError a .streamCreation
            else { Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .control } with peerControl := some w.val }
          | 1 => if c.role = .server then Http3Engine.connectionError a .streamCreation
            else Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .pushPrefix }
          | 2 => if a.peerEncoder ≠ none then Http3Engine.connectionError a .streamCreation
            else { Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .encoder } with peerEncoder := some w.val }
          | 3 => if a.peerDecoder ≠ none then Http3Engine.connectionError a .streamCreation
            else { Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .decoder } with peerDecoder := some w.val }
          | _ => Http3Engine.emit (Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .ignored })
              (if stop then [.stop w.val .streamCreation] else []) [] := by
        unfold Http3Engine.peerPrefix
        rw [hs]
        simp only [show (row rs[k.val].2).kind = .prefix from hpk, ne_eq, not_true_eq_false, ↓reduceIte]
        rfl
      have ehalf : ∀ (K : fictionet_engine_http3.Kind), kind K ≠ .request →
          ∃ r', fictionet_engine_http3.rows.Rows.set fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows k
            { rs[k.val].2 with kind := K } = ok r' ∧
          Core c { s with rows := r' } (Http3Engine.putStream a w.val { row rs[k.val].2 with kind := kind K }) := by
        intro K hK
        obtain ⟨r', hr', hc⟩ := set_type_rows h.toCore rs hrs hnd hids hst k hk hpk K hK
        rw [hw] at hc
        exact ⟨r', hr', hc⟩
      have hget := Http3Rows.get_spec fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows rs hrs k hk
      have nz : ∀ {x y : U64}, ¬ x = y → (x = y) = False := fun hn => eq_false hn
      have yz : ∀ {x y : U64}, x = y → (x = y) = True := fun hy => eq_true hy
      by_cases h0 : kd = 0#u64
      · have h0v : kd.val = 0 := by rw [h0]; rfl
        simp only [yz h0, ↓reduceIte, holds_some_spec, bind_ok]
        by_cases hpc : a.peerControl = none
        · have hsn : s.peer_control.isSome = false := by
            rw [h.peerControl] at hpc; cases hq : s.peer_control <;> simp_all
          have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              { Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .control } with
                peerControl := some w.val } := by
            rw [hpp, h0v]; simp [hpc]
          rw [e] at cstep
          simp only [hsn, Bool.false_eq_true, ↓reduceIte, Http3.typed, bind_ok]
          obtain ⟨r', hr', hc⟩ := ehalf .Control (by simp [kind])
          exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨{ s with rows := r', peer_control := some w },
              by simp only [Http3.commit]; rw [set_type_spec s k w .Control _ hget r' hr'], rfl,
              { hc with peerControl := rfl, unfilled := by unfilled_of hc.unfilled }⟩⟩
        · have hss : s.peer_control.isSome = true := by
            rw [h.peerControl] at hpc; cases hq : s.peer_control <;> simp_all
          have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              Http3Engine.connectionError a (error .StreamCreation) := by
            rw [hpp, h0v]; simp [hpc, error]
          rw [e] at cstep
          simp only [hss, ↓reduceIte]
          obtain ⟨q, hq, hpre⟩ := error_prepared h closed ready .StreamCreation cstep
          exact ⟨some q, by simp only [hq, bind_ok], hpre⟩
      by_cases h1 : kd = 1#u64
      · have h1v : kd.val = 1 := by rw [h1]; rfl
        simp only [nz h0, yz h1, ↓reduceIte, Http3.is_server, client_spec, bind_ok]
        by_cases hsv : c.role = .server
        · have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              Http3Engine.connectionError a (error .StreamCreation) := by
            rw [hpp, h1v]; simp [hsv, error]
          rw [e] at cstep
          have hr : role s.config.role ≠ .client := by rw [← h.config.role, hsv]; simp
          simp only [hr, decide_false, Bool.not_false, ↓reduceIte]
          obtain ⟨q, hq, hpre⟩ := error_prepared h closed ready .StreamCreation cstep
          exact ⟨some q, by simp [hq], hpre⟩
        · have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .pushPrefix } := by
            rw [hpp, h1v]; simp [hsv]
          rw [e] at cstep
          have hr : role s.config.role = .client := by
            rw [← h.config.role]; cases hc : c.role
            · rfl
            · exact absurd hc hsv
          simp only [hr, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Http3.typed, bind_ok]
          obtain ⟨r', hr', hc⟩ := ehalf .PushPrefix (by simp [kind])
          exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨{ s with rows := r' },
              by simp only [Http3.commit]; rw [set_type_spec s k w .PushPrefix _ hget r' hr'], rfl,
              { hc with unfilled := by unfilled_of hc.unfilled }⟩⟩
      by_cases h2 : kd = 2#u64
      · have h2v : kd.val = 2 := by rw [h2]; rfl
        simp only [nz h0, nz h1, yz h2, ↓reduceIte, holds_some_spec, bind_ok]
        by_cases hpc : a.peerEncoder = none
        · have hsn : s.peer_encoder.isSome = false := by
            rw [h.peerEncoder] at hpc; cases hq : s.peer_encoder <;> simp_all
          have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              { Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .encoder } with
                peerEncoder := some w.val } := by
            rw [hpp, h2v]; simp [hpc]
          rw [e] at cstep
          simp only [hsn, Bool.false_eq_true, ↓reduceIte, Http3.typed, bind_ok]
          obtain ⟨r', hr', hc⟩ := ehalf .Encoder (by simp [kind])
          exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨{ s with rows := r', peer_encoder := some w },
              by simp only [Http3.commit]; rw [set_type_spec s k w .Encoder _ hget r' hr'], rfl,
              { hc with peerEncoder := rfl, unfilled := by unfilled_of hc.unfilled }⟩⟩
        · have hss : s.peer_encoder.isSome = true := by
            rw [h.peerEncoder] at hpc; cases hq : s.peer_encoder <;> simp_all
          have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              Http3Engine.connectionError a (error .StreamCreation) := by
            rw [hpp, h2v]; simp [hpc, error]
          rw [e] at cstep
          simp only [hss, ↓reduceIte]
          obtain ⟨q, hq, hpre⟩ := error_prepared h closed ready .StreamCreation cstep
          exact ⟨some q, by simp only [hq, bind_ok], hpre⟩
      by_cases h3 : kd = 3#u64
      · have h3v : kd.val = 3 := by rw [h3]; rfl
        simp only [nz h0, nz h1, nz h2, yz h3, ↓reduceIte, holds_some_spec, bind_ok]
        by_cases hpc : a.peerDecoder = none
        · have hsn : s.peer_decoder.isSome = false := by
            rw [h.peerDecoder] at hpc; cases hq : s.peer_decoder <;> simp_all
          have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              { Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .decoder } with
                peerDecoder := some w.val } := by
            rw [hpp, h3v]; simp [hpc]
          rw [e] at cstep
          simp only [hsn, Bool.false_eq_true, ↓reduceIte, Http3.typed, bind_ok]
          obtain ⟨r', hr', hc⟩ := ehalf .Decoder (by simp [kind])
          exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
            fun _ => ⟨{ s with rows := r', peer_decoder := some w },
              by simp only [Http3.commit]; rw [set_type_spec s k w .Decoder _ hget r' hr'], rfl,
              { hc with peerDecoder := rfl, unfilled := by unfilled_of hc.unfilled }⟩⟩
        · have hss : s.peer_decoder.isSome = true := by
            rw [h.peerDecoder] at hpc; cases hq : s.peer_decoder <;> simp_all
          have e : Http3Engine.peerPrefix c a w.val kd.val stop =
              Http3Engine.connectionError a (error .StreamCreation) := by
            rw [hpp, h3v]; simp [hpc, error]
          rw [e] at cstep
          simp only [hss, ↓reduceIte]
          obtain ⟨q, hq, hpre⟩ := error_prepared h closed ready .StreamCreation cstep
          exact ⟨some q, by simp only [hq, bind_ok], hpre⟩
      -- An unknown type: read and discarded, or stopped.
      have hother : kd.val ≠ 0 ∧ kd.val ≠ 1 ∧ kd.val ≠ 2 ∧ kd.val ≠ 3 := by
        refine ⟨fun e => h0 ?_, fun e => h1 ?_, fun e => h2 ?_, fun e => h3 ?_⟩ <;>
          (apply UScalar.eq_of_val_eq; rw [e]; rfl)
      have hmatch : ∀ (n : Nat), n ≠ 0 → n ≠ 1 → n ≠ 2 → n ≠ 3 → ∀ (f0 f1 f2 f3 f : Http3Engine.Connection),
          (match n with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f) = f := by
        intro n a0 a1 a2 a3 f0 f1 f2 f3 f
        match n, a0, a1, a2, a3 with
        | n + 4, _, _, _, _ => rfl
      rw [hpp, hmatch kd.val hother.1 hother.2.1 hother.2.2.1 hother.2.2.2] at cstep
      simp only [nz h0, nz h1, nz h2, nz h3, ↓reduceIte]
      obtain ⟨r', hr', hc⟩ := ehalf .Ignored (by simp [kind])
      have hset := set_type_spec s k w .Ignored _ hget r' hr'
      cases stop with
      | false =>
        simp only [List.nil_append, Bool.false_eq_true, ↓reduceIte] at cstep
        have e : Http3Engine.emit (Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .ignored }) [] [] =
            Http3Engine.putStream a w.val { row rs[k.val].2 with kind := .ignored } := emit_nil _
        rw [e] at cstep
        exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
          fun _ => ⟨{ s with rows := r' }, by simp only [Http3.commit]; rw [hset], rfl,
            { hc with unfilled := by unfilled_of hc.unfilled }⟩⟩
      | true =>
        simp only [↓reduceIte] at cstep
        obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 1#u64 (by simp)
        refine ⟨some (.Typed k w .Ignored true, ch), by simp [hch],
          some_of h closed ready cstep (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun b => ?_⟩
        · simp only [Http3Engine.emit, Http3Engine.putStream, app_snoc, hA, h.application]
          simp [Output.Mandatory]
        · rw [deferred_emit, deferred_putStream]
          simp only [Http3Engine.emit, Http3Engine.putStream, man_snoc, hM, h.mandatory]
          simp [Output.Mandatory, Output.lower]
          omega
        · simp only [Http3Engine.emit, Http3Engine.putStream, List.append_nil, hU]; exact h.upperCharge
        · simp only [Http3Engine.emit, Http3Engine.putStream, items_snoc, hA, h.applicationItems]
          simp [Output.Mandatory]
        · simp only [Http3Engine.emit, Http3Engine.putStream, List.append_nil, hU]; exact h.upperItems
        · obtain ⟨s2, hs2, hc2, hr2⟩ := command_core hc (.Stop w .StreamCreation)
            ⟨b.1, b.2.1, b.2.2.2.2.1⟩ (fun _ => rfl)
          refine ⟨s2, ?_, hc2, hr2⟩
          simp only [Http3.commit]
          unfold Http3.set_type
          rw [hget, bind_ok, hr', bind_ok]
          dsimp only
          simp only [bind_ok, ↓reduceIte]
          exact hs2
    · have hcond : (decide (kd ≤ fictionet_engine_http3.VARINT_MAX) && rs[k.val].2.receiving_open &&
          decide (kind rs[k.val].2.kind = .prefix)) = false := by
        rw [Bool.eq_false_iff]; intro hc; apply hgo
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨(varint_le kd).mp hc.1.1, hc.1.2, hc.2⟩
      rw [hcond]
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | «prefix» _ _ _ wire source =>
        obtain ⟨r, hr, hro, hpk⟩ := source
        rw [hs] at hr; cases hr
        exact hgo ⟨wire, hro, by simpa [row] using hpk⟩

end Http3EngineRefines
