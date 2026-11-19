import Http3EngineRefines.Frame

/-! # Both sides of `prepare_live` for a frame

`live_frame`: the frames of `Frame.lean` on every row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem frame_error {w : Nat} {r : Http3Engine.Stream} {f : fictionet_engine_http3.PeerFrame}
    {v : Http3Engine.Frame} {d x rp : Bool} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.frame w v d x rp)) (hf : FrameRel f v)
    (found : a.streams w = some r) (source : Http3Engine.FramedSource r) (E : fictionet_engine_http3.Error)
    (he : Http3Engine.receiveFrame c a w v d x rp = Http3Engine.connectionError a (error E)) :
    ∃ p, Http3.error s E = ok p ∧ PreparedTo c s a (.frame w v d x rp) p (Http3Engine.receiveFrame c a w v d x rp) := by
  rw [he]
  exact error_to h closed ready E (he ▸ frame_step d x rp hf found source)

open Classical in
/-- An unknown frame type counts toward H3_EXCESSIVE_LOAD; a reserved one is
H3_FRAME_UNEXPECTED. -/
theorem unknown_prepared {w : Nat} {r : Http3Engine.Stream} {kind length : U64} {v : Http3Engine.Frame}
    {d x rp : Bool} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.frame w v d x rp))
    (hf : FrameRel (.Unknown kind length) v) (found : a.streams w = some r)
    (source : Http3Engine.FramedSource r)
    (he : ∀ bytes, v = .unknown kind.val bytes →
      Http3Engine.receiveFrame c a w v d x rp =
        if Http3Engine.UnknownFrame kind.val then Http3Engine.receiveUnknown c a bytes.length
        else Http3Engine.connectionError a .frameUnexpected) :
    ∃ p, Http3.unknown_frame s kind length = ok p ∧ PreparedTo c s a (.frame w v d x rp) p (Http3Engine.receiveFrame c a w v d x rp) := by
  classical
  have cstep := frame_step (c := c) d x rp hf found source
  obtain ⟨bytes, hlen, rfl, hk, hl, _⟩ := hf
  rw [he bytes rfl] at cstep ⊢
  obtain ⟨b, hb, hbi⟩ := unknown_type_spec kind hk
  unfold Http3.unknown_frame
  rw [hb, bind_ok]
  cases b
  · have hu : ¬ Http3Engine.UnknownFrame kind.val := fun u => by simpa using hbi.mpr u
    simp only [hu, ↓reduceIte] at cstep ⊢
    obtain ⟨p, hp, hpre⟩ := error_to h closed ready .FrameUnexpected cstep
    exact ⟨p, by simpa using hp, hpre⟩
  · have hu : Http3Engine.UnknownFrame kind.val := hbi.mp rfl
    simp only [hu, ↓reduceIte] at cstep ⊢
    simp only [↓reduceIte, unknown_fits_spec, bind_ok]
    rw [hlen] at cstep ⊢
    by_cases hfit : s.unknown_bytes.val + length.val ≤ s.config.maximum_unknown_bytes.val
    · have hfit' : a.unknownBytes + length.val ≤ c.maximumUnknownBytes := by
        rw [h.unknownBytes, h.config.unknownBytes]; exact hfit
      have e : Http3Engine.receiveUnknown c a length.val = { a with unknownBytes := a.unknownBytes + length.val } := by
        simp [Http3Engine.receiveUnknown, hfit']
      rw [e] at cstep ⊢
      have hmax := u64_val_lt s.config.maximum_unknown_bytes
      obtain ⟨z, hz, hzv⟩ := u64_add s.unknown_bytes length (by omega)
      refine ⟨(.CountUnknown length, s.charge), by simp [hfit],
        some_to h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
          fun _ => ⟨{ s with unknown_bytes := z }, by simp [Http3.commit, hz], rfl, ?_⟩⟩
      exact { h.toCore with
        unknownBytes := by rw [hzv, h.unknownBytes]
        unfilled := by unfilled_of h.unfilled }
    · have hfit' : ¬ a.unknownBytes + length.val ≤ c.maximumUnknownBytes := by
        rw [h.unknownBytes, h.config.unknownBytes]; exact hfit
      have e : Http3Engine.receiveUnknown c a length.val = Http3Engine.connectionError a .excessiveLoad := by
        simp [Http3Engine.receiveUnknown, hfit']
      rw [e] at cstep ⊢
      obtain ⟨p, hp, hpre⟩ := error_to h closed ready .ExcessiveLoad cstep
      exact ⟨p, by simpa [hfit] using hp, hpre⟩

/-- MAX_PUSH_ID on the control stream after SETTINGS. -/
theorem max_push_prepared {w : Nat} {r : Http3Engine.Stream} {push : U64} {v : Http3Engine.Frame}
    {d x rp : Bool} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.frame w v d x rp))
    (hf : FrameRel (.MaxPushId push) v) (found : a.streams w = some r)
    (source : Http3Engine.FramedSource r)
    (he : Http3Engine.receiveFrame c a w v d x rp = Http3Engine.controlFrame c a w r v d)
    (seen : r.settingsSeen = true) :
    ∃ p, Http3.max_push_id s push = ok p ∧ PreparedTo c s a (.frame w v d x rp) p (Http3Engine.receiveFrame c a w v d x rp) := by
  have cstep := frame_step (c := c) d x rp hf found source
  obtain ⟨rfl, hv⟩ := hf
  rw [he] at cstep ⊢
  unfold Http3.max_push_id
  rw [client_spec, bind_ok]
  by_cases hcl : role s.config.role = .client
  · have e : Http3Engine.controlFrame c a w r (.maxPushId push.val) d =
        Http3Engine.connectionError a (error .FrameUnexpected) := by
      rw [← h.config.role] at hcl
      simp [Http3Engine.controlFrame, seen, hcl, error]
    rw [e] at cstep ⊢
    obtain ⟨p, hp, hpre⟩ := error_to h closed ready .FrameUnexpected cstep
    exact ⟨p, by simpa [hcl] using hp, hpre⟩
  have hcl' : c.role ≠ .client := by rw [h.config.role]; exact hcl
  simp only [hcl, decide_false, Bool.false_eq_true, ↓reduceIte]
  cases hm : s.peer_maximum_push with
  | some old =>
    have ha : a.peerMaximumPush = some old.val := by rw [h.peerMaximumPush, hm]; rfl
    by_cases hs : push < old
    · have hs' : push.val < old.val := (u64_lt _ _).mp hs
      have e : Http3Engine.controlFrame c a w r (.maxPushId push.val) d =
          Http3Engine.connectionError a (error .Id) := by
        simp [Http3Engine.controlFrame, seen, hcl', hv, ha, hs', error]
      rw [e] at cstep ⊢
      obtain ⟨p, hp, hpre⟩ := error_to h closed ready .Id cstep
      have hs0 : { s with peer_maximum_push := some old } = s := by rw [← hm]
      exact ⟨p, by simp [hs, hs0, hp], hpre⟩
    · have hs' : ¬ push.val < old.val := fun e => hs ((u64_lt _ _).mpr e)
      have e : Http3Engine.controlFrame c a w r (.maxPushId push.val) d =
          { a with peerMaximumPush := some push.val } := by
        simp [Http3Engine.controlFrame, seen, hcl', hv, ha, hs']
      rw [e] at cstep ⊢
      refine ⟨_, by simp only [hs, ↓reduceIte, bind_ok]; rfl,
        some_to h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
          fun _ => ⟨{ s with peer_maximum_push := some push }, by simp [Http3.commit], rfl, ?_⟩⟩
      exact { h.toCore with peerMaximumPush := rfl, unfilled := by unfilled_of h.unfilled }
  | none =>
    have ha : a.peerMaximumPush = none := by rw [h.peerMaximumPush, hm]; rfl
    have e : Http3Engine.controlFrame c a w r (.maxPushId push.val) d =
        { a with peerMaximumPush := some push.val } := by
      simp [Http3Engine.controlFrame, seen, hcl', hv, ha]
    rw [e] at cstep ⊢
    refine ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl,
      some_to h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
        fun _ => ⟨{ s with peer_maximum_push := some push }, by simp [Http3.commit], rfl, ?_⟩⟩
    exact { h.toCore with peerMaximumPush := rfl, unfilled := by unfilled_of h.unfilled }

/-- GOAWAY on the control stream after SETTINGS. -/
theorem goaway_prepared {w : Nat} {r : Http3Engine.Stream} {b : U64} {v : Http3Engine.Frame}
    {d x rp : Bool} (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.frame w v d x rp))
    (hf : FrameRel (.Goaway b) v) (found : a.streams w = some r)
    (source : Http3Engine.FramedSource r)
    (he : Http3Engine.receiveFrame c a w v d x rp = Http3Engine.controlFrame c a w r v d)
    (seen : r.settingsSeen = true) :
    ∃ p, Http3.goaway s b = ok p ∧ PreparedTo c s a (.frame w v d x rp) p (Http3Engine.receiveFrame c a w v d x rp) := by
  have cstep := frame_step (c := c) d x rp hf found source
  obtain ⟨rfl, hv⟩ := hf
  rw [he] at cstep ⊢
  have hrole := h.config.role
  have hpush := fold_rejectPush_from (c := c) { a with peerGoaway := some b.val }
    (fun id p hp => pushes_quiet h.toCore id p hp) b.val a.pushIds
  have bad_iff : ∀ grows : Bool, (grows = true ↔ ∃ old, a.peerGoaway = some old ∧ old < b.val) →
      (((decide (role s.config.role = .client) && !(b.val % 4 == 0)) || grows) = true ↔
        ((c.role = .client ∧ b.val % 4 ≠ 0) ∨ ∃ old, a.peerGoaway = some old ∧ old < b.val)) := by
    intro grows hg
    rw [← hg, hrole]
    simp
  have go : ∀ grows : Bool, (grows = true ↔ ∃ old, a.peerGoaway = some old ∧ old < b.val) →
      ∃ p, (if (decide (role s.config.role = .client) && !(b.val % 4 == 0)) || grows = true then
          Http3.error s .Id else do
            let ch ← Http3.plus_upper s 1#u64
            ok (fictionet_engine_http3.Transition.PeerGoaway b, ch)) = ok p ∧
        PreparedTo c s a (.frame w (.goaway b.val) d x rp) p (Http3Engine.controlFrame c a w r (.goaway b.val) d) := by
    intro grows hg
    by_cases hbad : (c.role = .client ∧ b.val % 4 ≠ 0) ∨ ∃ old, a.peerGoaway = some old ∧ old < b.val
    · have e : Http3Engine.controlFrame c a w r (.goaway b.val) d = Http3Engine.connectionError a (error .Id) := by
        rcases hbad with hb | ⟨old, ho, hl⟩
        · obtain ⟨hb1, hb2⟩ := hb
          simp [Http3Engine.controlFrame, seen, hb1, hb2, error]
        · simp [Http3Engine.controlFrame, seen, ho, hl, error]
      rw [e] at cstep ⊢
      obtain ⟨p, hp, hpre⟩ := error_to h closed ready .Id cstep
      refine ⟨p, ?_, hpre⟩
      split
      · exact hp
      · rename_i hn; exact absurd (by simpa using (bad_iff grows hg).mpr hbad) hn
    · have hnb : ¬ ((decide (role s.config.role = .client) && !(b.val % 4 == 0)) || grows) = true :=
        fun e => hbad ((bad_iff grows hg).mp e)
      have e : Http3Engine.controlFrame c a w r (.goaway b.val) d =
          Http3Engine.emit { a with peerGoaway := some b.val } [] [.goaway b.val] := by
        have hc : ¬ (¬ Http3Engine.VarInt b.val ∨ (c.role = .client ∧ b.val % 4 ≠ 0) ∨
            ∃ old, a.peerGoaway = some old ∧ old < b.val) := by
          rintro (h1 | h2 | h3)
          · exact h1 hv
          · exact hbad (Or.inl h2)
          · exact hbad (Or.inr h3)
        have fold := goaway_fold h.toCore b.val
        unfold Http3Engine.controlFrame
        split_ifs <;> simp_all [fold]
      rw [e] at cstep ⊢
      obtain ⟨ch, hch, hA, hM, hU⟩ := plus_upper_spec h 1#u64 (by simp)
      refine ⟨(.PeerGoaway b, ch), ?_, some_to h closed ready cstep (Or.inl (by simp [Http3Engine.emit, closed]))
          ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun bd => ?_⟩
      · split
        · rename_i hy; exact absurd (by simpa using hy) hnb
        · rw [hch, bind_ok]
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.application
      · simp only [Http3Engine.emit, List.append_nil, hM]; exact h.mandatory
      · simp only [Http3Engine.emit, hU, h.upperCharge, List.map_append, List.sum_append]
        simp [upper_charge]
        rfl
      · simp only [Http3Engine.emit, List.append_nil, hA]; exact h.applicationItems
      · simp only [Http3Engine.emit, hU, List.length_append]; simp [h.upperItems]
      · have h1 : Core c { s with peer_goaway := some b } { a with peerGoaway := some b.val } :=
          { h.toCore with peerGoaway := rfl, unfilled := by unfilled_of h.unfilled }
        obtain ⟨s', hs', hc, hr⟩ := notify_core h1 (.Goaway b)
          ⟨by simpa [Http3Engine.emit, upper] using bd.2.2.1, by simpa [Http3Engine.emit] using bd.2.2.2.2.2⟩
        exact ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩
  unfold Http3.goaway
  rw [client_spec, bind_ok]
  simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  cases hg : s.peer_goaway with
  | none =>
    have ha : a.peerGoaway = none := by rw [h.peerGoaway, hg]; rfl
    have hs0 : { s with peer_goaway := none } = s := by rw [← hg]
    simp only [bind_ok, hs0]
    exact go false (by simp [ha])
  | some old =>
    have ha : a.peerGoaway = some old.val := by rw [h.peerGoaway, hg]; rfl
    have hs0 : { s with peer_goaway := some old } = s := by rw [← hg]
    simp only [bind_ok, hs0]
    exact go (decide (old < b)) (by simp [ha, u64_lt])

end Http3EngineRefines
