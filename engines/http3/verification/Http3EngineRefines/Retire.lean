import Http3EngineRefines.Peers

/-! # Row retirement

Both sides of `prepare_live` for `retireStream`: a row both of whose
halves ended, and which is not a critical stream's, is forgotten with its
counts (RFC 9114 sections 4.1, 4.4 and 6; RFC 9000 section 4.6). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- Removing one listed identity from a list without repeats lowers each
count by whether it was counted. -/
theorem countP_filter_ne (p : Nat → Bool) (w : Nat) :
    ∀ (l : List Nat), l.Nodup → w ∈ l →
      (l.filter (· != w)).countP p + (if p w then 1 else 0) = l.countP p := by
  intro l
  induction l with
  | nil => intro _ hw; cases hw
  | cons x rest ih =>
    intro hnd hw
    rw [List.nodup_cons] at hnd
    by_cases hx : x = w
    · subst hx
      have hrest : rest.filter (· != x) = rest := by
        rw [List.filter_eq_self]; intro y hy; simp only [bne_iff_ne, ne_eq]; intro e; subst e; exact hnd.1 hy
      simp [List.filter_cons, hrest, List.countP_cons]
    · have hw' : w ∈ rest := by
        simp only [List.mem_cons] at hw
        rcases hw with e | e
        · exact absurd e.symm hx
        · exact e
      have := ih hnd.2 hw'
      simp [List.filter_cons, hx, List.countP_cons]
      omega

theorem is_server_spec (h : Core c s a) : Http3.is_server s = ok (decide (c.role = .server)) := by
  unfold Http3.is_server
  rw [client_spec, h.config.role]
  cases s.config.role <;> simp [role]

theorem retirable_spec (v : fictionet_engine_http3.Row) (server : Prop) [Decidable server] :
    fictionet_engine_http3.row_retirable v (decide server) = ok (decide (v.receiving_open = false ∧
      v.sending_open = false ∧ ¬ (kind v.kind = .control ∨ kind v.kind = .encoder ∨ kind v.kind = .decoder) ∧
      (server ∨ kind v.kind = .ignored))) := by
  unfold fictionet_engine_http3.row_retirable
  rw [critical_kind_spec, is_ignored_spec]
  by_cases hsv : server <;> cases hr : v.receiving_open <;> cases hs : v.sending_open <;>
    cases hk : v.kind <;> simp [kind, hsv]

/-- `Retirable`, for a row of the engine. -/
theorem retirable_iff (h : Core c s a) (w : Nat) (v : fictionet_engine_http3.Row)
    (hs : a.streams w = some (row v)) :
    Http3Engine.Retirable c a w ↔ (v.receiving_open = false ∧ v.sending_open = false ∧
      ¬ (kind v.kind = .control ∨ kind v.kind = .encoder ∨ kind v.kind = .decoder) ∧
      (c.role = .server ∨ kind v.kind = .ignored)) := by
  constructor
  · rintro ⟨r, hr, hro, hso, _, hc, he, hd, hsv, _⟩
    rw [hs] at hr; cases hr
    refine ⟨hro, hso, ?_, ?_⟩
    · rintro (e | e | e)
      · exact hc e
      · exact he e
      · exact hd e
    · rcases hsv with e | e | e | e
      · exact Or.inl e
      · simp [row] at e
      · simp [row] at e
      · exact Or.inr e
  · rintro ⟨hro, hso, hnc, hsv⟩
    refine ⟨row v, hs, hro, hso, rfl, fun e => hnc (Or.inl e), fun e => hnc (Or.inr (Or.inl e)),
      fun e => hnc (Or.inr (Or.inr e)), ?_, streams_mem h hs⟩
    rcases hsv with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr e))

theorem eraseKey_filter (w : Nat) (l : List Nat) :
    Admission.eraseKey id w l = l.filter (· != w) := rfl

theorem retire_core (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (hnc : ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
      kind rs[k.val].2.kind = .decoder)) :
    ∃ s', Http3.retire s k = ok s' ∧ s'.config = s.config ∧ s'.charge = s.charge ∧
      Core c s' (Http3Engine.retireStream a rs[k.val].1.val) := by
  have hold : a.streams rs[k.val].1.val = some (row rs[k.val].2) := by
    rw [hst]; exact lookup_at rs hnd k.val hk
  have hwa : rs[k.val].1.val ∈ a.streamIds := streams_mem h hold
  have hnl : Http3Engine.localStreamId c rs[k.val].1.val = false := by
    cases hl : Http3Engine.localStreamId c rs[k.val].1.val
    · rfl
    · exfalso; apply hnc; simpa [row] using h.localCritical _ _ hold hl
  obtain ⟨r', hr', hh⟩ := Http3Rows.remove_spec _ s.rows rs hrs k hk
  obtain ⟨p, hp, hpv⟩ := peer_parity_spec h
  have hp' : Http3.peer_parity { s with rows := r' } = ok p := hp
  obtain ⟨m2, hm2, hm2v⟩ := u64_rem2 rs[k.val].1
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 rs[k.val].1
  have hpeer : (m2 = p) ↔ True := by
    simp only [iff_true]
    rw [u64_eq, hm2v, hpv]
    unfold Http3Engine.localStreamId at hnl
    cases hr : c.role <;> simp [hr] at hnl ⊢ <;> omega
  have hlt2 : (m4 < 2#u64) ↔ rs[k.val].1.val % 4 < 2 := by rw [u64_lt, hm4v]; simp
  have hpb0 := h.peerBidi
  have hpu0 := h.peerUni
  rw [peerRowCount_eq] at hpb0 hpu0
  have cb := countP_filter_ne (peerPred c true) _ a.streamIds (by rw [hids]; exact hnd) hwa
  have cu := countP_filter_ne (peerPred c false) _ a.streamIds (by rw [hids]; exact hnd) hwa
  have cl := countP_filter_ne (Http3Engine.localStreamId c) _ a.streamIds (by rw [hids]; exact hnd) hwa
  have cm := countP_filter_ne (isRequest a) _ a.streamIds (by rw [hids]; exact hnd) hwa
  simp only [hnl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at cl
  obtain ⟨pb, hpbE, hpbv⟩ : ∃ pb : U64, (if decide (m2 = p) && decide (m4 < 2#u64) then
      s.peer_bidi - 1#u64 else ok s.peer_bidi) = ok pb ∧
      pb.val + (if peerPred c true rs[k.val].1.val then 1 else 0) = s.peer_bidi.val := by
    by_cases hd : rs[k.val].1.val % 4 < 2
    · have hpr : peerPred c true rs[k.val].1.val = true := by simp [peerPred, hnl, hd]
      simp only [hpr, ↓reduceIte] at cb ⊢
      obtain ⟨z, hz, hzv⟩ := u64_sub s.peer_bidi 1#u64 (by have h1 : (1#u64 : U64).val = 1 := rfl; rw [h1, hpb0]; omega)
      exact ⟨z, by simp [hpeer.mpr trivial, hlt2.mpr hd, hz], by rw [hzv]; simp; rw [hpb0]; omega⟩
    · have hpr : peerPred c true rs[k.val].1.val = false := by simp [peerPred, hnl, hd]
      exact ⟨s.peer_bidi, by simp [hlt2, hd], by simp [hpr]⟩
  obtain ⟨pu, hpuE, hpuv⟩ : ∃ pu : U64, (if decide (m2 = p) && decide (¬ m4 < 2#u64) then
      s.peer_uni - 1#u64 else ok s.peer_uni) = ok pu ∧
      pu.val + (if peerPred c false rs[k.val].1.val then 1 else 0) = s.peer_uni.val := by
    by_cases hd : rs[k.val].1.val % 4 < 2
    · have hpr : peerPred c false rs[k.val].1.val = false := by simp [peerPred, hnl, hd]
      exact ⟨s.peer_uni, by simp [hlt2, hd], by simp [hpr]⟩
    · have hpr : peerPred c false rs[k.val].1.val = true := by simp [peerPred, hnl, hd]
      simp only [hpr, ↓reduceIte] at cu ⊢
      obtain ⟨z, hz, hzv⟩ := u64_sub s.peer_uni 1#u64 (by have h1 : (1#u64 : U64).val = 1 := rfl; rw [h1, hpu0]; omega)
      exact ⟨z, by simp [hpeer.mpr trivial, hlt2, hd, hz], by rw [hzv]; simp; rw [hpu0]; omega⟩
  have hreq : ∀ x ∈ a.streamIds.filter (· != rs[k.val].1.val),
      isRequest (Http3Engine.retireStream a rs[k.val].1.val) x = isRequest a x := by
    intro x hx
    have hxw : x ≠ rs[k.val].1.val := by simp at hx; exact hx.2
    simp [isRequest, Http3Engine.retireStream, Admission.clearAt, hxw]
  have hidsR : (Http3Engine.retireStream a rs[k.val].1.val).streamIds =
      a.streamIds.filter (· != rs[k.val].1.val) := rfl
  have hstR : ∀ id, (Http3Engine.retireStream a rs[k.val].1.val).streams id =
      if id = rs[k.val].1.val then none else a.streams id := fun id => rfl
  have hcore : ∀ m : U64, m.val + (if isRequest a rs[k.val].1.val then 1 else 0) = s.messages.val →
      Core c { s with rows := r', peer_bidi := pb, peer_uni := pu, messages := m }
        (Http3Engine.retireStream a rs[k.val].1.val) := by
    intro m hmv
    have hpbF : (a.streamIds.filter (· != rs[k.val].1.val)).countP (peerPred c true) ≤
        a.streamIds.countP (peerPred c true) := by omega
    have hpuF : (a.streamIds.filter (· != rs[k.val].1.val)).countP (peerPred c false) ≤
        a.streamIds.countP (peerPred c false) := by omega
    have hb := h.peerBound
    rw [peerRowCount_eq, peerRowCount_eq] at hb
    exact core_rows h r' pb pu m _ _ (rs.eraseIdx k.val) hh
      (by rw [ids_erase rs k.val hk hnd]; exact hnd.filter _)
      (by
        show Admission.eraseKey id rs[k.val].1.val a.streamIds = _
        rw [eraseKey_filter, hids, ids_erase rs k.val hk hnd])
      (fun id => by
        rw [lookup_erase rs k.val hk hnd id]
        show Admission.clearAt none a.streams rs[k.val].1.val id = _
        simp only [Admission.clearAt]
        by_cases hx : id = rs[k.val].1.val
        · simp [hx]
        · simp [hx, hst])
      (by show pb.val = (Admission.eraseKey id rs[k.val].1.val a.streamIds).countP (peerPred c true)
          rw [eraseKey_filter]; omega)
      (by show pu.val = (Admission.eraseKey id rs[k.val].1.val a.streamIds).countP (peerPred c false)
          rw [eraseKey_filter]; omega)
      (by
        show m.val = (Admission.eraseKey id rs[k.val].1.val a.streamIds).countP
          (isRequest (Http3Engine.retireStream a rs[k.val].1.val))
        rw [eraseKey_filter, count_congr _ hreq, ← h.messages] at *
        omega)
      (by
        show (Admission.eraseKey id rs[k.val].1.val a.streamIds).countP (Http3Engine.localStreamId c) +
          [a.localControl, a.localEncoder, a.localDecoder].countP Option.isNone = 3
        rw [eraseKey_filter, cl]
        exact h.localRows)
      (fun id r hs hk' => by
        simp only [Admission.clearAt] at hs
        split at hs
        · cases hs
        · exact h.clientRequests id r hs hk')
      (fun id r hs hk' => by
        simp only [Admission.clearAt] at hs
        split at hs
        · cases hs
        · exact h.requestsOpen id r hs hk')
      (fun id r hs hl => by
        simp only [Admission.clearAt] at hs
        split at hs
        · cases hs
        · exact h.localCritical id r hs hl)
      (by
        show (Admission.eraseKey id rs[k.val].1.val a.streamIds).countP (peerPred c true) ≤ _ ∧
          (Admission.eraseKey id rs[k.val].1.val a.streamIds).countP (peerPred c false) ≤ _
        rw [eraseKey_filter]
        exact ⟨by omega, by omega⟩)
  have hmsg := h.messages
  by_cases hq : kind rs[k.val].2.kind = .request
  · have hir : isRequest a rs[k.val].1.val = true := by simp [isRequest, hold, row, hq]
    simp only [hir, ↓reduceIte] at cm
    obtain ⟨m, hm, hmv⟩ := u64_sub s.messages 1#u64 (by have h1 : (1#u64 : U64).val = 1 := rfl; rw [h1, hmsg]; omega)
    refine ⟨{ s with rows := r', peer_bidi := pb, peer_uni := pu, messages := m }, ?_, rfl, rfl,
      hcore m (by rw [hmv, hir]; simp; rw [hmsg]; omega)⟩
    unfold Http3.retire
    rw [Http3Rows.id_spec _ s.rows rs hrs k hk, bind_ok, Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok,
      hr', bind_ok, hm2, bind_ok, hp', bind_ok, hm4, bind_ok, hpbE, bind_ok, hpuE, bind_ok,
      is_request_spec, bind_ok]
    simp [hq, hm]
  · have hir : isRequest a rs[k.val].1.val = false := by simp [isRequest, hold, row, hq]
    refine ⟨{ s with rows := r', peer_bidi := pb, peer_uni := pu, messages := s.messages }, ?_, rfl, rfl,
      hcore s.messages (by simp [hir])⟩
    unfold Http3.retire
    rw [Http3Rows.id_spec _ s.rows rs hrs k hk, bind_ok, Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok,
      hr', bind_ok, hm2, bind_ok, hp', bind_ok, hm4, bind_ok, hpbE, bind_ok, hpuE, bind_ok,
      is_request_spec, bind_ok]
    simp [hq]

theorem live_retire (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.retireStream w.val)) :
    ∃ o, Http3.prepare_live s (.RetireStream w) = ok o ∧ Prepared c s a (.retireStream w.val) o := by
  simp only [Http3.prepare_live, Http3.prepare_retire]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | retireStream _ ready =>
      obtain ⟨r, hr, _⟩ := ready
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok, is_server_spec h.toCore, retirable_spec]
    have hiff := retirable_iff h.toCore w.val rs[k.val].2 hs
    by_cases hgo : rs[k.val].2.receiving_open = false ∧ rs[k.val].2.sending_open = false ∧
        ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
          kind rs[k.val].2.kind = .decoder) ∧ (c.role = .server ∨ kind rs[k.val].2.kind = .ignored)
    · simp only [hgo, not_false_eq_true, and_self, decide_true, ↓reduceIte]
      have cstep := Http3Engine.CoreStep.retireStream (c := c) a w.val (hiff.mpr hgo)
      obtain ⟨s', hs', hc, hch, hr⟩ := retire_core h.toCore rs hrs hnd hids hst k hk hgo.2.2.1
      rw [hw] at hr
      exact ⟨_, rfl, some_of h closed ready cstep (Or.inl closed)
        (charge_same h.toCore rfl rfl rfl rfl) fun _ => ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩⟩
    · have hd : decide (rs[k.val].2.receiving_open = false ∧ rs[k.val].2.sending_open = false ∧
          ¬ (kind rs[k.val].2.kind = .control ∨ kind rs[k.val].2.kind = .encoder ∨
            kind rs[k.val].2.kind = .decoder) ∧ (c.role = .server ∨ kind rs[k.val].2.kind = .ignored)) = false :=
        decide_eq_false hgo
      rw [hd]
      refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
      cases hc with
      | retireStream _ ready => exact hgo (hiff.mp ready)

end Http3EngineRefines
