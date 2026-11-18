import Http3EngineRefines.Terminal

/-! # Peer streams opening, and rows retiring

Both sides of `prepare_live` for `peerOpen` (RFC 9114 sections 6.1 and
6.2; RFC 9000 sections 2.1 and 4.6) and `retireStream` (RFC 9114 sections
4.1, 4.4 and 6). A new row is pushed after every live row; the room for it
comes from the stream credit (`PeerOpenCredit`, kept as `Core.peerBound`)
and the configuration's row bound (`Fits.rows`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## Counting rows -/

def peerPred (c : Http3Engine.Config) (bidi : Bool) (id : Nat) : Bool :=
  !Http3Engine.localStreamId c id && (decide (id % 4 < 2) == bidi)

theorem peerRowCount_eq (c : Http3Engine.Config) (a : Http3Engine.Connection) (bidi : Bool) :
    Http3Engine.peerRowCount c a bidi = a.streamIds.countP (peerPred c bidi) := rfl

/-- Every row is local or a peer row of one direction. -/
theorem length_split (c : Http3Engine.Config) (l : List Nat) :
    l.length = l.countP (Http3Engine.localStreamId c) + l.countP (peerPred c true) +
      l.countP (peerPred c false) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.length_cons, List.countP_cons, ih, peerPred]
    by_cases hl : Http3Engine.localStreamId c x = true <;> by_cases hx : x % 4 < 2 <;> simp [hl, hx] <;> omega

theorem local_le (h : Core c s a) : a.streamIds.countP (Http3Engine.localStreamId c) ≤ 3 := by
  have := h.localRows
  unfold Http3Engine.localRowSlots at this
  omega

theorem lookup_none_iff (rs : Entries) (id : Nat) : lookup rs id = none ↔ id ∉ rs.map (·.1.val) := by
  refine ⟨fun hl hm => ?_, lookup_none_of rs id⟩
  rw [List.mem_map] at hm
  obtain ⟨p, hp, hpid⟩ := hm
  unfold lookup at hl
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hl
  exact hl p hp (by simp [hpid])

/-- Room for one more row, when the peer has credit for it. -/
theorem rows_room (h : Core c s a) (rs : Entries) (_hrs : Http3Rows.Holds s.rows rs)
    (hids : a.streamIds = rs.map (·.1.val)) (id : Nat) (credit : Http3Engine.PeerOpenCredit c a id) :
    rs.length < ROWS.val := by
  have hl : rs.length = a.streamIds.length := by rw [hids, List.length_map]
  have hs := length_split c a.streamIds
  have hloc := local_le h
  have hb := h.peerBound
  have hf := h.fits.rows
  rw [← h.config.maxBidirectional, ← h.config.maxUnidirectional] at hf
  unfold Http3Engine.PeerOpenCredit at credit
  rw [peerRowCount_eq, peerRowCount_eq] at hb
  by_cases hd : id % 4 < 2
  · simp only [hd, decide_true, ↓reduceIte] at credit
    rw [peerRowCount_eq] at credit
    omega
  · simp only [hd, decide_false, ↓reduceIte] at credit
    rw [peerRowCount_eq] at credit
    omega

/-! ## A peer row -/

/-- The spec's new peer row (`peerOpen`): a request stream, or a
unidirectional stream whose type has not arrived. -/
def peerRow (bidi : Bool) : Http3Engine.Stream :=
  if bidi then { kind := .request, isLocal := false }
  else { kind := .prefix, isLocal := false, sendingOpen := false }

theorem push_rows (_h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (w : U64) (habs : a.streams w.val = none)
    (v : fictionet_engine_http3.Row) (room : rs.length < ROWS.val) :
    ∃ r', fictionet_engine_http3.rows.Rows.push fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows w v =
        ok (true, r') ∧ Http3Rows.Holds r' (rs ++ [(w, v)]) ∧
      w.val ∉ rs.map (·.1.val) ∧ ((rs ++ [(w, v)]).map (·.1.val)).Nodup ∧
      (Http3Engine.putStream a w.val (row v)).streamIds = (rs ++ [(w, v)]).map (·.1.val) ∧
      ∀ id, (Http3Engine.putStream a w.val (row v)).streams id = lookup (rs ++ [(w, v)]) id := by
  obtain ⟨r', hr', hh⟩ := Http3Rows.push_spec _ s.rows rs hrs w v room
  have hw : w.val ∉ rs.map (·.1.val) := by
    rw [← lookup_none_iff, ← hst]; exact habs
  refine ⟨r', hr', hh, hw, ?_, ?_, fun id => ?_⟩
  · have := List.Nodup.concat hw hnd; simpa [List.concat_eq_append] using this
  · simp only [Http3Engine.putStream, ← hids]
    rw [hids] at *
    simp [hw]
  · rw [lookup_append rs w v hw id]
    simp only [Http3Engine.putStream]
    by_cases hx : id = w.val
    · simp [hx]
    · simp [hx, hst]

/-- The relation after a peer row is pushed and its counts raised. -/
theorem peer_core (h : Core c s a) (rs : Entries) (hnd : (rs.map (·.1.val)).Nodup)
    (hids : a.streamIds = rs.map (·.1.val)) (hst : ∀ id, a.streams id = lookup rs id)
    (w : U64) (v : fictionet_engine_http3.Row) (habs : a.streams w.val = none)
    (hpeer : Http3Engine.localStreamId c w.val = false)
    (credit : Http3Engine.PeerOpenCredit c a w.val)
    (hv : row v = peerRow (decide (w.val % 4 < 2))) (server : w.val % 4 < 2 → c.role = .server)
    (r' : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (hh : Http3Rows.Holds r' (rs ++ [(w, v)])) (pb pu m : U64)
    (hpb : pb.val = s.peer_bidi.val + (if w.val % 4 < 2 then 1 else 0))
    (hpu : pu.val = s.peer_uni.val + (if w.val % 4 < 2 then 0 else 1))
    (hm : m.val = s.messages.val + (if w.val % 4 < 2 then 1 else 0)) :
    Core c { s with rows := r', peer_bidi := pb, peer_uni := pu, messages := m }
      (Http3Engine.putStream a w.val (row v)) := by
  have hw : w.val ∉ rs.map (·.1.val) := by rw [← lookup_none_iff, ← hst]; exact habs
  have hwa : w.val ∉ a.streamIds := by rw [hids]; exact hw
  have hidsP : (Http3Engine.putStream a w.val (row v)).streamIds = a.streamIds ++ [w.val] := by
    simp [Http3Engine.putStream, hwa]
  have hcount : ∀ bid : Bool, (a.streamIds ++ [w.val]).countP (peerPred c bid) =
      a.streamIds.countP (peerPred c bid) + (if bid = decide (w.val % 4 < 2) then 1 else 0) := by
    intro bid
    rw [List.countP_append]
    simp only [List.countP_singleton, peerPred, hpeer, Bool.not_false, Bool.true_and]
    by_cases hd : w.val % 4 < 2 <;> cases bid <;> simp [hd]
  have hlocalC : (a.streamIds ++ [w.val]).countP (Http3Engine.localStreamId c) =
      a.streamIds.countP (Http3Engine.localStreamId c) := by
    rw [List.countP_append]; simp [hpeer]
  have hreqv : (row v).kind = .request ↔ w.val % 4 < 2 := by
    rw [hv]; by_cases hd : w.val % 4 < 2 <;> simp [peerRow, hd]
  have hput : ∀ id, (Http3Engine.putStream a w.val (row v)).streams id =
      if id = w.val then some (row v) else a.streams id := fun id => rfl
  have hreq : ∀ x ∈ a.streamIds, isRequest (Http3Engine.putStream a w.val (row v)) x = isRequest a x := by
    intro x hx
    have hxw : x ≠ w.val := fun e => hwa (e ▸ hx)
    simp [isRequest, hput, hxw]
  have hb := h.peerBound
  rw [peerRowCount_eq, peerRowCount_eq] at hb
  unfold Http3Engine.PeerOpenCredit at credit
  rw [peerRowCount_eq] at credit
  have hpb0 := h.peerBidi
  have hpu0 := h.peerUni
  rw [peerRowCount_eq] at hpb0 hpu0
  exact core_rows h r' pb pu m _ _ (rs ++ [(w, v)]) hh
    (by have := List.Nodup.concat hw hnd; simpa [List.concat_eq_append] using this)
    (by simp only [hwa, ↓reduceIte]; rw [hids]; simp)
    (fun id => by
      rw [lookup_append rs w v hw id]
      by_cases hx : id = w.val
      · simp [hx]
      · simp [hx, hst])
    (by
      show pb.val = (Http3Engine.putStream a w.val (row v)).streamIds.countP (peerPred c true)
      rw [hidsP, hcount, hpb, hpb0]
      by_cases hd : w.val % 4 < 2 <;> simp [hd])
    (by
      show pu.val = (Http3Engine.putStream a w.val (row v)).streamIds.countP (peerPred c false)
      rw [hidsP, hcount, hpu, hpu0]
      by_cases hd : w.val % 4 < 2 <;> simp [hd])
    (by
      show m.val = (Http3Engine.putStream a w.val (row v)).streamIds.countP
        (isRequest (Http3Engine.putStream a w.val (row v)))
      rw [hidsP, List.countP_append, count_congr _ hreq, hm, h.messages]
      by_cases hd : w.val % 4 < 2
      · have : (row v).kind = .request := hreqv.mpr hd
        simp [hd, isRequest, hput, this]
      · have : (row v).kind ≠ .request := fun e => hd (hreqv.mp e)
        simp [hd, isRequest, hput, this])
    (by
      show (Http3Engine.putStream a w.val (row v)).streamIds.countP (Http3Engine.localStreamId c) +
        [a.localControl, a.localEncoder, a.localDecoder].countP Option.isNone = 3
      rw [hidsP, hlocalC]
      exact h.localRows)
    (fun id r hs hk => by
      by_cases hx : id = w.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        exact server (hreqv.mp hk)
      · simp only [hx, ↓reduceIte] at hs; exact h.clientRequests id r hs hk)
    (fun id r hs hk => by
      by_cases hx : id = w.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs; subst hx
        refine ⟨?_, hreqv.mp hk, hpeer⟩
        have hd := hreqv.mp hk
        rw [hv]; simp [peerRow, hd]
      · simp only [hx, ↓reduceIte] at hs; exact h.requestsOpen id r hs hk)
    (fun id r hs hl => by
      by_cases hx : id = w.val
      · subst hx; rw [hpeer] at hl; cases hl
      · simp only [hx, ↓reduceIte] at hs; exact h.localCritical id r hs hl)
    (by
      unfold Http3Engine.peerRowCount
      simp only [hwa, ↓reduceIte]
      show (a.streamIds ++ [w.val]).countP (peerPred c true) ≤ c.maxBidirectional ∧
        (a.streamIds ++ [w.val]).countP (peerPred c false) ≤ c.maxUnidirectional
      rw [hcount, hcount]
      by_cases hd : w.val % 4 < 2
      · simp only [hd, decide_true, ↓reduceIte] at credit ⊢; simp; omega
      · simp only [hd, decide_false, ↓reduceIte] at credit ⊢; simp; omega)

theorem peer_row_core (h : Core c s a) (w : U64) (hpeer : Http3Engine.localStreamId c w.val = false)
    (habs : a.streams w.val = none) (credit : Http3Engine.PeerOpenCredit c a w.val)
    (server : w.val % 4 < 2 → c.role = .server) :
    ∃ s', Http3.peer_row s w (decide (w.val % 4 < 2)) = ok s' ∧ s'.config = s.config ∧
      s'.charge = s.charge ∧ Core c s' (Http3Engine.putStream a w.val (peerRow (decide (w.val % 4 < 2)))) := by
  obtain ⟨rs, hrs, hnd, hids, hst⟩ := h.rowsHeld
  have room := rows_room h rs hrs hids w.val credit
  have hb := h.peerBound
  have hpb0 := h.peerBidi
  have hpu0 := h.peerUni
  have hmsg := h.messages
  have hle : a.streamIds.countP (isRequest a) ≤ a.streamIds.countP (peerPred c true) := by
    apply List.countP_mono_left
    intro x _ hx
    unfold isRequest at hx
    cases hs : a.streams x with
    | none => rw [hs] at hx; cases hx
    | some r =>
      rw [hs] at hx
      have hk : r.kind = .request := by simpa using hx
      obtain ⟨_, hb2, hl⟩ := h.requestsOpen x r hs hk
      simp [peerPred, hl, hb2]
  have credit' := credit
  unfold Http3Engine.PeerOpenCredit at credit
  rw [peerRowCount_eq] at credit hpb0 hpu0
  by_cases hd : w.val % 4 < 2
  · obtain ⟨r', hr', hh, _⟩ := push_rows h rs hrs hnd hids hst w habs ⟨.Request, false, true, true, false, false⟩ room
    simp only [hd, decide_true, ↓reduceIte] at credit
    have hmb := u64_val_lt s.config.max_bidirectional
    rw [h.config.maxBidirectional] at credit
    obtain ⟨pb, hpb, hpbv⟩ := u64_add s.peer_bidi 1#u64 (by rw [hpb0]; simp; omega)
    obtain ⟨m, hm, hmv⟩ := u64_add s.messages 1#u64 (by rw [hmsg]; simp; omega)
    refine ⟨{ s with rows := r', peer_bidi := pb, peer_uni := s.peer_uni, messages := m }, ?_, rfl, rfl, ?_⟩
    · simp only [Http3.peer_row, hd, decide_true, ↓reduceIte]
      rw [hr']
      simp only [bind_ok, hpb, hm]
      rfl
    · have := peer_core h rs hnd hids hst w ⟨.Request, false, true, true, false, false⟩ habs hpeer credit'
        (by simp [hd, peerRow, row, kind]) server r' hh pb s.peer_uni m
        (by simp [hd, hpbv]) (by simp [hd]) (by simp [hd, hmv])
      simpa [hd, peerRow, row, kind] using this
  · obtain ⟨r', hr', hh, _⟩ := push_rows h rs hrs hnd hids hst w habs ⟨.Prefix, false, true, false, false, false⟩ room
    simp only [hd, decide_false, ↓reduceIte] at credit
    have hmu := u64_val_lt s.config.max_unidirectional
    rw [h.config.maxUnidirectional] at credit
    obtain ⟨pu, hpu, hpuv⟩ := u64_add s.peer_uni 1#u64 (by rw [hpu0]; simp; omega)
    refine ⟨{ s with rows := r', peer_bidi := s.peer_bidi, peer_uni := pu, messages := s.messages }, ?_, rfl, rfl, ?_⟩
    · simp only [Http3.peer_row, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hr']
      simp only [bind_ok, hpu]
      rfl
    · have := peer_core h rs hnd hids hst w ⟨.Prefix, false, true, false, false, false⟩ habs hpeer credit'
        (by simp [hd, peerRow, row, kind]) server r' hh s.peer_bidi pu s.messages
        (by simp [hd]) (by simp [hd, hpuv]) (by simp [hd])
      simpa [hd, peerRow, row, kind] using this

theorem peer_credit_spec (h : Core c s a) (bidi : Bool) :
    Http3.peer_credit s bidi = ok (decide (Http3Engine.peerRowCount c a bidi <
      if bidi then c.maxBidirectional else c.maxUnidirectional)) := by
  unfold Http3.peer_credit
  cases bidi
  · simp [u64_lt, h.peerUni, h.config.maxUnidirectional]
  · simp [u64_lt, h.peerBidi, h.config.maxBidirectional]

theorem peer_parity_spec (h : Core c s a) :
    ∃ p : U64, Http3.peer_parity s = ok p ∧ p.val = if c.role = .client then 1 else 0 := by
  unfold Http3.peer_parity
  rw [client_spec, bind_ok, h.config.role]
  cases s.config.role <;> simp [role]

theorem live_peer_open (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (ready : Http3Engine.InputReady c a (.peerOpen w.val)) :
    ∃ o, Http3.prepare_live s (.PeerOpen w) = ok o ∧ Prepared c s a (.peerOpen w.val) o := by
  obtain ⟨p, hp, hpv⟩ := peer_parity_spec h.toCore
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  obtain ⟨m2, hm2, hm2v⟩ := u64_rem2 w
  have hlt2 : (m4 < 2#u64) ↔ w.val % 4 < 2 := by rw [u64_lt, hm4v]; simp
  simp only [Http3.prepare_live, Http3.prepare_peer_open, hp, absent_spec h.toCore, hm4, hm2,
    peer_credit_spec h.toCore, bind_ok]
  have hcredit : (Http3Engine.peerRowCount c a (decide (m4 < 2#u64)) <
      if m4 < 2#u64 then c.maxBidirectional else c.maxUnidirectional) ↔
      Http3Engine.PeerOpenCredit c a w.val := by
    unfold Http3Engine.PeerOpenCredit
    by_cases hd : w.val % 4 < 2 <;> simp [hlt2, hd]
  have hpar : (m2 = p) ↔ w.val % 2 = if c.role = .client then 1 else 0 := by
    rw [u64_eq, hm2v, hpv]
  have hfresh : Http3Engine.ProviderNoRetainedAlias a w.val := by
    intro push prev hpush; rw [h.unfilled.pushes] at hpush; cases hpush
  by_cases hgo : Http3Engine.VarInt w.val ∧ (w.val % 2 = if c.role = .client then 1 else 0) ∧
      a.streams w.val = none ∧ Http3Engine.PeerOpenCredit c a w.val
  · obtain ⟨hvar, hparity, habs, credit⟩ := hgo
    have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (m2 = p) &&
        decide (a.streams w.val = none) &&
        decide (Http3Engine.peerRowCount c a (decide (m4 < 2#u64)) <
          if decide (m4 < 2#u64) = true then c.maxBidirectional else c.maxUnidirectional)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨(varint_le w).mpr hvar, hpar.mpr hparity⟩, habs⟩, hcredit.mpr credit⟩
    rw [hcond]
    simp only [↓reduceIte]
    have cstep := Http3Engine.CoreStep.peerOpen (c := c) a w.val ⟨hvar, hparity⟩ ⟨habs, hfresh⟩ credit
    have hpeer : Http3Engine.localStreamId c w.val = false := by
      unfold Http3Engine.localStreamId
      rw [hparity]
      cases c.role <;> simp
    have hfirst : ¬ (a.streams w.val ≠ none ∨ ¬ Http3Engine.VarInt w.val ∨
        w.val % 2 = if c.role = .client then 0 else 1) := by
      rw [hparity]; cases c.role <;> simp [habs, hvar]
    have hgoaway : ¬ ∃ n, a.sentGoaway = some n ∧ n ≤ w.val := by
      rw [h.unfilled.sentGoaway]; simp
    by_cases h1 : m4 = 1#u64
    · have h1v : w.val % 4 = 1 := by rw [← hm4v, h1]; rfl
      have e : Http3Engine.peerOpen c a w.val = Http3Engine.connectionError a (error .StreamCreation) := by
        unfold Http3Engine.peerOpen
        simp only [hfirst, ↓reduceIte, h1v]
        rfl
      rw [e] at cstep
      obtain ⟨q, hq, hpre⟩ := error_prepared h closed ready .StreamCreation cstep
      exact ⟨some q, by simp [h1, hq], hpre⟩
    · have h1v : w.val % 4 ≠ 1 := by intro e; apply h1; rw [u64_eq, hm4v, e]; rfl
      have server : w.val % 4 < 2 → c.role = .server := by
        intro hd
        have h0 : w.val % 4 = 0 := by omega
        have h20 : w.val % 2 = 0 := by omega
        rw [h20] at hparity
        cases hr : c.role
        · rw [hr] at hparity; simp at hparity
        · rfl
      have e : Http3Engine.peerOpen c a w.val = Http3Engine.putStream a w.val (peerRow (decide (w.val % 4 < 2))) := by
        unfold Http3Engine.peerOpen
        simp only [hfirst, ↓reduceIte, h1v]
        by_cases h0 : w.val % 4 = 0
        · have hd : w.val % 4 < 2 := by omega
          simp [h0, hgoaway, peerRow, hd]
        · have hd : ¬ w.val % 4 < 2 := by omega
          simp [h0, peerRow, hd]
      rw [e] at cstep
      obtain ⟨s', hs', hc, hch, hr⟩ := peer_row_core h.toCore w hpeer habs credit server
      have hb : decide (m4 < 2#u64) = decide (w.val % 4 < 2) := by simp [hlt2]
      refine ⟨some (.PeerRow w (decide (m4 < 2#u64)), s.charge), by simp [h1], ?_⟩
      rw [hb]
      exact some_of h closed ready cstep (Or.inl closed) (charge_same h.toCore rfl rfl rfl rfl)
        fun _ => ⟨s', by simp only [Http3.commit]; exact hs', hc, hr⟩
  · have hcond : (decide (w ≤ fictionet_engine_http3.VARINT_MAX) && decide (m2 = p) &&
        decide (a.streams w.val = none) &&
        decide (Http3Engine.peerRowCount c a (decide (m4 < 2#u64)) <
          if decide (m4 < 2#u64) = true then c.maxBidirectional else c.maxUnidirectional)) = false := by
      rw [Bool.eq_false_iff]; intro hc; apply hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨(varint_le w).mp hc.1.1.1, hpar.mp hc.1.1.2, hc.1.2, hcredit.mp hc.2⟩
    rw [hcond]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | peerOpen _ provider fresh credit => exact hgo ⟨provider.1, provider.2, fresh.1, credit⟩

end Http3EngineRefines
