import Http3EngineRefines.Terminal

/-! # Peer streams opening, and rows retiring

The rows a peer stream adds (`peer_row_core`; both sides of `peerOpen` are
in `Goaway.lean`) and `retireStream` (RFC 9114 sections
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
  have hw : w.val ∉ rs.map (·.1.val) := by
    rw [← lookup_none_iff, ← hst]; exact habs
  obtain ⟨r', hr', hh⟩ := Http3Rows.push_spec _ s.rows rs hrs w v room hw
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
    (hh : Http3Rows.Holds r' (rs ++ [(w, v)])) (pb pu : U64)
    (hpb : pb.val = s.peer_bidi.val + (if w.val % 4 < 2 then 1 else 0))
    (hpu : pu.val = s.peer_uni.val + (if w.val % 4 < 2 then 0 else 1)) :
    Core c { s with rows := r', peer_bidi := pb, peer_uni := pu }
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
  have hb := h.peerBound
  rw [peerRowCount_eq, peerRowCount_eq] at hb
  unfold Http3Engine.PeerOpenCredit at credit
  rw [peerRowCount_eq] at credit
  have hpb0 := h.peerBidi
  have hpu0 := h.peerUni
  rw [peerRowCount_eq] at hpb0 hpu0
  exact core_rows h r' pb pu _ _ (rs ++ [(w, v)]) hh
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
        refine ⟨hreqv.mp hk, hpeer, fun _ => ?_⟩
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
    (fun id r hs hp => by
      by_cases hx : id = w.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        rw [hv] at hp
        by_cases hd : w.val % 4 < 2 <;> simp [peerRow, hd] at hp
      · simp only [hx, ↓reduceIte] at hs; exact h.pendingRows id r hs hp)
    (fun id r hs => by
      by_cases hx : id = w.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        rw [hv]; by_cases hd : w.val % 4 < 2 <;> simp [peerRow, hd, row, PendingValid]
      · simp only [hx, ↓reduceIte] at hs; exact h.pendingValid id r hs)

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
  have credit' := credit
  unfold Http3Engine.PeerOpenCredit at credit
  rw [peerRowCount_eq] at credit hpb0 hpu0
  by_cases hd : w.val % 4 < 2
  · obtain ⟨r', hr', hh, _⟩ := push_rows h rs hrs hnd hids hst w habs ⟨.Request, false, true, true, false, false, false, false, false, .Empty, .Initial⟩ room
    simp only [hd, decide_true, ↓reduceIte] at credit
    have hmb := u64_val_lt s.config.max_bidirectional
    rw [h.config.maxBidirectional] at credit
    obtain ⟨pb, hpb, hpbv⟩ := u64_add s.peer_bidi 1#u64 (by rw [hpb0]; simp; omega)
    refine ⟨{ s with rows := r', peer_bidi := pb, peer_uni := s.peer_uni }, ?_, rfl, rfl, ?_⟩
    · simp only [Http3.peer_row, hd, decide_true, ↓reduceIte]
      rw [hr']
      simp only [bind_ok, hpb]
      rfl
    · have := peer_core h rs hnd hids hst w ⟨.Request, false, true, true, false, false, false, false, false, .Empty, .Initial⟩ habs hpeer credit'
        (by simp [hd, peerRow, row, kind, sendingOf]) server r' hh pb s.peer_uni
        (by simp [hd, hpbv]) (by simp [hd])
      simpa [hd, peerRow, row, kind, sendingOf] using this
  · obtain ⟨r', hr', hh, _⟩ := push_rows h rs hrs hnd hids hst w habs ⟨.Prefix, false, true, false, false, false, false, false, false, .Empty, .Initial⟩ room
    simp only [hd, decide_false, ↓reduceIte] at credit
    have hmu := u64_val_lt s.config.max_unidirectional
    rw [h.config.maxUnidirectional] at credit
    obtain ⟨pu, hpu, hpuv⟩ := u64_add s.peer_uni 1#u64 (by rw [hpu0]; simp; omega)
    refine ⟨{ s with rows := r', peer_bidi := s.peer_bidi, peer_uni := pu }, ?_, rfl, rfl, ?_⟩
    · simp only [Http3.peer_row, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hr']
      simp only [bind_ok, hpu]
      rfl
    · have := peer_core h rs hnd hids hst w ⟨.Prefix, false, true, false, false, false, false, false, false, .Empty, .Initial⟩ habs hpeer credit'
        (by simp [hd, peerRow, row, kind, sendingOf]) server r' hh s.peer_bidi pu
        (by simp [hd]) (by simp [hd, hpuv])
      simpa [hd, peerRow, row, kind, sendingOf] using this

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

end Http3EngineRefines
