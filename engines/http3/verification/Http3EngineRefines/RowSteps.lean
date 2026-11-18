import Http3EngineRefines.ClosingSteps

/-! # The relation through row changes

How `Rel` carries over when the engine adds a row for a new stream, writes
a held row, or removes one, with the spec's `putStream` and `retireStream`
on the other side and the spec's counts recomputed. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The spec's counter predicate for peer rows of one direction. -/
def peerPred (c : Http3Engine.Config) (bidi : Bool) (id : Nat) : Bool :=
  !Http3Engine.localStreamId c id && (decide (id % 4 < 2) == bidi)

theorem peerRowCount_eq (c : Http3Engine.Config) (a : Http3Engine.Connection) (bidi : Bool) :
    Http3Engine.peerRowCount c a bidi = a.streamIds.countP (peerPred c bidi) := rfl

theorem not_mem_ids (h : Rel c s a) (w : Nat) (hl : lookup s.rows.rows.val w = none) :
    w ∉ a.streamIds := by
  rw [h.streamIds.mem_iff, mem_keysOf_iff_lookup h.distinct]
  exact fun hn => hn hl

theorem mem_ids (h : Rel c s a) (w : Nat) (v : fictionet_engine_http3.Row)
    (hl : lookup s.rows.rows.val w = some v) : w ∈ a.streamIds := by
  rw [h.streamIds.mem_iff, mem_keysOf_iff_lookup h.distinct, hl]
  exact fun hn => by cases hn

/-- The spec state with a new row. -/
theorem put_new (a : Http3Engine.Connection) (w : Nat) (v : Http3Engine.Stream) (hw : w ∉ a.streamIds) :
    (Http3Engine.putStream a w v).streamIds = a.streamIds ++ [w] := by
  simp [Http3Engine.putStream, hw]

theorem put_old (a : Http3Engine.Connection) (w : Nat) (v : Http3Engine.Stream) (hw : w ∈ a.streamIds) :
    (Http3Engine.putStream a w v).streamIds = a.streamIds := by
  simp [Http3Engine.putStream, hw]

theorem isRequest_put_other (a : Http3Engine.Connection) (w : Nat) (v : Http3Engine.Stream) (x : Nat)
    (hx : x ≠ w) : isRequest (Http3Engine.putStream a w v) x = isRequest a x := by
  simp [isRequest, Http3Engine.putStream, hx]

theorem isRequest_put_self (a : Http3Engine.Connection) (w : Nat) (v : Http3Engine.Stream) :
    isRequest (Http3Engine.putStream a w v) w = (v.kind == .request) := by
  simp [isRequest, Http3Engine.putStream]

/-- A new row: the relation for the engine with the table, counters and
spec state all updated. -/
theorem rel_put_new (h : Rel c s a) (w : U64) (v : fictionet_engine_http3.Row)
    (t : fictionet_core.table.Table U64 fictionet_engine_http3.Row ROWS)
    (hd : Distinct t.rows.val)
    (hlook : ∀ id, lookup t.rows.val id = if id = w.val then some v else lookup s.rows.rows.val id)
    (hperm : (keysOf t.rows.val).Perm (keysOf s.rows.rows.val ++ [w.val]))
    (habsent : lookup s.rows.rows.val w.val = none) (pb pu m : U64)
    (hpb : pb.val = s.peer_bidi.val + (if peerPred c true w.val then 1 else 0))
    (hpu : pu.val = s.peer_uni.val + (if peerPred c false w.val then 1 else 0))
    (hm : m.val = s.messages.val + (if (kind v.kind == .request) then 1 else 0))
    (hreq : kind v.kind = .request → c.role = .server ∧ v.receiving_open = true ∧ w.val % 4 < 2 ∧
      Http3Engine.localStreamId c w.val = false) :
    Rel c { s with rows := t, peer_bidi := pb, peer_uni := pu, messages := m }
      (Http3Engine.putStream a w.val (row v)) := by
  have hw := not_mem_ids h w.val habsent
  have hids := put_new a w.val (row v) hw
  have hstreams : ∀ id, (Http3Engine.putStream a w.val (row v)).streams id =
      (lookup t.rows.val id).map row := by
    intro id
    rw [hlook id]
    simp only [Http3Engine.putStream]
    split
    · rfl
    · exact h.streams id
  refine { h with
    distinct := hd
    streams := hstreams
    streamIds := by rw [hids]; exact (h.streamIds.append_right [w.val]).trans hperm.symm
    peerBidi := by
      rw [peerRowCount_eq, hids, List.countP_append, ← peerRowCount_eq, ← h.peerBidi, hpb]
      simp [List.countP_singleton]
    peerUni := by
      rw [peerRowCount_eq, hids, List.countP_append, ← peerRowCount_eq, ← h.peerUni, hpu]
      simp [List.countP_singleton]
    messages := by
      rw [hids, List.countP_append, hm, h.messages]
      congr 1
      · apply List.countP_congr
        intro x hx
        have hxw : x ≠ w.val := fun e => hw (e ▸ hx)
        rw [isRequest_put_other a w.val (row v) x hxw]
      · simp [List.countP_singleton, isRequest_put_self, row]
    clientRequests := by
      intro id r hs hk
      simp only [Http3Engine.putStream] at hs
      split at hs
      · cases hs; exact (hreq hk).1
      · exact h.clientRequests id r hs hk
    requestsOpen := by
      intro id r hs hk
      simp only [Http3Engine.putStream] at hs
      split at hs
      · rename_i hid
        cases hs
        obtain ⟨_, ho, hb, hl⟩ := hreq hk
        subst hid
        exact ⟨ho, hb, hl⟩
      · exact h.requestsOpen id r hs hk }

/-- A held row written: the relation for the engine with the new table and
the spec state with the new row. The row's request kind does not change. -/
theorem rel_put_old (h : Rel c s a) (w : U64) (old v : fictionet_engine_http3.Row)
    (t : fictionet_core.table.Table U64 fictionet_engine_http3.Row ROWS)
    (hold : lookup s.rows.rows.val w.val = some old)
    (hd : Distinct t.rows.val)
    (hlook : ∀ id, lookup t.rows.val id = if id = w.val then some v else lookup s.rows.rows.val id)
    (hkeys : keysOf t.rows.val = keysOf s.rows.rows.val)
    (hkind : (kind v.kind == .request) = (kind old.kind == .request))
    (hreq : kind v.kind = .request → v.receiving_open = true) :
    Rel c { s with rows := t } (Http3Engine.putStream a w.val (row v)) := by
  have hw := mem_ids h w.val old hold
  have hids := put_old a w.val (row v) hw
  have hstreams : ∀ id, (Http3Engine.putStream a w.val (row v)).streams id =
      (lookup t.rows.val id).map row := by
    intro id
    rw [hlook id]
    simp only [Http3Engine.putStream]
    split
    · rfl
    · exact h.streams id
  have hold' : a.streams w.val = some (row old) := by rw [h.streams, hold]; rfl
  refine { h with
    distinct := hd
    streams := hstreams
    streamIds := by rw [hids, hkeys]; exact h.streamIds
    peerBidi := by rw [peerRowCount_eq, hids, ← peerRowCount_eq]; exact h.peerBidi
    peerUni := by rw [peerRowCount_eq, hids, ← peerRowCount_eq]; exact h.peerUni
    messages := by
      rw [hids, h.messages]
      apply List.countP_congr
      intro x hx
      by_cases hxw : x = w.val
      · subst hxw
        rw [isRequest_put_self]
        simp [isRequest, hold', row, hkind]
      · rw [isRequest_put_other a w.val (row v) x hxw]
    clientRequests := by
      intro id r hs hk
      simp only [Http3Engine.putStream] at hs
      split at hs
      · rename_i hid
        cases hs
        subst hid
        have hk' : kind old.kind = .request := by
          have := hkind; simp [row] at hk; rw [hk] at this; simpa using this.symm
        exact h.clientRequests _ _ hold' (by simp [row, hk'])
      · exact h.clientRequests id r hs hk
    requestsOpen := by
      intro id r hs hk
      simp only [Http3Engine.putStream] at hs
      split at hs
      · rename_i hid
        cases hs
        subst hid
        have hk' : kind old.kind = .request := by
          have := hkind; simp [row] at hk; rw [hk] at this; simpa using this.symm
        obtain ⟨_, hb, hl⟩ := h.requestsOpen _ _ hold' (by simp [row, hk'])
        exact ⟨hreq (by simpa [row] using hk), hb, hl⟩
      · exact h.requestsOpen id r hs hk }

end Http3EngineRefines
