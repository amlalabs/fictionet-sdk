import Http3EngineRefines.Prefix

/-! # Row retirement

`CoreStep.retireStream`: a row both of whose halves ended is forgotten, and
its counts with it (RFC 9114 sections 4.1, 4.4 and 6; RFC 9000 section
4.6). -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct keyOf)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem eraseKey_filter (w : Nat) (l : List Nat) :
    Admission.eraseKey id w l = l.filter (· != w) := rfl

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
    · have hw' : w ∈ rest := by simp at hw; rcases hw with e | e; exacts [absurd e.symm hx, e]
      have := ih hnd.2 hw'
      simp [List.filter_cons, hx, List.countP_cons]
      omega

/-- A count lowered by one when `p` holds. -/
theorem sub_if (x : U64) (p : Bool) (hx : p = true → 1 ≤ x.val) :
    ∃ y : U64, (p = true → x - 1#u64 = ok y) ∧ (p = false → y = x) ∧
      y.val + (if p then 1 else 0) = x.val := by
  cases p with
  | false => exact ⟨x, (fun e => by cases e), (fun _ => rfl), by simp⟩
  | true =>
    obtain ⟨y, hy, hyv⟩ := u64_sub x 1#u64 (by simpa using hx rfl)
    exact ⟨y, (fun _ => hy), (fun e => by cases e), by simp [hyv]; have := hx rfl; omega⟩

theorem is_request_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_request k = ok (kind k == .request) := by
  cases k <;> rfl

theorem forget_row_spec (h : Rel c s a) (w : U64) (v : fictionet_engine_http3.Row)
    (hbidi : peerPred c true w.val = true → 1 ≤ s.peer_bidi.val)
    (huni : peerPred c false w.val = true → 1 ≤ s.peer_uni.val)
    (hm : kind v.kind = .request → 1 ≤ s.messages.val) (t : fictionet_core.table.Table U64 fictionet_engine_http3.Row ROWS) :
    ∃ pb pu m : U64, Http3.forget_row { s with rows := t } w v =
        ok { s with rows := t, peer_bidi := pb, peer_uni := pu, messages := m } ∧
      pb.val + (if peerPred c true w.val then 1 else 0) = s.peer_bidi.val ∧
      pu.val + (if peerPred c false w.val then 1 else 0) = s.peer_uni.val ∧
      m.val + (if kind v.kind == .request then 1 else 0) = s.messages.val := by
  obtain ⟨m2, hm2, hm2v⟩ := u64_rem2 w
  obtain ⟨m4, hm4, hm4v⟩ := u64_rem4 w
  have hpeer : (m2 = if c.role = .client then 1#u64 else 0#u64) ↔
      Http3Engine.localStreamId c w.val = false := by
    rw [u64_eq, hm2v]
    simp only [Http3Engine.localStreamId, beq_eq_false_iff_ne]
    split <;> simp
  have hbv : (m4 < 2#u64) ↔ w.val % 4 < 2 := by rw [u64_lt, hm4v]; rfl
  have cb : (decide (m2 = if c.role = .client then 1#u64 else 0#u64) && decide (m4 < 2#u64)) =
      peerPred c true w.val := by
    simp only [peerPred, Bool.decide_iff_dist, decide_eq_decide.mpr hpeer, decide_eq_decide.mpr hbv]
    cases Http3Engine.localStreamId c w.val <;> cases decide (w.val % 4 < 2) <;> rfl
  have cu : (decide (m2 = if c.role = .client then 1#u64 else 0#u64) && decide (¬ m4 < 2#u64)) =
      peerPred c false w.val := by
    simp only [peerPred, decide_not, decide_eq_decide.mpr hpeer, decide_eq_decide.mpr hbv]
    cases Http3Engine.localStreamId c w.val <;> cases decide (w.val % 4 < 2) <;> rfl
  obtain ⟨pb, hpb1, hpb2, hpbv⟩ := sub_if s.peer_bidi (peerPred c true w.val) hbidi
  obtain ⟨pu, hpu1, hpu2, hpuv⟩ := sub_if s.peer_uni (peerPred c false w.val) huni
  obtain ⟨m, hm1, hm2', hmv⟩ := sub_if s.messages (kind v.kind == .request)
    (fun e => hm (by simpa using e))
  refine ⟨pb, pu, m, ?_, hpbv, hpuv, hmv⟩
  have hpar : Http3.peer_parity { s with rows := t } = Http3.peer_parity s := rfl
  unfold Http3.forget_row
  simp only [hm2, hpar, peer_parity_spec h, hm4, bind_ok, is_request_spec, cb, cu]
  cases hB : peerPred c true w.val <;> cases hU : peerPred c false w.val <;>
    cases hR : (kind v.kind == .request) <;>
    simp only [hB, hU, hR, Bool.false_eq_true, ↓reduceIte, bind_ok, hpb1, hpu1, hm1, hpb2, hpu2, hm2']

theorem is_ignored_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_ignored k = ok (decide (kind k = .ignored)) := by
  cases k <;> rfl

theorem count_pos (p : Nat → Bool) (l : List Nat) (w : Nat) (hw : w ∈ l) (hp : p w = true) :
    1 ≤ l.countP p := by
  have := List.countP_pos_iff.mpr ⟨w, hw, hp⟩
  omega

/-- The relation after a row is removed and its counts lowered. -/
theorem rel_remove (h : Rel c s a) (w : U64) (v : fictionet_engine_http3.Row) (i : Usize)
    (hi : i.val < s.rows.rows.val.length) (he : s.rows.rows.val[i.val] = some (w, v))
    (t : fictionet_core.table.Table U64 fictionet_engine_http3.Row ROWS)
    (ht : t.rows.val = s.rows.rows.val.set i.val none) (pb pu m : U64)
    (hpb : pb.val + (if peerPred c true w.val then 1 else 0) = s.peer_bidi.val)
    (hpu : pu.val + (if peerPred c false w.val then 1 else 0) = s.peer_uni.val)
    (hm : m.val + (if kind v.kind == .request then 1 else 0) = s.messages.val) :
    Rel c { s with rows := t, peer_bidi := pb, peer_uni := pu, messages := m }
      (Http3Engine.retireStream a w.val) := by
  have hl : lookup s.rows.rows.val w.val = some v :=
    (lookup_some_iff h.distinct w.val v).mpr ⟨i.val, hi, w, he, rfl⟩
  have hw := mem_ids h w.val v hl
  have hnd : a.streamIds.Nodup := h.streamIds.nodup_iff.mpr (keysOf_nodup h.distinct)
  have hids : (Http3Engine.retireStream a w.val).streamIds = a.streamIds.filter (· != w.val) := rfl
  have hstreams : ∀ id, (Http3Engine.retireStream a w.val).streams id =
      if id = w.val then none else a.streams id := fun id => by
    simp [Http3Engine.retireStream, Admission.clearAt]
  have hs := stream_of_lookup h w v hl
  refine { h with
    distinct := by rw [ht]; exact TableProofs.distinct_remove _ h.distinct _
    streams := fun id => by
      rw [hstreams id, ht, lookup_remove h.distinct i.val hi w v he id]
      split
      · rfl
      · exact h.streams id
    streamIds := by
      rw [hids, ht, keysOf_remove h.distinct i.val hi w v he]
      exact h.streamIds.filter _
    peerBidi := by
      show pb.val = _
      rw [peerRowCount_eq, hids]
      have := countP_filter_ne (peerPred c true) w.val a.streamIds hnd hw
      rw [← peerRowCount_eq, ← h.peerBidi] at this
      omega
    peerUni := by
      show pu.val = _
      rw [peerRowCount_eq, hids]
      have := countP_filter_ne (peerPred c false) w.val a.streamIds hnd hw
      rw [← peerRowCount_eq, ← h.peerUni] at this
      omega
    messages := by
      show m.val = _
      rw [hids]
      have hcongr : (a.streamIds.filter (· != w.val)).countP (isRequest (Http3Engine.retireStream a w.val)) =
          (a.streamIds.filter (· != w.val)).countP (isRequest a) := by
        apply List.countP_congr
        intro x hx
        have hxw : x ≠ w.val := by simpa using (List.mem_filter.mp hx).2
        simp [isRequest, hstreams x, hxw]
      rw [hcongr]
      have := countP_filter_ne (isRequest a) w.val a.streamIds hnd hw
      rw [← h.messages] at this
      have hrw : isRequest a w.val = (kind v.kind == .request) := by simp [isRequest, hs, row]
      rw [hrw] at this
      omega
    clientRequests := fun id r hsid hk => by
      rw [hstreams id] at hsid
      split at hsid
      · cases hsid
      · exact h.clientRequests id r hsid hk
    requestsOpen := fun id r hsid hk => by
      rw [hstreams id] at hsid
      split at hsid
      · cases hsid
      · exact h.requestsOpen id r hsid hk }

/-- `CoreStep.retireStream`. -/
theorem retire_took (h : Rel c s a) (w : U64) :
    ∃ b s', Http3.retire_stream s w = ok (b, s') ∧ Took c s a (.retireStream w.val) b s' := by
  unfold Http3.retire_stream
  cases hl : lookup s.rows.rows.val w.val with
  | none => exact ⟨false, s, by simp [find_none s h.distinct w hl], took_refused⟩
  | some v =>
    obtain ⟨i, hfind, hi, he⟩ := find_some s h.distinct w v hl
    have hget : fictionet_core.table.Table.get s.rows i = ok (some v) := by
      rw [TableProofs.get_spec]; simp [List.getElem?_eq_getElem hi, he, TableProofs.valueOf]
    simp only [hfind, hget, bind_ok, is_ignored_spec, critical_kind_spec, is_server_spec h]
    have hs := stream_of_lookup h w v hl
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨hro, hso⟩, hcrit⟩, hwho⟩ := hc
      have hro : v.receiving_open = false := by simpa using hro
      have hso : v.sending_open = false := by simpa using hso
      have retirable : Http3Engine.Retirable c a w.val := by
        refine ⟨row v, hs, hro, hso, rfl, ?_, ?_, ?_, ?_, mem_ids h w.val v hl⟩
        · intro e; exact hcrit (Or.inl e)
        · intro e; exact hcrit (Or.inr (Or.inl e))
        · intro e; exact hcrit (Or.inr (Or.inr e))
        · rcases hwho with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inr (Or.inr e))
      obtain ⟨t, hrm, ht⟩ := TableProofs.remove_spec s.rows i
      have hrm' : fictionet_core.table.Table.remove s.rows i = ok (some (w, v), t) := by
        rw [hrm]; simp [List.getElem?_eq_getElem hi, he]
      have hw := mem_ids h w.val v hl
      obtain ⟨pb, pu, m, hf, hpb, hpu, hm⟩ := forget_row_spec h w v
        (fun hp => by rw [h.peerBidi, peerRowCount_eq]; exact count_pos _ _ _ hw hp)
        (fun hp => by rw [h.peerUni, peerRowCount_eq]; exact count_pos _ _ _ hw hp)
        (fun hk => by
          rw [h.messages]
          exact count_pos _ _ _ hw (by simp [isRequest, hs, row, hk]))
        t
      refine ⟨true, { s with rows := t, peer_bidi := pb, peer_uni := pu, messages := m }, ?_,
        took_step (.retireStream a w.val retirable) (rel_remove h w v i hi he t ht pb pu m hpb hpu hm)⟩
      rw [hrm']
      simp only [bind_ok]
      show (do let self1 ← Http3.forget_row { s with rows := t } w v; ok (true, self1)) = _
      rw [hf]; simp
    · exact ⟨false, s, rfl, took_refused⟩

end Http3EngineRefines
