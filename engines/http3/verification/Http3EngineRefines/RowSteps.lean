import Http3EngineRefines.Early

/-! # Row changes, on both sides

What each change of the engine's rows (`Rows.set`, `Rows.push`,
`Rows.remove`) is on the spec connection: `putStream` of an existing or a
new row, and `retireStream`. The lookup lemmas are about the list of (id,
row) pairs that `Http3Rows.Holds` relates to the rows; identities in it are
distinct. The scalar readers the row events share are here too. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

instance (r : Http3Spec.Role) (n : Nat) : Decidable (Http3Engine.ProviderReceiveDirection r n) := by
  unfold Http3Engine.ProviderReceiveDirection; infer_instance

instance (r : Http3Spec.Role) (n : Nat) : Decidable (Http3Engine.ProviderSendDirection r n) := by
  unfold Http3Engine.ProviderSendDirection; infer_instance

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## Scalars -/

theorem varint_val : (fictionet_engine_http3.VARINT_MAX).val = 2 ^ 62 - 1 := by
  unfold fictionet_engine_http3.VARINT_MAX; rfl

theorem varint_le (w : U64) : (w ≤ fictionet_engine_http3.VARINT_MAX) ↔ Http3Engine.VarInt w.val := by
  rw [u64_le, varint_val]
  simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem receive_direction_spec (h : Core c s a) (w : U64) :
    fictionet_engine_http3.receive_direction s.config.role w =
      ok (decide (Http3Engine.ProviderReceiveDirection c.role w.val)) := by
  obtain ⟨m, hm, hmv⟩ := u64_rem4 w
  unfold fictionet_engine_http3.receive_direction Http3Engine.ProviderReceiveDirection
  rw [h.config.role]
  cases s.config.role <;> simp [hm, role, u64_lt, u64_eq, hmv]

theorem send_direction_spec (h : Core c s a) (w : U64) :
    fictionet_engine_http3.send_direction s.config.role w =
      ok (decide (Http3Engine.ProviderSendDirection c.role w.val)) := by
  obtain ⟨m, hm, hmv⟩ := u64_rem4 w
  unfold fictionet_engine_http3.send_direction Http3Engine.ProviderSendDirection
  rw [h.config.role]
  cases s.config.role <;> simp [hm, role, u64_lt, u64_eq, hmv]

theorem critical_kind_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.critical_kind k =
      ok (decide (kind k = .control ∨ kind k = .encoder ∨ kind k = .decoder)) := by
  cases k <;> rfl

theorem quiet_kind_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.quiet_kind k =
      ok (decide (kind k = .prefix ∨ kind k = .pushPrefix ∨ kind k = .ignored)) := by
  cases k <;> rfl

theorem is_ignored_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_ignored k = ok (decide (kind k = .ignored)) := by
  cases k <;> rfl

theorem is_prefix_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_prefix k = ok (decide (kind k = .prefix)) := by
  cases k <;> rfl

theorem is_request_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_request k = ok (decide (kind k = .request)) := by
  cases k <;> rfl

/-! ## Lookup in the list of rows -/

theorem lookup_cons (p : U64 × fictionet_engine_http3.Row) (rs : Entries) (id : Nat) :
    lookup (p :: rs) id = if p.1.val = id then some (row p.2) else lookup rs id := by
  unfold lookup
  by_cases hp : p.1.val = id <;> simp [List.find?_cons, hp]

theorem lookup_none_of (rs : Entries) (id : Nat) (hn : id ∉ rs.map (·.1.val)) : lookup rs id = none := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rw [lookup_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp only [Ne.symm hn.1, ↓reduceIte]
    exact ih hn.2

/-- One row's value replaced. -/
theorem lookup_set (rs : Entries) (k : Nat) (hk : k < rs.length) (v : fictionet_engine_http3.Row)
    (hnd : (rs.map (·.1.val)).Nodup) (id : Nat) :
    lookup (rs.set k (rs[k].1, v)) id = if id = rs[k].1.val then some (row v) else lookup rs id := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, lookup_cons]
      by_cases hid : id = p.1.val
      · simp [hid]
      · simp [hid, Ne.symm hid]
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, lookup_cons]
      have hk' : k < rest.length := by simpa using hk
      rw [ih k hk' hnd.2]
      by_cases hp : p.1.val = id
      · have hne : id ≠ rest[k].1.val := by
          intro e
          apply hnd.1
          rw [List.mem_map]
          exact ⟨rest[k], List.getElem_mem hk', by rw [← e, ← hp]⟩
        simp [hp, hne]
      · simp [hp]

/-- A new row after the others. -/
theorem lookup_append (rs : Entries) (w : U64) (v : fictionet_engine_http3.Row)
    (hw : w.val ∉ rs.map (·.1.val)) (id : Nat) :
    lookup (rs ++ [(w, v)]) id = if id = w.val then some (row v) else lookup rs id := by
  induction rs with
  | nil =>
    simp only [List.nil_append, lookup_cons]
    by_cases hid : id = w.val
    · simp [hid]
    · simp [hid, Ne.symm hid, lookup]
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hw
    simp only [List.cons_append, lookup_cons]
    rw [ih hw.2]
    by_cases hp : p.1.val = id
    · have hne : id ≠ w.val := by rw [← hp]; exact fun e => hw.1 e.symm
      simp [hp, hne]
    · simp [hp]

/-- One row removed. -/
theorem lookup_erase (rs : Entries) (k : Nat) (hk : k < rs.length)
    (hnd : (rs.map (·.1.val)).Nodup) (id : Nat) :
    lookup (rs.eraseIdx k) id = if id = rs[k].1.val then none else lookup rs id := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.eraseIdx_cons_zero, List.getElem_cons_zero, lookup_cons]
      by_cases hid : id = p.1.val
      · simp only [hid, ↓reduceIte]
        apply lookup_none_of
        exact hnd.1
      · simp [hid, Ne.symm hid]
    | succ k =>
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, lookup_cons]
      have hk' : k < rest.length := by simpa using hk
      rw [ih k hk' hnd.2]
      by_cases hp : p.1.val = id
      · have hne : id ≠ rest[k].1.val := by
          intro e
          apply hnd.1
          rw [List.mem_map]
          exact ⟨rest[k], List.getElem_mem hk', by rw [← e, ← hp]⟩
        simp [hp, hne]
      · simp [hp]

theorem ids_set (rs : Entries) (k : Nat) (v : fictionet_engine_http3.Row) (hk : k < rs.length) :
    (rs.set k (rs[k].1, v)).map (·.1.val) = rs.map (·.1.val) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split <;> simp_all

theorem ids_erase (rs : Entries) (k : Nat) (hk : k < rs.length) (hnd : (rs.map (·.1.val)).Nodup) :
    (rs.eraseIdx k).map (·.1.val) = (rs.map (·.1.val)).filter (· != rs[k].1.val) := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.eraseIdx_cons_zero, List.getElem_cons_zero, List.map_cons, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [List.filter_eq_self]
      intro x hx
      simp only [bne_iff_ne, ne_eq]
      intro e; rw [e] at hx; exact hnd.1 hx
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.map_cons, List.filter_cons]
      have hne : (p.1.val != rest[k].1.val) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro e
        apply hnd.1
        rw [List.mem_map]
        exact ⟨rest[k], List.getElem_mem hk', e.symm⟩
      simp only [hne, ↓reduceIte]; rw [ih k hk' hnd.2]

/-! ## The counts the rows decide -/

theorem isRequest_of (a : Http3Engine.Connection) (id : Nat) :
    isRequest a id = (match a.streams id with | some r => r.kind == .request | none => false) := rfl

theorem count_congr {p q : Nat → Bool} (l : List Nat) (hpq : ∀ x ∈ l, p x = q x) :
    l.countP p = l.countP q := List.countP_congr (fun x hx => by rw [hpq x hx])

/-- The rows of the spec state are the engine's; the counts that depend
on the identities and the request rows only. -/
theorem core_rows (h : Core c s a) (r' : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (pb pu m : U64) (st : Nat → Option Http3Engine.Stream) (ids : List Nat)
    (rs : Entries) (hrs : Http3Rows.Holds r' rs) (hnd : (rs.map (·.1.val)).Nodup)
    (hids : ids = rs.map (·.1.val)) (hst : ∀ id, st id = lookup rs id)
    (hpb : pb.val = Http3Engine.peerRowCount c { a with streams := st, streamIds := ids } true)
    (hpu : pu.val = Http3Engine.peerRowCount c { a with streams := st, streamIds := ids } false)
    (hm : m.val = ids.countP (isRequest { a with streams := st, streamIds := ids }))
    (hlocal : Http3Engine.localRowSlots c { a with streams := st, streamIds := ids } = 3)
    (hcr : ∀ id r, st id = some r → r.kind = .request → c.role = .server)
    (hro : ∀ id r, st id = some r → r.kind = .request →
      r.receivingOpen = true ∧ id % 4 < 2 ∧ Http3Engine.localStreamId c id = false)
    (hlc : ∀ id r, st id = some r → Http3Engine.localStreamId c id = true →
      r.kind = .control ∨ r.kind = .encoder ∨ r.kind = .decoder)
    (hbound : Http3Engine.peerRowCount c { a with streams := st, streamIds := ids } true ≤ c.maxBidirectional ∧
      Http3Engine.peerRowCount c { a with streams := st, streamIds := ids } false ≤ c.maxUnidirectional) :
    Core c { s with rows := r', peer_bidi := pb, peer_uni := pu, messages := m }
      { a with streams := st, streamIds := ids } := by
  exact { h with
    rowsHeld := ⟨rs, hrs, hnd, hids, hst⟩
    peerBidi := hpb
    peerUni := hpu
    messages := hm
    localRows := hlocal
    unfilled := by unfilled_of h.unfilled
    clientRequests := hcr
    requestsOpen := hro
    localCritical := hlc
    peerBound := hbound }

theorem lookup_at (rs : Entries) (hnd : (rs.map (·.1.val)).Nodup) (k : Nat) (hk : k < rs.length) :
    lookup rs rs[k].1.val = some (row rs[k].2) := by
  have := lookup_set rs k hk rs[k].2 hnd rs[k].1.val
  have hself : rs.set k (rs[k].1, rs[k].2) = rs := by simp
  rw [hself] at this
  rw [this]; simp

/-- A held row written in place (`Rows.set`) is `putStream` of that row.
Whether it is a request row does not change. -/
theorem set_core (h : Core c s a) (rs : Entries) (hrs : Http3Rows.Holds s.rows rs)
    (hnd : (rs.map (·.1.val)).Nodup) (hids : a.streamIds = rs.map (·.1.val))
    (hst : ∀ id, a.streams id = lookup rs id) (k : Usize) (hk : k.val < rs.length)
    (v : fictionet_engine_http3.Row)
    (hkind : (kind v.kind == .request) = (kind rs[k.val].2.kind == .request))
    (hopen : kind v.kind = .request → v.receiving_open = true)
    (hloc : Http3Engine.localStreamId c rs[k.val].1.val = true →
      kind v.kind = .control ∨ kind v.kind = .encoder ∨ kind v.kind = .decoder) :
    ∃ r', fictionet_engine_http3.rows.Rows.set fictionet_engine_http3.Row.Insts.CoreMarkerCopy s.rows k v = ok r' ∧
      Core c { s with rows := r' } (Http3Engine.putStream a rs[k.val].1.val (row v)) := by
  obtain ⟨r', hr', hh⟩ := Http3Rows.set_spec _ s.rows rs hrs k hk v
  refine ⟨r', hr', ?_⟩
  have hw : rs[k.val].1.val ∈ a.streamIds := by
    rw [hids, List.mem_map]; exact ⟨rs[k.val], List.getElem_mem hk, rfl⟩
  have hold : a.streams rs[k.val].1.val = some (row rs[k.val].2) := by
    have := lookup_set rs k.val hk rs[k.val].2 hnd rs[k.val].1.val
    have hself : rs.set k.val (rs[k.val].1, rs[k.val].2) = rs := by simp
    rw [hself] at this
    rw [hst, this]; simp
  have hput : Http3Engine.putStream a rs[k.val].1.val (row v) =
      { a with
        streams := fun x => if x = rs[k.val].1.val then some (row v) else a.streams x
        streamIds := a.streamIds } := by
    simp [Http3Engine.putStream, hw]
  rw [hput]
  have hreq : ∀ x ∈ a.streamIds, isRequest
      { a with
        streams := fun x => if x = rs[k.val].1.val then some (row v) else a.streams x
        streamIds := a.streamIds } x = isRequest a x := by
    intro x _
    by_cases hx : x = rs[k.val].1.val
    · subst hx; simp [isRequest, hold, row, hkind]
    · simp [isRequest, hx]
  exact core_rows h r' s.peer_bidi s.peer_uni s.messages _ _ (rs.set k.val (rs[k.val].1, v)) hh
    (by rw [ids_set rs k.val v hk]; exact hnd) (by rw [ids_set rs k.val v hk]; exact hids)
    (fun id => by
      rw [lookup_set rs k.val hk v hnd id]
      by_cases hx : id = rs[k.val].1.val
      · simp [hx]
      · simp [hx, hst])
    h.peerBidi h.peerUni (by rw [h.messages]; exact (count_congr _ hreq).symm) h.localRows
    (fun id r hs hk' => by
      by_cases hx : id = rs[k.val].1.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        have : kind rs[k.val].2.kind = .request := by
          have := hkind; simp only [row] at hk'; rw [hk'] at this; simpa using this.symm
        exact h.clientRequests _ _ hold (by simp [row, this])
      · simp only [hx, ↓reduceIte] at hs; exact h.clientRequests id r hs hk')
    (fun id r hs hk' => by
      by_cases hx : id = rs[k.val].1.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        have : kind rs[k.val].2.kind = .request := by
          have := hkind; simp only [row] at hk'; rw [hk'] at this; simpa using this.symm
        obtain ⟨_, hb, hl⟩ := h.requestsOpen _ _ hold (by simp [row, this])
        subst hx
        exact ⟨hopen (by simpa [row] using hk'), hb, hl⟩
      · simp only [hx, ↓reduceIte] at hs; exact h.requestsOpen id r hs hk')
    (fun id r hs hl => by
      by_cases hx : id = rs[k.val].1.val
      · simp only [hx, ↓reduceIte, Option.some.injEq] at hs
        subst hs; subst hx
        simpa [row] using hloc hl
      · simp only [hx, ↓reduceIte] at hs; exact h.localCritical id r hs hl)
    h.peerBound

end Http3EngineRefines
