import Http3EngineRefines.LiveFrame
import QpackProtoRefines.Prefix

/-! # A field section begins (`sectionRequired`)

Both sides of `prepare_live` for `Event::SectionRequired` (RFC 9204
sections 2.1.2, 2.2.1 and 4.5.1.1; RFC 9114 sections 4.1 and 7.2.2): the
frame reader read the header of a HEADERS frame (or of a PUSH_PROMISE) on a
row it reads, and the QPACK reader the section's encoded Required Insert
Count. On a request row that still receives with no section begun, the
count is reconstructed against the decoder's inserts now, through the QPACK
crate's `required_insert_count` (`QpackProtoRefines.required_insert_count_spec`),
and the row keeps it (`pending = [.required ...]`). A count no encoder could
send, or a blocked stream past the local SETTINGS_QPACK_BLOCKED_STREAMS,
closes the connection with QPACK_DECOMPRESSION_FAILED. On the control
stream the frame is misplaced (H3_MISSING_SETTINGS before SETTINGS, else
H3_FRAME_UNEXPECTED), and so is a PUSH_PROMISE a server receives. Every
plan names the spec's successor, `receiveSectionRequired`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## Blocked streams (RFC 9204 section 2.1.2) -/

/-- A begun section that needs more inserts than `ins`. -/
def blockedPending (ins : Nat) : fictionet_engine_http3.Pending → Bool
  | .Empty => false
  | .Required r => decide (ins < r.required.val)
  | .Started h => decide (ins < h.required.val)

def isBlocked (ins : Nat) (p : U64 × fictionet_engine_http3.Row) : Bool := blockedPending ins p.2.pending

theorem blocked_by_spec (p : fictionet_engine_http3.Pending) (ins : U64) :
    fictionet_engine_http3.blocked_by p ins = ok (blockedPending ins.val p) := by
  cases p <;> simp [fictionet_engine_http3.blocked_by, blockedPending, u64_lt]

theorem blocked_rows_loop_spec (table : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (rs : Entries) (hr : Http3Rows.Holds table rs) (ins : U64) (count : Usize)
    (hcount : count.val = rs.length) :
    ∀ (n : Nat) (b : U64) (k : Usize), rs.length - k.val = n → k.val ≤ rs.length →
      b.val + (rs.drop k.val).countP (isBlocked ins.val) < 2 ^ 64 →
      ∃ b' : U64, fictionet_engine_http3.blocked_rows_loop table ins b k count = ok b' ∧
        b'.val = b.val + (rs.drop k.val).countP (isBlocked ins.val) := by
  intro n
  induction n with
  | zero =>
    intro b k hn hk _
    unfold fictionet_engine_http3.blocked_rows_loop
    have : ¬ k < count := fun e => by have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨b, rfl, by simp⟩
  | succ n ih =>
    intro b k hn hk hb
    unfold fictionet_engine_http3.blocked_rows_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < rs.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    simp only [hlt, ↓reduceIte, Http3Rows.get_spec _ table rs hr k hkl, bind_ok, blocked_by_spec]
    have hdrop : rs.drop k.val = rs[k.val] :: rs.drop k1.val := by
      rw [hk1v']; exact List.drop_eq_getElem_cons hkl
    rw [hdrop, List.countP_cons] at hb ⊢
    cases hbl : blockedPending ins.val rs[k.val].2.pending
    · have hib : isBlocked ins.val rs[k.val] = false := hbl
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
      simp only [hib, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hb ⊢
      exact ih b k1 (by omega) (by omega) hb
    · have hib : isBlocked ins.val rs[k.val] = true := hbl
      simp only [hib, ↓reduceIte] at hb ⊢
      obtain ⟨b1, hb1, hb1v⟩ := u64_add b 1#u64 (by simp; omega)
      simp only [↓reduceIte, hb1, bind_ok, hk1]
      obtain ⟨b', hb', hb'v⟩ := ih b1 k1 (by omega) (by omega) (by rw [hb1v]; simp; omega)
      exact ⟨b', hb', by rw [hb'v, hb1v]; simp; omega⟩

/-- `blocked_rows`: the rows whose begun section is blocked. -/
theorem blocked_rows_spec (table : fictionet_engine_http3.rows.Rows fictionet_engine_http3.Row ROWS)
    (rs : Entries) (hr : Http3Rows.Holds table rs) (ins : U64) (hsmall : rs.length < 2 ^ 64 - 1) :
    ∃ b : U64, fictionet_engine_http3.blocked_rows table ins = ok b ∧
      b.val = rs.countP (isBlocked ins.val) := by
  unfold fictionet_engine_http3.blocked_rows
  rw [Http3Rows.len_spec, bind_ok]
  have hc : rs.countP (isBlocked ins.val) ≤ rs.length := List.countP_le_length
  obtain ⟨b, hb, hbv⟩ := blocked_rows_loop_spec table rs hr ins table.live hr.1.1 _ 0#u64 0#usize rfl
    (by simp) (by simp; omega)
  exact ⟨b, hb, by simpa using hbv⟩

/-- The rows of a related state are fewer than 2^63: peer rows within the
credits, and at most three local rows. -/
theorem rows_small (h : Core c s a) {rs : Entries} (hids : a.streamIds = rs.map (·.1.val)) :
    rs.length < 2 ^ 64 - 1 := by
  have hl : rs.length = a.streamIds.length := by rw [hids, List.length_map]
  have hs := length_split c a.streamIds
  have hloc := h.localRows
  unfold Http3Engine.localRowSlots at hloc
  have hb := h.peerBound
  rw [peerRowCount_eq, peerRowCount_eq] at hb
  rw [h.config.maxBidirectional, h.config.maxUnidirectional] at hb
  have h1 := h.small.maxBidirectional
  have h2 := h.small.maxUnidirectional
  omega

/-- A row's begun section blocks it exactly when the spec's `Blocked` says
so: the engine keeps no batched frame (`DependenciesPresent` holds), and
the prefix needs more inserts than the decoder has had. -/
theorem row_blocked (b : Http3Engine.Connection) (v : fictionet_engine_http3.Row) :
    (¬ Http3Engine.DependenciesPresent b (row v) ∨ ¬ Http3Engine.PrefixDependenciesPresent b (row v)) ↔
      blockedPending b.qpack.decoding.insertCount v.pending = true := by
  have hdep : Http3Engine.DependenciesPresent b (row v) := by
    intro p hp f sec hf
    cases hv : v.pending <;> simp [row, hv, requiredSection, startedSection] at hp <;> subst hp <;> cases hf
  rw [or_iff_right (not_not.mpr hdep)]
  unfold Http3Engine.PrefixDependenciesPresent
  cases hv : v.pending with
  | Empty => simp [row, hv, blockedPending]
  | Required r => simp [row, hv, blockedPending, requiredSection]
  | Started r => simp [row, hv, blockedPending, startedSection]

theorem countP_set_false {α : Type} (p : α → Bool) (l : List α) (k : Nat) (hk : k < l.length) (x : α)
    (hpk : p l[k] = false) : (l.set k x).countP p = l.countP p + (if p x then 1 else 0) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hpk
      simp [List.countP_cons, hpk]
    | succ k =>
      simp only [List.getElem_cons_succ] at hpk
      simp only [List.set_cons_succ, List.countP_cons]
      rw [ih k (by simpa using hk) hpk]
      omega

/-- RFC 9204 section 2.1.2: more blocked streams than the limit, as the
spec states it with a list of distinct identities, is a count of the rows. -/
theorem exceeded_iff (rs : Entries) (hnd : (rs.map (·.1.val)).Nodup) (P : fictionet_engine_http3.Row → Bool)
    (m : Nat) (Q : Nat → Prop) (hQ : ∀ id, Q id ↔ ∃ v, lookup rs id = some (row v) ∧ P v = true) :
    Http3Engine.BlockedLimitExceeded m Q ↔ m < rs.countP (fun p => P p.2) := by
  unfold Http3Engine.BlockedLimitExceeded
  rw [List.countP_eq_length_filter]
  constructor
  · rintro ⟨ids, hids, hlen, hall⟩
    have hsub : ids ⊆ (rs.filter (fun p => P p.2)).map (·.1.val) := by
      intro id hid
      obtain ⟨v, hl, hv⟩ := (hQ id).mp (hall id hid)
      unfold lookup at hl
      cases hf : rs.find? (fun p => p.1.val == id) with
      | none => rw [hf] at hl; cases hl
      | some q =>
        rw [hf] at hl
        simp only [Option.map_some, Option.some.injEq] at hl
        have hq := row_inj hl
        have hmem := List.mem_of_find?_eq_some hf
        have hid' := List.find?_some hf
        simp only [beq_iff_eq] at hid'
        rw [List.mem_map]
        exact ⟨q, List.mem_filter.mpr ⟨hmem, by rw [hq]; exact hv⟩, hid'⟩
    have := (List.Nodup.subperm hids hsub).length_le
    simp only [List.length_map] at this
    omega
  · intro hm
    refine ⟨(rs.filter (fun p => P p.2)).map (·.1.val), ?_, by simpa using hm, ?_⟩
    · exact ((List.filter_sublist).map _).nodup hnd
    · intro id hid
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hid
      obtain ⟨hqm, hqp⟩ := List.mem_filter.mp hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
      exact (hQ _).mpr ⟨rs[j].2, lookup_at rs hnd j hj, hqp⟩

/-! ## The translated pieces -/

open Classical in
theorem push_too_large_spec (push : Option U64) :
    fictionet_engine_http3.push_too_large push =
      ok (decide ¬ (∀ value, push.map (·.val) = some value → Http3Engine.VarInt value)) := by
  cases push with
  | none => simp [fictionet_engine_http3.push_too_large]
  | some p =>
    unfold fictionet_engine_http3.push_too_large
    by_cases hp : p ≤ fictionet_engine_http3.VARINT_MAX
    · have hv := (varint_le p).mp hp
      have : ¬ p > fictionet_engine_http3.VARINT_MAX := fun e => by
        rw [gt_iff_lt, u64_lt] at e; rw [u64_le] at hp; omega
      simp [this, hv]
    · have hv : ¬ Http3Engine.VarInt p.val := fun e => hp ((varint_le p).mpr e)
      have : p > fictionet_engine_http3.VARINT_MAX := by
        rw [gt_iff_lt, u64_lt]; rw [u64_le] at hp; omega
      simp [this, hv]

/-- The section a row keeps once its count is reconstructed. -/
def requiredRow (v : fictionet_engine_http3.Row) (enc req ins : U64) (push : Option U64) :
    fictionet_engine_http3.Row :=
  { v with pending := .Required ⟨enc, req, ins, push⟩ }

open Classical in
/-- `section_required`, on both sides: the count reconstructed through the
QPACK crate, then the blocked-stream limit, then the row keeps the count. -/
theorem section_required_to (h : Rel c s a) (closed : a.closed = false)
    {e : Http3Engine.Event} (ready : Http3Engine.InputReady c a e)
    (rs : Entries) (hrs : Http3Rows.Holds s.rows rs) (hnd : (rs.map (·.1.val)).Nodup)
    (hids : a.streamIds = rs.map (·.1.val)) (hst : ∀ id, a.streams id = lookup rs id)
    (k : Usize) (hk : k.val < rs.length) (w : U64) (hw : rs[k.val].1 = w)
    (hreq : kind rs[k.val].2.kind = .request) (hro : rs[k.val].2.receiving_open = true)
    (hab : rs[k.val].2.receiving_abandoned = false ∧ rs[k.val].2.sending = .Initial) (hpe : pendingOf rs[k.val].2.pending = [])
    (push : Option U64) (enc : U64)
    (hrecv : Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val =
      match Http3Engine.reconstructRequired (Http3Engine.settingsValues c.localSettings).table
          a.qpack.decoding.insertCount enc.val with
      | none => Http3Engine.connectionError a .decompression
      | some required =>
        if Http3Engine.BlockedLimitExceeded (Http3Engine.settingsValues c.localSettings).blocked
            (Http3Engine.Blocked (Http3Engine.putStream a w.val { row rs[k.val].2 with
              pending := [.required ⟨enc.val, required, a.qpack.decoding.insertCount, push.map (·.val)⟩] }))
        then Http3Engine.connectionError a .decompression
        else Http3Engine.putStream a w.val { row rs[k.val].2 with
          pending := [.required ⟨enc.val, required, a.qpack.decoding.insertCount, push.map (·.val)⟩] })
    (cstep : Http3Engine.CoreStep c a e
      (Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val)) :
    ∃ p, Http3.section_required s k rs[k.val].2 push enc = ok p ∧
      PreparedTo c s a e p (Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val) := by
  set v := rs[k.val].2 with hv
  have hins := insertCount_rel h.toCore
  have hcap := h.config.table
  have hcapb := h.small.tableCapacity
  obtain ⟨me, hme, hmev⟩ := UScalar.div_spec s.config.table_capacity_bytes (y := 32#u64) (by simp)
  have hmev' : me.val = Qpack.maxEntries (Http3Engine.settingsValues c.localSettings).table := by
    rw [hmev, hcap]; rfl
  obtain ⟨r, hr, hrv⟩ := QpackProtoRefines.required_insert_count_spec enc me s.insert_count
    (Http3Engine.settingsValues c.localSettings).table hmev'
    (by rw [hmev']; exact h.insertBound)
  unfold Http3.section_required
  rw [hme, bind_ok, hr, bind_ok]
  rw [← hins] at hrv
  cases r with
  | Err _ =>
    simp only at hrv ⊢
    have e : Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val =
        Http3Engine.connectionError a (error .Decompression) := by
      rw [hrecv]; simp only [Http3Engine.reconstructRequired, hrv]; rfl
    rw [e] at cstep ⊢
    exact error_to h closed ready .Decompression cstep
  | Ok req =>
    simp only at hrv ⊢
    obtain ⟨b, hb, hbv⟩ := blocked_rows_spec s.rows rs hrs s.insert_count (rows_small h.toCore hids)
    have hbl : b.val ≤ rs.length := by rw [hbv]; exact List.countP_le_length
    have hsm := rows_small h.toCore hids
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : U64, fictionet_engine_http3.one_if (req > s.insert_count) = ok i1 ∧
        i1.val = if s.insert_count.val < req.val then 1 else 0 := by
      rw [one_if_spec]
      by_cases hgt : s.insert_count.val < req.val
      · exact ⟨_, rfl, by simp [hgt, u64_lt]⟩
      · exact ⟨_, rfl, by simp [hgt, u64_lt]⟩
    obtain ⟨tot, htot, htotv⟩ := u64_add b i1 (by rw [hi1v]; split <;> omega)
    rw [hb, bind_ok, hi1, bind_ok, htot, bind_ok]
    -- the spec's successor row and its blocked count
    let v' := requiredRow v enc req s.insert_count push
    have hrow : row v' = { row v with
        pending := [.required ⟨enc.val, req.val, a.qpack.decoding.insertCount, push.map (·.val)⟩] } := by
      simp [v', requiredRow, row, requiredSection, hins]
    have hwv : rs[k.val].1.val = w.val := by rw [hw]
    have hlook : ∀ id, (Http3Engine.putStream a w.val (row v')).streams id =
        lookup (rs.set k.val (rs[k.val].1, v')) id := by
      intro id
      rw [lookup_set rs k.val hk v' hnd id]
      have hmem : w.val ∈ a.streamIds := by
        rw [hids, List.mem_map]; exact ⟨rs[k.val], List.getElem_mem hk, hwv⟩
      simp only [Http3Engine.putStream, hmem, ↓reduceIte, hwv]
      by_cases hx : id = w.val
      · simp [hx]
      · simp [hx, hst]
    have hnd' : ((rs.set k.val (rs[k.val].1, v')).map (·.1.val)).Nodup := by
      rw [ids_set rs k.val v' hk]; exact hnd
    have hcount : (rs.set k.val (rs[k.val].1, v')).countP (isBlocked s.insert_count.val) = tot.val := by
      rw [countP_set_false _ rs k.val hk _ (by simp [isBlocked, ← hv, pending_empty hpe, blockedPending])]
      rw [htotv, hbv, hi1v]
      simp [isBlocked, v', requiredRow, blockedPending]
    have hexc : Http3Engine.BlockedLimitExceeded (Http3Engine.settingsValues c.localSettings).blocked
        (Http3Engine.Blocked (Http3Engine.putStream a w.val (row v'))) ↔
        s.config.blocked_streams_max.val < tot.val := by
      rw [exceeded_iff _ hnd' (fun x => blockedPending s.insert_count.val x.pending) _ _ (fun id => by
        unfold Http3Engine.Blocked
        rw [hlook]
        constructor
        · rintro ⟨r, hr, hb⟩
          obtain ⟨x, rfl, _⟩ := lookup_some hr
          refine ⟨x, hr, ?_⟩
          have := (row_blocked _ x).mp hb
          simpa [Http3Engine.putStream, hins] using this
        · rintro ⟨x, hr, hb⟩
          refine ⟨row x, hr, (row_blocked _ x).mpr ?_⟩
          simpa [Http3Engine.putStream, hins] using hb)]
      rw [h.config.blocked]
      have : (rs.set k.val (rs[k.val].1, v')).countP (fun p => blockedPending s.insert_count.val p.2.pending) =
          tot.val := hcount
      rw [this]
    rw [hrow] at hexc
    have hrecv' : Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val =
        if s.config.blocked_streams_max.val < tot.val then Http3Engine.connectionError a (error .Decompression)
        else Http3Engine.putStream a w.val (row v') := by
      rw [hrecv]; simp only [Http3Engine.reconstructRequired, hrv]
      rw [hrow]
      by_cases hx : s.config.blocked_streams_max.val < tot.val
      · simp only [hx, ↓reduceIte, hexc.mpr hx]; rfl
      · have : ¬ Http3Engine.BlockedLimitExceeded _ _ := fun e => hx (hexc.mp e)
        simp only [hx, ↓reduceIte, this]
    by_cases hx : tot > s.config.blocked_streams_max
    · have hx' : s.config.blocked_streams_max.val < tot.val := (u64_lt _ _).mp hx
      simp only [hx, ↓reduceIte]
      simp only [hrecv', hx', ↓reduceIte] at cstep ⊢
      exact error_to h closed ready .Decompression cstep
    · have hx' : ¬ s.config.blocked_streams_max.val < tot.val := fun e => hx ((u64_lt _ _).mpr e)
      simp only [hx, ↓reduceIte]
      simp only [hrecv', hx', ↓reduceIte] at cstep ⊢
      subst hw
      have hold : a.streams rs[k.val].1.val = some (row v) := by rw [hst]; exact lookup_at rs hnd k.val hk
      obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
      refine ⟨_, rfl, some_to h closed ready cstep (Or.inl (by simp [Http3Engine.putStream, closed]))
        (charge_same h.toCore rfl rfl rfl rfl) fun _ => ?_⟩
      obtain ⟨r', hr', h1⟩ := set_core h.toCore rs hrs hnd hids hst k hk v'
        (by simp [v', requiredRow, hv]) (fun _ _ => by simpa [v', requiredRow] using hab)
        (fun hl => by rw [hloc] at hl; cases hl)
        (fun _ => ⟨by simpa [v', requiredRow] using hreq, by simpa [v', requiredRow] using hro⟩)
        (fun count hc => by
          simp only [v', requiredRow, pendingOf, requiredSection, List.cons.injEq, and_true,
            Http3Engine.Pending.required.injEq] at hc
          subst hc
          simp only [Http3Engine.reconstructRequired]
          rw [← hins]; exact hrv)
      have hv'e : v' = { v with pending := .Required ⟨enc, req, s.insert_count, push⟩ } := rfl
      rw [hv'e] at hr'
      exact ⟨{ s with rows := r' }, by simp only [Http3.commit]; rw [hr', bind_ok], rfl, h1⟩


/-- Both sides of `prepare_live` for `sectionRequired`. Every plan names
the spec's successor, `receiveSectionRequired`. -/
theorem live_section_required (h : Rel c s a) (closed : a.closed = false) (w : U64) (push : Option U64)
    (enc : U64) (ready : Http3Engine.InputReady c a (.sectionRequired w.val (push.map (·.val)) enc.val)) :
    ∃ o, Http3.prepare_live s (.SectionRequired w push enc) = ok o ∧
      Prepared c s a (.sectionRequired w.val (push.map (·.val)) enc.val) o ∧
      ∀ p, o = some p → PreparedTo c s a (.sectionRequired w.val (push.map (·.val)) enc.val) p
        (Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val) := by
  classical
  have no : (∀ a', ¬ Http3Engine.CoreStep c a (.sectionRequired w.val (push.map (·.val)) enc.val) a') →
      ∃ o, (ok none : Result (Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge))) = ok o ∧
        Prepared c s a (.sectionRequired w.val (push.map (·.val)) enc.val) o ∧
        ∀ p, o = some p → PreparedTo c s a (.sectionRequired w.val (push.map (·.val)) enc.val) p
          (Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val) :=
    fun hn => ⟨none, rfl, none_of hn (by simp) (by simp), fun _ e => by cases e⟩
  simp only [Http3.prepare_live, Http3.prepare_section_required]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    apply no; intro a' hc
    cases hc with
    | sectionRequired _ _ _ _ source _ =>
      obtain ⟨r, hr, _⟩ := source; rw [hm.1] at hr; cases hr
  | some k =>
  obtain ⟨hk, hw, hs⟩ := hm
  simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
  cases hro : rs[k.val].2.receiving_open with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionRequired _ _ _ _ source _ =>
      obtain ⟨r, hr, hf⟩ := source; rw [hs] at hr; cases hr
      simp [Http3Engine.FramedSource, row, hro] at hf
  | true =>
  simp only [↓reduceIte, has_pending_spec, bind_ok]
  by_cases hpe : pendingOf rs[k.val].2.pending = []
  swap
  · simp only [hpe, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionRequired _ _ _ _ _ rdy => exact hpe (by simpa [row] using rdy _ hs)
  simp only [hpe, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
    push_too_large_spec, bind_ok]
  by_cases hpb : ∀ value, push.map (·.val) = some value → Http3Engine.VarInt value
  swap
  · simp only [decide_eq_true hpb, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionRequired _ _ _ pb _ _ => exact hpb pb
  simp only [decide_eq_false (not_not.mpr hpb), Bool.false_eq_true, ↓reduceIte, is_control_spec, bind_ok]
  have hready : Http3Engine.SectionReady a w.val := fun r hr => by
    rw [hs] at hr; cases hr; simpa [row] using hpe
  by_cases hctl : kind rs[k.val].2.kind = .control
  · simp only [hctl, decide_true, ↓reduceIte]
    have hsrc : ∃ row, a.streams w.val = some row ∧ Http3Engine.FramedSource row :=
      ⟨_, hs, by simp [Http3Engine.FramedSource, row, hro, hctl]⟩
    have cstep := Http3Engine.CoreStep.sectionRequired (c := c) a w.val _ enc.val hpb hsrc hready
    cases hseen : rs[k.val].2.settings_seen
    · have e : Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val =
          Http3Engine.connectionError a (error .MissingSettings) := by
        cases push <;> simp [Http3Engine.receiveSectionRequired, hs, row, hro, hctl, hseen,
          Http3Engine.placementError, error]
      rw [e] at cstep ⊢
      obtain ⟨p, hp, hpre⟩ := error_to h closed ready .MissingSettings cstep
      exact ⟨some p, by simp [hp], hpre.prepared, fun q hq => by cases hq; exact hpre⟩
    · have e : Http3Engine.receiveSectionRequired c a w.val (push.map (·.val)) enc.val =
          Http3Engine.connectionError a (error .FrameUnexpected) := by
        cases push <;> simp [Http3Engine.receiveSectionRequired, hs, row, hro, hctl, hseen,
          Http3Engine.placementError, error]
      rw [e] at cstep ⊢
      obtain ⟨p, hp, hpre⟩ := error_to h closed ready .FrameUnexpected cstep
      exact ⟨some p, by simp [hp], hpre.prepared, fun q hq => by cases hq; exact hpre⟩
  simp only [hctl, decide_false, Bool.false_eq_true, ↓reduceIte, is_request_spec, bind_ok]
  by_cases hreq : kind rs[k.val].2.kind = .request
  swap
  · simp only [hreq, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionRequired _ _ _ _ source _ =>
      obtain ⟨r, hr, hf⟩ := source; rw [hs] at hr; cases hr
      obtain ⟨_, hk'⟩ := hf
      rcases hk' with e | e | ⟨p, e⟩
      · exact hctl (by simpa [row] using e)
      · exact hreq (by simpa [row] using e)
      · cases hkd : rs[k.val].2.kind <;> simp [row, hkd, kind] at e
  simp only [hreq, decide_true, ↓reduceIte]
  obtain ⟨server, hab, hsd⟩ := request_row_facts h.toCore hs hreq hro
  have hsrc : ∃ row, a.streams w.val = some row ∧ Http3Engine.FramedSource row :=
    ⟨_, hs, by simp [Http3Engine.FramedSource, row, hro, hreq]⟩
  have cstep := Http3Engine.CoreStep.sectionRequired (c := c) a w.val _ enc.val hpb hsrc hready
  unfold Http3.section_placement
  cases push with
  | some p =>
    have hrole : role s.config.role = .server := by rw [← h.config.role]; exact server
    simp only [client_spec, hrole, bind_ok]
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have e : Http3Engine.receiveSectionRequired c a w.val ((some p).map (·.val)) enc.val =
        Http3Engine.connectionError a (error .FrameUnexpected) := by
      simp [Http3Engine.receiveSectionRequired, hs, row, hro, hreq, Http3Engine.placementError, server, error]
    rw [e] at cstep ⊢
    obtain ⟨q, hq, hpre⟩ := error_to h closed ready .FrameUnexpected cstep
    exact ⟨some q, by simp [hq], hpre.prepared, fun q' hq' => by cases hq'; exact hpre⟩
  | none =>
    simp only [hab, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hrecv : Http3Engine.receiveSectionRequired c a w.val ((none : Option U64).map (·.val)) enc.val =
        match Http3Engine.reconstructRequired (Http3Engine.settingsValues c.localSettings).table
            a.qpack.decoding.insertCount enc.val with
        | none => Http3Engine.connectionError a .decompression
        | some required =>
          if Http3Engine.BlockedLimitExceeded (Http3Engine.settingsValues c.localSettings).blocked
              (Http3Engine.Blocked (Http3Engine.putStream a w.val { row rs[k.val].2 with
                pending := [.required ⟨enc.val, required, a.qpack.decoding.insertCount,
                  (none : Option U64).map (·.val)⟩] }))
          then Http3Engine.connectionError a .decompression
          else Http3Engine.putStream a w.val { row rs[k.val].2 with
            pending := [.required ⟨enc.val, required, a.qpack.decoding.insertCount,
              (none : Option U64).map (·.val)⟩] } := by
      simp only [Http3Engine.receiveSectionRequired, hs, row, hro, hreq, hab]
      simp [Http3Engine.placementError]
      rfl
    obtain ⟨p, hp, hpre⟩ := section_required_to h closed ready rs hrs hnd hids hst k hk w hw hreq hro ⟨hab, hsd⟩ hpe
      none enc hrecv cstep
    exact ⟨some p, by simp [hp], hpre.prepared, fun q hq => by cases hq; exact hpre⟩

/-- An encoded Required Insert Count that does not fit in 64 bits has an
engine input: `SectionRequired w push u64::MAX`. Under the engine's table
bound (`Small.tableCapacity`) the spec's core step and successor are the
same for both (`Interface.sectionRequired_saturate`), so
`live_section_required` at `u64::MAX` decides the larger count too. The
step 5 reader saturates the integer to `u64::MAX`. -/
theorem section_saturated (h : Core c s a) (id : Nat) (push : Option Nat) {encoded : Nat}
    (big : 2 ^ 64 ≤ encoded) (a' : Http3Engine.Connection) :
    (Http3Engine.CoreStep c a (.sectionRequired id push encoded) a' ↔
      Http3Engine.CoreStep c a (.sectionRequired id push (U64.max : Nat)) a') ∧
    Http3Engine.receiveSectionRequired c a id push encoded =
      Http3Engine.receiveSectionRequired c a id push (U64.max : Nat) := by
  have small : (Http3Engine.settingsValues c.localSettings).table < 2 ^ 62 := by
    rw [h.config.table]; exact h.small.tableCapacity
  have hm : (U64.max : Nat) = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  rw [hm]
  exact ⟨Http3Engine.Interface.sectionRequired_saturate c a a' id push small big,
    Http3Engine.Interface.receiveSectionRequired_saturate c a id push small big⟩

/-! ## The rest of the prefix (`sectionPrefix`, RFC 9204 section 4.5.1.2) -/

theorem same_push_spec (x y : Option U64) :
    fictionet_engine_http3.same_push x y = ok (decide (x.map (·.val) = y.map (·.val))) := by
  cases x with
  | none => cases y <;> simp [fictionet_engine_http3.same_push]
  | some a =>
    cases y with
    | none => simp [fictionet_engine_http3.same_push]
    | some b =>
      by_cases e : a = b
      · subst e; simp [fictionet_engine_http3.same_push]
      · have : a.val ≠ b.val := fun h => e (u64_val_inj h)
        simp [fictionet_engine_http3.same_push, e, this]

theorem prefix_ready_spec (count : fictionet_engine_http3.RequiredSection) (push : Option U64) (enc ins : U64) :
    fictionet_engine_http3.prefix_ready count push enc ins =
      ok (decide (count.push.map (·.val) = push.map (·.val) ∧ count.encoded.val = enc.val ∧
        count.required.val ≤ ins.val)) := by
  unfold fictionet_engine_http3.prefix_ready
  rw [same_push_spec, bind_ok]
  by_cases hp : count.push.map (·.val) = push.map (·.val)
  · by_cases he : count.encoded = enc
    · have hev : count.encoded.val = enc.val := by rw [he]
      simp [hp, he, u64_le]
    · have hev : count.encoded.val ≠ enc.val := fun x => he (u64_val_inj x)
      simp [hp, he, hev]
  · simp [hp]

theorem base_negative_spec (req : U64) (p : fictionet_proto_qpack.qpack.Prefix) :
    fictionet_engine_http3.base_negative req p =
      ok (decide (Http3Engine.prefixBase req.val p.sign p.delta_base.val = none)) := by
  unfold fictionet_engine_http3.base_negative
  cases hs : p.sign
  · simp [Http3Engine.prefixBase, Qpack.decodeBase]
  · by_cases hle : req.val ≤ p.delta_base.val
    · simp [Http3Engine.prefixBase, Qpack.decodeBase, hle, u64_le]
    · simp [Http3Engine.prefixBase, Qpack.decodeBase, hle, u64_le]

/-- No engine row is a push stream's, so `PushReady` holds of every one. -/
theorem push_ready_row (b : Http3Engine.Connection) (v : fictionet_engine_http3.Row) :
    Http3Engine.PushReady b (row v) := by
  intro id hk
  cases hv : v.kind <;> simp [row, kind, hv] at hk

/-- `PrefixReady` of an engine row that receives and keeps a count. -/
theorem prefix_ready_iff (h : Core c s a) {w : Nat} {v : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row v)) (hro : v.receiving_open = true)
    {count : fictionet_engine_http3.RequiredSection} (hp : v.pending = .Required count)
    (push : Option U64) (p : fictionet_proto_qpack.qpack.Prefix) :
    Http3Engine.PrefixReady a w (push.map (·.val)) (prefixOf p) ↔
      (count.push.map (·.val) = push.map (·.val) ∧ count.encoded.val = p.insert_count.val ∧
        count.required.val ≤ s.insert_count.val) := by
  rw [← insertCount_rel h]
  constructor
  · rintro ⟨r, c', hr, _, hpend, h1, h2, h3, _⟩
    rw [hs] at hr; cases hr
    simp only [row, hp, pendingOf, List.cons.injEq, Http3Engine.Pending.required.injEq, and_true] at hpend
    subst hpend
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨row v, requiredSection count, hs, by simp [row, hro], by simp [row, hp], h1, h2, h3,
      push_ready_row a v⟩

/-- The row once its prefix is read. -/
def startedRow (v : fictionet_engine_http3.Row) (count : fictionet_engine_http3.RequiredSection)
    (push : Option U64) (p : fictionet_proto_qpack.qpack.Prefix) : fictionet_engine_http3.Row :=
  { v with pending := .Started ⟨count.encoded, p.sign, p.delta_base, count.required, count.arrival, push⟩ }

/-- Both sides of `prepare_live` for `sectionPrefix`. Every plan names the
spec's successor, `receiveSectionPrefix`. -/
theorem live_section_prefix (h : Rel c s a) (closed : a.closed = false) (w : U64) (push : Option U64)
    (p : fictionet_proto_qpack.qpack.Prefix)
    (ready : Http3Engine.InputReady c a (.sectionPrefix w.val (push.map (·.val)) (prefixOf p))) :
    ∃ o, Http3.prepare_live s (.SectionPrefix w push p) = ok o ∧
      Prepared c s a (.sectionPrefix w.val (push.map (·.val)) (prefixOf p)) o ∧
      ∀ q, o = some q → PreparedTo c s a (.sectionPrefix w.val (push.map (·.val)) (prefixOf p)) q
        (Http3Engine.receiveSectionPrefix c a w.val (push.map (·.val)) (prefixOf p)) := by
  classical
  have no : (∀ a', ¬ Http3Engine.CoreStep c a (.sectionPrefix w.val (push.map (·.val)) (prefixOf p)) a') →
      ∃ o, (ok none : Result (Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge))) = ok o ∧
        Prepared c s a (.sectionPrefix w.val (push.map (·.val)) (prefixOf p)) o ∧
        ∀ q, o = some q → PreparedTo c s a (.sectionPrefix w.val (push.map (·.val)) (prefixOf p)) q
          (Http3Engine.receiveSectionPrefix c a w.val (push.map (·.val)) (prefixOf p)) :=
    fun hn => ⟨none, rfl, none_of hn (by simp) (by simp), fun _ e => by cases e⟩
  simp only [Http3.prepare_live, Http3.prepare_section_prefix, push_too_large_spec, bind_ok]
  by_cases hpb : ∀ value, push.map (·.val) = some value → Http3Engine.VarInt value
  swap
  · simp only [decide_eq_true hpb, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionPrefix _ _ _ pb _ => exact hpb pb
  simp only [decide_eq_false (not_not.mpr hpb), Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    apply no; intro a' hc
    cases hc with
    | sectionPrefix _ _ _ _ rdy =>
      obtain ⟨r, _, hr, _⟩ := rdy; rw [hm.1] at hr; cases hr
  | some k =>
  obtain ⟨hk, hw, hs⟩ := hm
  simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
  cases hro : rs[k.val].2.receiving_open with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionPrefix _ _ _ _ rdy =>
      obtain ⟨r, _, hr, ho', _⟩ := rdy; rw [hs] at hr; cases hr
      simp [row, hro] at ho'
  | true =>
  simp only [↓reduceIte]
  cases hp : rs[k.val].2.pending with
  | Empty =>
    simp only
    apply no; intro a' hc
    cases hc with
    | sectionPrefix _ _ _ _ rdy =>
      obtain ⟨r, _, hr, _, hpend, _⟩ := rdy; rw [hs] at hr; cases hr
      simp [row, hp] at hpend
  | Started _ =>
    simp only
    apply no; intro a' hc
    cases hc with
    | sectionPrefix _ _ _ _ rdy =>
      obtain ⟨r, _, hr, _, hpend, _⟩ := rdy; rw [hs] at hr; cases hr
      simp [row, hp] at hpend
  | Required count =>
  simp only [prefix_ready_spec, bind_ok]
  have hiff := prefix_ready_iff h.toCore hs hro hp push p
  by_cases hrdy : count.push.map (·.val) = push.map (·.val) ∧ count.encoded.val = p.insert_count.val ∧
      count.required.val ≤ s.insert_count.val
  swap
  · simp only [decide_eq_false hrdy, Bool.false_eq_true, ↓reduceIte]
    apply no; intro a' hc
    cases hc with
    | sectionPrefix _ _ _ _ rdy => exact hrdy (hiff.mp rdy)
  simp only [decide_eq_true hrdy, ↓reduceIte, base_negative_spec, bind_ok]
  have pr := hiff.mpr hrdy
  have cstep := Http3Engine.CoreStep.sectionPrefix (c := c) a w.val _ (prefixOf p) hpb pr
  have hvalid : Http3Engine.reconstructRequired (Http3Engine.settingsValues c.localSettings).table
      count.arrival.val count.encoded.val = some count.required.val := by
    have := held_valid h.toCore hnd hst k.val hk
    rw [hp] at this
    exact this _ rfl
  have hspec : Http3Engine.receiveSectionPrefix c a w.val (push.map (·.val)) (prefixOf p) =
      match Http3Engine.prefixBase count.required.val p.sign p.delta_base.val with
      | none => Http3Engine.connectionError a .decompression
      | some base => Http3Engine.putStream a w.val { row rs[k.val].2 with pending :=
          [.started ⟨prefixOf p, count.required.val, base, count.arrival.val, push.map (·.val)⟩] } := by
    unfold Http3Engine.receiveSectionPrefix
    simp only [hs]
    have hpend : (row rs[k.val].2).pending = [.required (requiredSection count)] := by simp [row, hp]
    simp only [hpend, pr, not_true_eq_false, ↓reduceIte, requiredSection, hvalid, ne_eq,
      not_true_eq_false]
    rfl
  cases hbase : Http3Engine.prefixBase count.required.val p.sign p.delta_base.val with
  | none =>
    simp only [hbase, decide_true, ↓reduceIte]
    rw [hspec, hbase] at cstep ⊢
    obtain ⟨q, hq, hpre⟩ := error_to h closed ready .Decompression cstep
    exact ⟨some q, by simp [hq], hpre.prepared, fun q' hq' => by cases hq'; exact hpre⟩
  | some base =>
    simp only [hbase, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hspec, hbase] at cstep ⊢
    simp only at cstep ⊢
    set v := rs[k.val].2 with hv
    let v' := startedRow v count push p
    have hrow : row v' = { row v with pending :=
        [.started ⟨prefixOf p, count.required.val, base, count.arrival.val, push.map (·.val)⟩] } := by
      simp [v', startedRow, row, startedSection, prefixOf, hbase, hrdy.2.1, hrdy.1]
    rw [← hrow] at cstep ⊢
    subst hw
    have hold : a.streams rs[k.val].1.val = some (row v) := hs
    obtain ⟨hreq, _⟩ := held_pending h.toCore hnd hst k.val hk (by simp [← hv, hp])
    obtain ⟨_, hab⟩ := request_row_facts h.toCore hs hreq hro
    obtain ⟨_, hloc, _⟩ := h.requestsOpen _ _ hold (by simpa [row] using hreq)
    obtain ⟨r', hr', h1⟩ := set_core h.toCore rs hrs hnd hids hst k hk v'
      rfl (fun _ _ => by simpa [v', startedRow] using hab)
      (fun hl => by rw [hloc] at hl; cases hl)
      (fun _ => ⟨by simpa [v', startedRow] using hreq, by simpa [v', startedRow] using hro⟩)
      (by simp [v', startedRow, pendingOf, pendingValid_started])
    have hpre := some_to (t := .SectionPrefix k v') h closed ready cstep
      (Or.inl (by simp [Http3Engine.putStream, closed])) (charge_same h.toCore rfl rfl rfl rfl)
      (fun _ => ⟨{ s with rows := r' }, by simp only [Http3.commit]; rw [hr', bind_ok], rfl, h1⟩)
    have ev : v' = { v with receiving_open := true, pending := .Started ⟨count.encoded, p.sign,
        p.delta_base, count.required, count.arrival, push⟩ } := by
      simp only [v', startedRow]; rw [← hro]
    rw [ev] at hpre ⊢
    exact ⟨_, rfl, hpre.prepared, fun q hq => by cases hq; exact hpre⟩

#print axioms live_section_required
#print axioms section_saturated
#print axioms live_section_prefix

end Http3EngineRefines
