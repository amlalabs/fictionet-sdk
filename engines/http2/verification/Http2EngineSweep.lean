import Http2EngineTable

/-! # The translated sweep is the spec's `sweep`

`Http2::sweep` (engines/http2/src) against `Interface.sweep`
(`Http2EngineSpec.lean`): from any state the relation holds in, the
translated sweep returns, and the relation holds between its result and the
spec's sweep of the spec state. Every accepted step of the engine ends with
it, as every accepted spec step does (`advance`).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineTable
open Http2Spec Http2Spec.Interface

namespace Http2EngineSweep

/-- RFC 9113 section 5.1.1 (`Local`), on the translated role. -/
def localId (r : fictionet_engine_http2.Role) (id : U32) : Bool :=
  match r with
  | .Client => decide (id.val % 2 = 1)
  | .Server => !decide (id.val % 2 = 1)

/-- RFC 9113 section 5.4.2: the reset, if any, is more than a round trip
old. -/
def quiet (x : Conn B) (st : RecordOf) : Bool :=
  match st.reset_at with
  | none => true
  | some sent => decide (sent.val < x.now.val ∧ x.rtt.val < x.now.val - sent.val)

/-- What the translated `retirable` computes for a record. -/
def retirableRow (x : Conn B) (id : U32) (st : RecordOf) : Bool :=
  let high := if localId x.role id then x.local_high.val else x.remote_high.val
  let closed := match st.state with
    | .Closed | .Refused => true
    | _ => false
  let idle := match st.state with
    | .Idle => true
    | _ => false
  decide (0 < id.val) && decide (id.val ≤ high) && !idle &&
    ((x.transport_closed && (x.failure.isSome || (st.failed || st.closed_delivered))) ||
      (closed && (st.peer_saw || decide (st.closed_at.val < x.settings_acked.val)) &&
        (st.failed || st.closed_delivered) && quiet x st))

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem local_id_spec (x : Conn B) (id : U32) :
    fictionet_engine_http2.Http2.local_id x id = ok (localId x.role id) := by
  unfold fictionet_engine_http2.Http2.local_id
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U32.rem_spec id (y := 2#u32) (by decide))
  have hone : (i = 1#u32) ↔ id.val % 2 = 1 := by
    constructor
    · intro h; rw [h] at hiv; simp at hiv; omega
    · intro h; apply UScalar.eq_of_val_eq; simp at hiv ⊢; omega
  simp only [hi, bind_ok]
  cases x.role <;> simp [localId, hone]

theorem reset_quiet_spec (x : Conn B) (sent : U64) :
    fictionet_engine_http2.Http2.reset_quiet x sent =
      ok (decide (sent.val < x.now.val ∧ x.rtt.val < x.now.val - sent.val)) := by
  unfold fictionet_engine_http2.Http2.reset_quiet
  by_cases h : sent < x.now
  · have hv : sent.val < x.now.val := (UScalar.lt_equiv _ _).mp h
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := x.now) (y := sent) (by omega))
    simp only [h, ↓reduceIte, hd, bind_ok, hv, true_and]
    simp [UScalar.lt_equiv, hdv]
  · have hv : ¬ sent.val < x.now.val := fun hv => h ((UScalar.lt_equiv _ _).mpr hv)
    simp [h, hv]

theorem retirable_spec (x : Conn B) (id : U32) (st : RecordOf) :
    fictionet_engine_http2.Http2.retirable x id st = ok (retirableRow x id st) := by
  unfold fictionet_engine_http2.Http2.retirable retirableRow quiet
  simp only [local_id_spec, bind_ok]
  cases hr : st.reset_at <;> cases hs : st.state <;>
    simp [fictionet_engine_http2.streams.State.idle, fictionet_engine_http2.streams.State.closed,
      reset_quiet_spec, UScalar.lt_equiv] <;>
    split <;> simp_all

/-- The translated sweep: with the wire and notice queues empty and no
field block open, it keeps exactly the records that are not retirable, in
order; otherwise it changes nothing. -/
theorem sweep_spec (x : Conn B) (hc : x.streams.count.val ≤ x.streams.rows.val.length) :
    ∃ t, fictionet_engine_http2.Http2.sweep x = ok { x with streams := t } ∧
      t.count.val ≤ t.rows.val.length ∧
      stored t = (if x.wire.len.val = 0 ∧ x.events.len.val = 0 ∧ x.block = none then
        (stored x.streams).filter (fun r => !retirableRow x r.id r.stream)
        else stored x.streams) := by
  unfold fictionet_engine_http2.Http2.sweep
  simp only [fictionet_engine_http2.ring.Ring.impl.len, bind_ok, core.option.Option.is_none]
  by_cases hidle : x.wire.len.val = 0 ∧ x.events.len.val = 0 ∧ x.block = none
  · have hw : x.wire.len = 0#usize := UScalar.eq_of_val_eq (by simp [hidle.1])
    have he : x.events.len = 0#usize := UScalar.eq_of_val_eq (by simp [hidle.2.1])
    obtain ⟨t, hrun, -, htc, hst⟩ := sweep_loop_spec x (fun r => retirableRow x r.id r.stream)
      (fun s r => retirable_spec _ _ _) _ x.streams 0#usize rfl (by simp) hc
    refine ⟨t, ?_, htc, ?_⟩
    · have hb := hidle.2.2
      rw [hb] at hrun
      simp [hw, he, hb, hrun]
    · rw [hst]
      simp [hidle]
  · refine ⟨x.streams, ?_, hc, by simp [hidle]⟩
    have hne : ¬ ((x.wire.len = 0#usize ∧ x.events.len = 0#usize) ∧ x.block.isNone = true) := by
      intro h
      apply hidle
      refine ⟨by rw [h.1.1]; rfl, by rw [h.1.2]; rfl, ?_⟩
      exact Option.isNone_iff_eq_none.mp h.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    simp only [hne, ↓reduceIte]

/-! ## The spec's sweep -/

theorem find_filter (L : List Row) (p : Row → Bool) (k : Nat)
    (hd : L.Pairwise (fun r s => r.id.val < s.id.val)) :
    (L.filter p).find? (fun r => r.id.val = k) = (L.find? (fun r => r.id.val = k)).filter p := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    have hrs := (List.pairwise_cons.mp hd)
    have ih := ih hrs.2
    by_cases hp : p r = true
    · rw [List.filter_cons_of_pos hp]
      by_cases hk : r.id.val = k
      · simp [hk, hp, Option.filter]
      · simp [hk, ih]
    · rw [List.filter_cons_of_neg hp]
      by_cases hk : r.id.val = k
      · have hnone : rs.find? (fun r => r.id.val = k) = none := by
          rw [List.find?_eq_none]
          intro s hs
          have := hrs.1 s hs
          simp; omega
        rw [ih, hnone]
        simp [hk, hp, Option.filter]
      · simp [hk, ih]

theorem find_mem (L : List Row) (r : Row) (hd : L.Pairwise (fun r s => r.id.val < s.id.val))
    (hr : r ∈ L) : L.find? (fun s => s.id.val = r.id.val) = some r := by
  induction L with
  | nil => simp at hr
  | cons s ss ih =>
    have hss := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hr with he | hm
    · subst he; simp
    · have hlt := hss.1 r hm
      have hne : ¬ s.id.val = r.id.val := by omega
      simp only [List.find?_cons, hne, decide_false]
      exact ih hss.2 hm

theorem stored_get (h : TableHolds t m) (r : Row) (hr : r ∈ stored t) :
    m[r.id.val]? = some (stream r.stream) := by
  rw [h.get, find_mem _ r h.sorted hr]
  rfl

theorem records_get {V : Type} [Inhabited V] (m : Std.ExtTreeMap Nat V compare) (k : Nat) :
    Records.get (.finite m) k = (m[k]?).getD default := by
  simp [Records.get, Std.ExtTreeMap.getD_eq_getD_getElem?]

set_option maxHeartbeats 4000000 in
/-- What the spec's `retirable` says of a stored record, through the relation:
the translated test, when the queues are empty and no field block is open,
and false otherwise. -/
theorem retirable_row (bytes : B → List UInt8) (h : Represents bytes x a) (r : Row)
    (hr : r ∈ stored x.streams) :
    retirable a r.id.val = (retirableRow x r.id r.stream &&
      (decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) && x.block.isNone)) := by
  obtain ⟨m, hm, ht⟩ := h.table
  have hget : a.engine.streams r.id.val = stream r.stream := by
    rw [hm, records_get, stored_get ht r hr]; rfl
  obtain ⟨ws, hw, haw⟩ := h.wire
  obtain ⟨es, he, hae⟩ := h.events
  obtain ⟨c, hc, hcn⟩ := h.content
  have hwire : a.wire.isEmpty = decide (x.wire.len.val = 0) := by
    rw [haw, hw.len]; cases ws <;> simp
  have hev : a.events.isEmpty = decide (x.events.len.val = 0) := by
    rw [hae, he.len]; cases es <;> simp
  have hcontent : (a.content r.id.val).isEmpty = true := by
    rw [hc, records_get, hcn]; rfl
  have hblock : a.engine.block.isNone = x.block.isNone := by
    rw [h.block]; cases x.block <;> rfl
  have hlocal : Local a.engine r.id.val = localId x.role r.id := by
    unfold Local localId
    rw [h.role]
    rcases Nat.mod_two_eq_zero_or_one r.id.val with h2 | h2 <;>
      cases x.role <;> simp [role, h2]
  unfold retirable retirableRow quiet Seen
  simp only [hget, hwire, hev, hcontent, hblock, hlocal, h.processFields, h.fragments,
    h.localHigh, h.remoteHigh, h.transportClosed, h.failure, h.settingsAcked, h.now, h.rtt,
    List.isEmpty_nil, Bool.or_true, Bool.and_true]
  have hquiet : ∀ s q n : Nat, decide (s + q < n) = decide (s < n ∧ q < n - s) :=
    fun s q n => decide_eq_decide.mpr (by omega)
  cases hs : r.stream.state <;> cases hra : r.stream.reset_at <;>
    simp [stream, state, hs, hra, RfcState, Option.isSome_map, hquiet]
  all_goals
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    tauto

/-- The translated sweep refines the spec's: from any state the relation
holds in, it returns, and its result is related to the spec's sweep. -/
theorem represents_sweep (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x', fictionet_engine_http2.Http2.sweep x = ok x' ∧ Represents bytes x' (sweep a) := by
  obtain ⟨m, hm, ht⟩ := h.table
  obtain ⟨t, hrun, htc, hst⟩ := sweep_spec x ht.count
  refine ⟨_, hrun, ?_⟩
  have hidle (r : Row) (hr : r ∈ stored x.streams) :
      retirable a r.id.val = (retirableRow x r.id r.stream &&
        (decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) && x.block.isNone)) :=
    retirable_row bytes h r hr
  have hm' : (sweep a).engine.streams = .finite (m.filterMap fun id v =>
      let next := if retirable a id then ({} : Http2Spec.Stream) else v
      if next = default then none else some next) := by
    simp only [sweep, hm, Records.change]
  obtain ⟨c, hc, hcn⟩ := h.content
  have hc' : (sweep a).content = .finite (c.filterMap fun id v =>
      let next := if retirable a id then ([] : Bytes) else v
      if next = default then none else some next) := by
    simp only [sweep, hc, Records.change]
  have hsorted : (stored t).Pairwise (fun r s => r.id.val < s.id.val) := by
    rw [hst]; split
    · exact ht.sorted.filter _
    · exact ht.sorted
  have hsub : ∀ r ∈ stored t, r ∈ stored x.streams := by
    intro r hr
    rw [hst] at hr; split at hr
    · exact (List.mem_filter.mp hr).1
    · exact hr
  have htable : TableHolds t (m.filterMap fun id v =>
      let next := if retirable a id then ({} : Http2Spec.Stream) else v
      if next = default then none else some next) := by
    refine ⟨htc, hsorted, fun r hr => ht.nondefault r (hsub r hr), fun k => ?_⟩
    rw [Std.ExtTreeMap.getElem?_filterMap', ht.get]
    cases hf : (stored x.streams).find? (fun r => r.id.val = k) with
    | none =>
      have : (stored t).find? (fun r => r.id.val = k) = none := by
        rw [hst]; split
        · rw [find_filter _ _ _ ht.sorted, hf]; rfl
        · exact hf
      simp [this]
    | some r =>
      have hrk : r.id.val = k := by simpa using List.find?_some hf
      have hrm : r ∈ stored x.streams := List.mem_of_find?_eq_some hf
      have hnd := ht.nondefault r hrm
      have hret := hidle r hrm
      rw [hrk] at hret
      subst hrk
      by_cases hi : x.wire.len.val = 0 ∧ x.events.len.val = 0 ∧ x.block = none
      · have hfind : (stored t).find? (fun s => s.id.val = r.id.val) =
            if retirableRow x r.id r.stream then none else some r := by
          rw [hst, ite_eq_left_of_eq_true _ _ (eq_true hi), find_filter _ _ _ ht.sorted, hf]
          by_cases hrr : retirableRow x r.id r.stream = true <;> simp [Option.filter, hrr]
        have hb : (decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) &&
            x.block.isNone) = true := by simp [hi.1, hi.2.1, hi.2.2]
        rw [hb, Bool.and_true] at hret
        rw [hfind, hret]
        cases retirableRow x r.id r.stream <;> simp [hnd]
      · have hfind : (stored t).find? (fun s => s.id.val = r.id.val) = some r := by
          rw [hst, ite_eq_right_of_eq_false _ _ (eq_false hi), hf]
        have hb : (decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) &&
            x.block.isNone) = false := by
          rw [Bool.eq_false_iff]
          intro hn
          apply hi
          simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hn
          exact ⟨hn.1.1, hn.1.2, hn.2⟩
        rw [hb, Bool.and_false] at hret
        rw [hfind, hret]
        simp [hnd]
  exact {
    role := h.role
    table := ⟨_, hm', htable⟩
    localHigh := h.localHigh
    remoteHigh := h.remoteHigh
    peerSettings := h.peerSettings
    localSettings := h.localSettings
    unacked := h.unacked
    waiting := h.waiting
    sendWindow := h.sendWindow
    recvWindow := h.recvWindow
    owed := h.owed
    prefaceReceived := h.prefaceReceived
    failure := h.failure
    goawaySent := h.goawaySent
    goawayReceived := h.goawayReceived
    transportClosed := h.transportClosed
    block := h.block
    settingsAcked := h.settingsAcked
    now := h.now
    rtt := h.rtt
    settingsDelay := h.settingsDelay
    firstGoawayAt := h.firstGoawayAt
    reservedLimit := h.reservedLimit
    settingsLimit := h.settingsLimit
    pings := h.pings
    pingClosed := h.pingClosed
    authorities := h.authorities
    wire := h.wire
    events := h.events
    processFields := h.processFields
    fragments := h.fragments
    content := ⟨_, hc', fun k => by rw [Std.ExtTreeMap.getElem?_filterMap', hcn]; rfl⟩
    prefaceDrained := h.prefaceDrained
    outputLimit := h.outputLimit
    blockLimit := h.blockLimit
    streamLimit := h.streamLimit
    receiveLimit := h.receiveLimit
    outputByteLimit := h.outputByteLimit
    queuedBytes := h.queuedBytes
    contentBytes := h.contentBytes
    wireRoom := h.wireRoom
    eventRoom := h.eventRoom
    bounded := Memory.bounded_sweep a h.bounded }

end Http2EngineSweep
