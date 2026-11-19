module
public import QuicStreamsMemory
@[expose] public section

namespace QuicStreamSpec

open scoped Classical
noncomputable section

/-- RFC 9000 sections 2.1 and 3.4: row counts depend only on the table. -/
theorem liveRows_congr {m n : Machine} (same : n.streams = m.streams) (k : Nat) :
    LiveRows n k = LiveRows m k := by simp only [LiveRows, same]

/-- RFC 9000 sections 2.1 and 3.4: replacing a live row keeps its count. -/
theorem liveRows_replace {m : Machine} {id : Nat}
    (member : (m.streams id).isSome) (t : Stream) (k : Nat) :
    LiveRows (replace m id t) k = LiveRows m k := by
  have sets : (Finset.range bound).filter (fun i => i % 4 = k ∧ ((replace m id t).streams i).isSome) =
      (Finset.range bound).filter (fun i => i % 4 = k ∧ (m.streams i).isSome) := by
    apply Finset.filter_congr
    intro i _
    by_cases same : i = id
    · subst i; simp [replace, member]
    · simp [replace, Function.update_of_ne same]
  exact congrArg Finset.card sets

/-- RFC 9000 sections 2.1 and 3.4: deleting a row cannot increase any count. -/
theorem liveRows_delete (m : Machine) (id k : Nat) (totals : (Stream → Nat) → Nat) :
    LiveRows { m with
      streams := Function.update m.streams id none
      retiredTotal := totals } k ≤ LiveRows m k := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  by_cases same : i = id
  · subst i; simp at hi
  · simpa only [Function.update_of_ne same] using hi

/-- RFC 9000 sections 2.1 and 3.2: opening a type changes no other type's rows. -/
theorem liveRows_openThrough_other (m : Machine) (id k : Nat) (other : k ≠ id % 4) :
    LiveRows (openThrough m id) k = LiveRows m k := by
  have sets : (Finset.range bound).filter (fun i => i % 4 = k ∧ ((openThrough m id).streams i).isSome) =
      (Finset.range bound).filter (fun i => i % 4 = k ∧ (m.streams i).isSome) := by
    apply Finset.filter_congr
    intro i _
    by_cases kind : i % 4 = k
    · cases old : m.streams i with
      | some s => simp [openThrough, old]
      | none => simp [openThrough, old, kind, other]
    · simp [kind]
  exact congrArg Finset.card sets

/-- RFC 9000 sections 2.1 and 3.2: implicit opening uses at most one row per
new name, including all preceding names of the same type. -/
theorem liveRows_openThrough_le (m : Machine) (id : Nat) :
    LiveRows (openThrough m id) (id % 4) ≤ LiveRows m (id % 4) +
      (id / 4 + 1 - m.nextNames (id % 4)) := by
  let old := (Finset.range bound).filter
    (fun i => i % 4 = id % 4 ∧ (m.streams i).isSome)
  let added := (Finset.Ico (m.nextNames (id % 4)) (id / 4 + 1)).image
    (fun n => 4 * n + id % 4)
  have sub : (Finset.range bound).filter
      (fun i => i % 4 = id % 4 ∧ ((openThrough m id).streams i).isSome) ⊆ old ∪ added := by
    intro i hi
    obtain ⟨_, kind, present⟩ := Finset.mem_filter.mp hi
    cases member : m.streams i with
    | some s => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp hi).1, kind, by simp [member]⟩)
    | none =>
      simp only [openThrough, member] at present
      split at present
      · rename_i fresh
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨i / 4, Finset.mem_Ico.mpr ⟨fresh.2.1, by omega⟩, ?_⟩
        omega
      · simp at present
  calc
    LiveRows (openThrough m id) (id % 4) ≤ (old ∪ added).card := Finset.card_le_card sub
    _ ≤ old.card + added.card := Finset.card_union_le _ _
    _ ≤ LiveRows m (id % 4) + (id / 4 + 1 - m.nextNames (id % 4)) := by
      have count := Finset.card_image_le (s := Finset.Ico (m.nextNames (id % 4)) (id / 4 + 1))
        (f := fun n => 4 * n + id % 4)
      rw [Nat.card_Ico] at count
      exact Nat.add_le_add_left count _

/-- RFC 9000 sections 2.1 and 4.6: reservation depends only on rows and
cumulative name counters, with this endpoint's configuration. -/
theorem rows_reserved_same {m n : Machine} (r : RowsReserved m)
    (server : n.server = m.server) (parameters : n.localParameters = m.localParameters)
    (next : n.nextNames = m.nextNames) (limit : n.nameLimit = m.nameLimit)
    (rows : ∀ k, LiveRows n k = LiveRows m k) : RowsReserved n := by
  intro k small peer
  have old := r k small (by simpa only [Local, server] using peer)
  simpa only [rows, Reserved, next, limit, parameters] using old

/-- RFC 9000 sections 2.1 and 4.6: updating an existing row keeps reservation. -/
theorem rows_reserved_replace {m : Machine} {id : Nat} {s : Stream}
    (r : RowsReserved m) (member : m.streams id = some s) (t : Stream) :
    RowsReserved (replace m id t) :=
  rows_reserved_same r rfl rfl rfl rfl (liveRows_replace (by simp [member]) t)

/-- RFC 9000 sections 2.1, 3.2 and 4.6: opening names spends their reserved rows. -/
theorem rows_reserved_openThrough {m : Machine} {id : Nat} (r : RowsReserved m)
    (credit : id / 4 < m.nameLimit (id % 4)) : RowsReserved (openThrough m id) := by
  intro k small peer
  have old := r k small peer
  by_cases same : k = id % 4
  · subst k
    have rows := liveRows_openThrough_le m id
    change LiveRows m (id % 4) + (m.nameLimit (id % 4) - m.nextNames (id % 4)) ≤ _ at old
    have remaining : Reserved (openThrough m id) (id % 4) =
        m.nameLimit (id % 4) - max (m.nextNames (id % 4)) (id / 4 + 1) := by
      simp [Reserved, openThrough, Admission.advance]
    rw [remaining]
    change LiveRows (openThrough m id) (id % 4) +
      (m.nameLimit (id % 4) - max (m.nextNames (id % 4)) (id / 4 + 1)) ≤ m.localParameters.liveCapacity _
    omega
  · rw [liveRows_openThrough_other m id k same]
    simpa only [Reserved, openThrough, ite_eq_right same] using old

/-- RFC 9000 sections 2.1 and 4.6: successful preparation respects reservation. -/
theorem prepare_rows_reserved {m p : Machine} {id : Nat} {sending : Bool}
    {s : Stream} {events : List Effect} (r : RowsReserved m)
    (prepared : prepare m id sending = .ok (p, s, events)) : RowsReserved p := by
  unfold prepare at prepared
  split at prepared
  · cases prepared
  · split at prepared
    · cases prepared
    · cases member : m.streams id with
      | some s =>
        simp only [member, Except.ok.injEq, Prod.mk.injEq] at prepared
        obtain ⟨rfl, _, _⟩ := prepared
        exact r
      | none =>
        simp only [member] at prepared
        split_ifs at prepared with own excessive
        simp only [Except.ok.injEq, Prod.mk.injEq] at prepared
        obtain ⟨rfl, _, _⟩ := prepared
        exact rows_reserved_openThrough r (by omega)

/-- RFC 9000 sections 4.1 and 4.6: committing data updates a row already reserved. -/
theorem commit_rows_reserved {m p : Machine} {id : Nat} {s : Stream}
    {events out : List Effect} {result : Except Error Stream}
    (r : RowsReserved p) (member : p.streams id = some s)
    (h : commit p id events result = .ok (m, out)) : RowsReserved m := by
  cases result with
  | error e => simp [commit] at h
  | ok t =>
    simp only [commit] at h
    split_ifs at h
    cases h
    exact rows_reserved_replace r member t

/-- RFC 9000 sections 2.1 and 4.6: receiving a frame preserves reserved rows. -/
theorem receiveFrame_rows_reserved {m n : Machine} {c : Choice} {f : Frame}
    {out : List Effect} (b : Bounded m) (r : RowsReserved m)
    (h : receiveFrame c m f = .ok (n, out)) : RowsReserved n := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact r
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      exact commit_rows_reserved (prepare_rows_reserved r prepared)
        (prepare_bounded b retired prepared).2.1 h
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact r
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split_ifs at h with ignored
    · cases h; exact r
    · split at h
      · cases h
      · rename_i p s events prepared
        exact commit_rows_reserved (prepare_rows_reserved r prepared)
          (prepare_bounded b retired prepared).2.1 h
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact r
    simp only [receiveFrame, ite_eq_right retired] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      have pr := prepare_rows_reserved r prepared
      have member := (prepare_bounded b retired prepared).2.1
      split_ifs at h <;> cases h <;> exact rows_reserved_replace pr member _
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact r
    simp only [receiveFrame, ite_eq_right retired] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      cases h
      exact rows_reserved_replace (prepare_rows_reserved r prepared)
        (prepare_bounded b retired prepared).2.1 _
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact r
    simp only [receiveFrame, ite_eq_right retired] at h
    split_ifs at h with large ignored
    · cases h; exact r
    · split at h
      · cases h
      · rename_i p s events prepared
        cases h
        exact prepare_rows_reserved r prepared
  | maxData maximum =>
    simp only [receiveFrame] at h
    split_ifs at h
    cases h
    exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h
    cases h
    intro k small peer
    change Local m k = false at peer
    have old := r k small peer
    have limits : raiseOwnLimit m dir maximum k = m.nameLimit k := by
      unfold raiseOwnLimit
      rw [ite_eq_right]
      rintro ⟨_, own⟩
      change ((k % 2 == 1) == m.server) = false at peer
      rw [own] at peer
      cases peer
    change LiveRows m k + (raiseOwnLimit m dir maximum k - m.nextNames k) ≤ _
    rw [limits]
    exact old
  | dataBlocked maximum => simp only [receiveFrame] at h; split_ifs at h; cases h; exact r
  | streamsBlocked dir maximum => simp only [receiveFrame] at h; split_ifs at h; cases h; exact r

/-- RFC 9000 sections 4.6 and 19: input errors and ignored frames keep reservations. -/
theorem input_rows_reserved (c : Choice) {m : Machine} (f : Frame)
    (b : Bounded m) (r : RowsReserved m) : RowsReserved (input c m f).1 := by
  unfold input
  split
  · exact r
  · split
    · rename_i result ok
      exact receiveFrame_rows_reserved b r
        (show receiveFrame c m f = .ok (result.1, result.2) from ok)
    · split_ifs
      · exact r
      · exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)

/-- RFC 9000 sections 4.6 and 13.3: acknowledgement never changes the row count. -/
theorem acknowledge_rows_reserved {m : Machine} (r : RowsReserved m) (f : Frame) :
    RowsReserved (acknowledge m f) := by
  unfold acknowledge
  split
  · exact r
  · cases f with
    | stream id offset bytes fin =>
      simp only
      split
      · exact rows_reserved_replace r ‹_› _
      · exact r
    | resetStream id error size =>
      simp only
      split
      · split
        · exact rows_reserved_replace r ‹_› _
        · exact r
      · exact r
    | stopSending id error =>
      simp only
      split
      · split
        · exact rows_reserved_replace r ‹_› _
        · exact r
      · exact r
    | maxStreamData id maximum =>
      simp only
      split
      · exact rows_reserved_replace r ‹_› _
      · exact r
    | maxData => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
    | maxStreams => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
    | _ => exact r

/-- RFC 9000 sections 4.6 and 13.3: loss reports never change the row count. -/
theorem lose_rows_reserved {m : Machine} (r : RowsReserved m) (f : Frame) :
    RowsReserved (lose m f).1 := by
  unfold lose
  split
  · exact r
  · cases f with
    | stream id offset bytes fin =>
      simp only
      split
      · rename_i s member
        split <;> exact rows_reserved_replace r member _
      · exact r
    | _ => exact r

/-- RFC 9000 sections 4.6 and 18.2: initial credit fits the configured row capacity. -/
theorem initial_rows_reserved {m : Machine} (h : Initial m) : RowsReserved m := by
  obtain ⟨server, lp, pp, period, window, cw, sl, lpv, _, _, _, rfl⟩ := h
  intro k small peer
  have zero : LiveRows (init server lp pp period window cw sl) k = 0 := by
    simp [LiveRows, init]
  have peerKind : ((k % 2 == 1) == server) = false := peer
  rw [zero]
  simp only [Nat.zero_add, Reserved, init, Nat.sub_zero, initialNameLimit,
    peerKind, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt small]
  have live := lpv.live k small
  by_cases kind : k < 2
  · simpa [kind, show ¬ k ≥ 2 by omega] using live
  · simpa [kind, show k ≥ 2 by omega] using live

/-- RFC 9000 sections 2.1, 3.4 and 4.6: each transition keeps row reservations. -/
theorem step_rows_reserved {m n : Machine} {a : Action} {e : List Effect}
    (b : Bounded m) (r : RowsReserved m) (h : MachineStep m a e n) : RowsReserved n := by
  cases h with
  | receive => exact input_rows_reserved _ _ b r
  | stream _ member => exact rows_reserved_replace r member _
  | «open» live kind credit name =>
    rename_i k dir streamId
    have kindSmall : k < 4 := by rw [kind]; split <;> split <;> omega
    have mod : streamId % 4 = k := by rw [name]; omega
    have div : streamId / 4 = m.nextNames k := by rw [name]; omega
    have opened := rows_reserved_openThrough r (id := streamId) (by rw [mod, div]; exact credit.1)
    exact rows_reserved_same opened rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | blocked => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | cancelOpen => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | notifyWriteBlocked _ member => exact rows_reserved_replace r member _
  | accept => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | maxData => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | maxStreams live kind range accepted room =>
    intro j small peer
    have old := r j small peer
    simp only [Reserved] at old ⊢
    split
    · rename_i same
      subst j
      change LiveRows m _ + (max (m.nameLimit _) _ - m.nextNames _) ≤ _
      omega
    · exact old
  | dataBlocked => exact r
  | streamsBlocked => exact r
  | retire _ member =>
    intro k small peer
    exact le_trans (Nat.add_le_add_right (liveRows_delete m _ k _) _)
      (r k small peer)
  | closed => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)
  | acknowledge => exact acknowledge_rows_reserved r _
  | lost => exact lose_rows_reserved r _
  | tick => exact rows_reserved_same r rfl rfl rfl rfl (fun k => liveRows_congr rfl k)

/-- RFC 9000 section 4.6: every reachable state reserves rows for advertised credit. -/
theorem rows_reserved_reachable {m : Machine} (r : Reachable m) : RowsReserved m := by
  induction r with
  | start h => exact initial_rows_reserved h
  | step r h ih => exact step_rows_reserved (reachable_bounded r) ih h

/-- RFC 9000 sections 2.1 and 4.6: opening a peer name within credit fits the row capacity. -/
theorem peer_open_in_credit_has_row {m : Machine} {id : Nat} (r : Reachable m)
    (peer : Local m id = false) (_small : id < bound)
    (credit : id / 4 < m.nameLimit (id % 4))
    (_fresh : m.nextNames (id % 4) ≤ id / 4) :
    LiveRows (openThrough m id) (id % 4) ≤ m.localParameters.liveCapacity (id % 4) := by
  have peerKind : Local (openThrough m id) (id % 4) = false := by
    simpa only [Local, openThrough, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using peer
  have reserved := rows_reserved_openThrough (rows_reserved_reachable r) credit
    (id % 4) (by omega) peerKind
  exact (Nat.le_add_right _ _).trans reserved

/-- RFC 9000 section 4.5: a valid STREAM on a retired name is ignored. -/
theorem retired_stream_ignored (c : Choice) (m : Machine) (id offset : Nat)
    (bytes : List UInt8) (fin : Bool) (retired : RetiredName m id false)
    (range : offset + bytes.length < bound) :
    receiveFrame c m (.stream id offset bytes fin) = .ok (m, []) := by
  simp [receiveFrame, retired, Nat.not_le.mpr range]

/-- RFC 9000 sections 4.5 and 19.4: a valid RESET_STREAM on a retired name is ignored. -/
theorem retired_resetStream_ignored (c : Choice) (m : Machine) (id error size : Nat)
    (retired : RetiredName m id false) (code : error < bound) (range : size < bound) :
    receiveFrame c m (.resetStream id error size) = .ok (m, []) := by
  simp [receiveFrame, retired, Nat.not_le.mpr code, Nat.not_le.mpr range]

/-- RFC 9000 sections 4.5 and 19.5: a valid STOP_SENDING on a retired name is ignored. -/
theorem retired_stopSending_ignored (c : Choice) (m : Machine) (id error : Nat)
    (retired : RetiredName m id true) (code : error < bound) :
    receiveFrame c m (.stopSending id error) = .ok (m, []) := by
  simp [receiveFrame, retired, Nat.not_le.mpr code]

/-- RFC 9000 sections 4.5 and 19.10: valid MAX_STREAM_DATA on a retired name is ignored. -/
theorem retired_maxStreamData_ignored (c : Choice) (m : Machine) (id maximum : Nat)
    (retired : RetiredName m id true) (range : maximum < bound) :
    receiveFrame c m (.maxStreamData id maximum) = .ok (m, []) := by
  simp [receiveFrame, retired, Nat.not_le.mpr range]

/-- RFC 9000 sections 4.5 and 19.13: valid STREAM_DATA_BLOCKED on a retired name is ignored. -/
theorem retired_streamDataBlocked_ignored (c : Choice) (m : Machine) (id maximum : Nat)
    (retired : RetiredName m id false) (range : maximum < bound) :
    receiveFrame c m (.streamDataBlocked id maximum) = .ok (m, []) := by
  simp [receiveFrame, retired, Nat.not_le.mpr range]

/-- RFC 9000 sections 4.1 and 4.5: retirement preserves every connection total. -/
theorem retire_keeps_totals {m t : Machine} {name : Nat} {e : List Effect}
    (reachable : Reachable m) (step : MachineStep m (.retire name) e t) :
    ∀ f, total t f = total m f := by
  cases step with
  | stream _ _ step => cases step
  | retire _ member =>
    exact total_retire ((reachable_bounded reachable).names.keyed _ _ member).2.1 member

/-- RFC 9000 sections 4.1 and 4.5: retirement preserves received offsets. -/
theorem retire_keeps_received {m t : Machine} {name : Nat} {e : List Effect}
    (reachable : Reachable m) (step : MachineStep m (.retire name) e t) :
    received t = received m := retire_keeps_totals reachable step _

/-- RFC 9000 sections 4.1 and 4.5: retirement preserves emitted offsets. -/
theorem retire_keeps_emitted {m t : Machine} {name : Nat} {e : List Effect}
    (reachable : Reachable m) (step : MachineStep m (.retire name) e t) :
    emitted t = emitted m := retire_keeps_totals reachable step _

/-- RFC 9000 sections 4.1 and 4.5: retirement preserves connection credit spent. -/
theorem retire_keeps_claimed {m t : Machine} {name : Nat} {e : List Effect}
    (reachable : Reachable m) (step : MachineStep m (.retire name) e t) :
    claimed t = claimed m := retire_keeps_totals reachable step _

#print axioms rows_reserved_reachable
#print axioms peer_open_in_credit_has_row
#print axioms retired_stream_ignored
#print axioms retired_resetStream_ignored
#print axioms retired_stopSending_ignored
#print axioms retired_maxStreamData_ignored
#print axioms retired_streamDataBlocked_ignored
#print axioms retire_keeps_totals

end
end QuicStreamSpec
