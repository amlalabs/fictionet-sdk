import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingPull
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog

/-! # The pulls after a failed lookup, with wildcards that waited for it

The report slot takes the first failed row, one pull hands it up, and so on. The
rows come in order, and the trackers, lookups, ordinary packets and events after
the last pull are the functions of them that the history names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The first entry of row `i`, then those of `rest`. -/
theorem coldWildcardHeadsGone_cons {i : Usize} {rest : List Usize} (fresh : i ∉ rest)
    (tracked : List ColdWildcardTracked) :
    coldWildcardHeadsGone rest (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) =
      coldWildcardHeadsGone (i :: rest) tracked := by
  unfold coldWildcardHeadsGone
  rw [coldWildcardAfterDrops_add]
  congr 1; funext j
  unfold coldWildcardOneGone
  by_cases h : j = i
  · subst h; simp [fresh]
  · simp [h]

theorem coldWildcardHeadsGone_nil (tracked : List ColdWildcardTracked) :
    coldWildcardHeadsGone [] tracked = tracked := by
  simpa [coldWildcardHeadsGone] using coldWildcardAfterDrops_zero tracked

private theorem occAt_other {i j : Usize} (other : j ≠ i) (tracked : List ColdWildcardTracked) :
    coldWildcardOccAt (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) j 0 =
      coldWildcardOccAt tracked j 0 := by
  rw [coldWildcardOccAt_afterDrops]; simp [coldWildcardOneGone, other]

private theorem rowsEvents_other {i : Usize} {rest : List Usize} (fresh : i ∉ rest)
    (tracked : List ColdWildcardTracked) :
    coldWildcardFailedRowsEvents (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) rest =
      coldWildcardFailedRowsEvents tracked rest := by
  induction rest with
  | nil => rfl
  | cons j rest ih =>
    obtain ⟨ne, fresh⟩ : i ≠ j ∧ i ∉ rest := by simpa using fresh
    unfold coldWildcardFailedRowsEvents at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, ih fresh]
    unfold coldWildcardFailedRowEvents
    rw [occAt_other (Ne.symm ne)]

private theorem ordinaryLeft_other {i : Usize} {rest : List Usize} (fresh : i ∉ rest)
    (tracked : List ColdWildcardTracked) (tagged : List (Usize × Udp.Host.PendingSend)) :
    coldWildcardOrdinaryLeft (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) rest tagged =
      coldWildcardOrdinaryLeft tracked rest tagged := by
  unfold coldWildcardOrdinaryLeft
  congr 1
  refine List.filter_congr fun j hj => ?_
  have ne : j ≠ i := fun h => fresh (h ▸ hj)
  rw [coldWildcardAt_eq_isSome, coldWildcardAt_eq_isSome, occAt_other ne]

section ResolvingIngressDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsDr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem refuse_row {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsDr mem))
    {s s' : UdpState} {i : Usize} {sock : Socket U P}
    (read : (uRowsDr mem).row s.rows i = ok (some sock)) (run : Udp.refuse mem s i = ok s') :
    (∃ tx', (uRowsDr mem).row s'.rows i = ok (some { sock with tx := tx', wait_v6 := .None })) ∧
    ∀ j, j ≠ i → (uRowsDr mem).row s'.rows j = (uRowsDr mem).row s.rows j := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, hRead, hMut'⟩ := rows.law.agree s.rows i
  cases (Library.ok_pair_inj (hMut'.symm.trans hMut)).1
  rw [read] at hRead; obtain rfl := (Library.ok_inj hRead).symm
  obtain ⟨tx', _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have written := rows.law.write s.rows i sock back hMut { sock with tx := tx', wait_v6 := .None }
  exact ⟨⟨tx', by simpa using written.rows i⟩, fun j hj => by simpa [hj] using written.rows j⟩

/-- The list reads the rows and nothing else. -/
theorem UdpRowsWhere.of_rows {mem : memory.Memory UM U P Rows Addr} {r r' : Rows} {n : Usize}
    {wait : WaitV6 → Prop} {found : List Usize} (list : UdpRowsWhere mem r n wait found)
    (same_ : ∀ i, (uRowsDr mem).row r i = (uRowsDr mem).row r' i) : UdpRowsWhere mem r' n wait found :=
  ⟨list.ordered, fun i => by rw [list.mem_iff i, same_ i]⟩

/-- One scan that filled the report slot: the row it names, then the rows that
still have a failed first entry. -/
private theorem scan_cons {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsDr mem))
    {s next : UdpState} {n : Usize} (count : (uRowsDr mem).count s.rows = ok n) (free : s.send_error = none)
    (run : Udp.queue_failed_v6 mem s = ok next) (filled : next.send_error ≠ none) {rest : List Usize}
    (tail : UdpRowsWhere mem next.rows n (· = .Failed) rest) :
    next.send_error_at ∉ rest ∧ UdpRowsWhere mem s.rows n (· = .Failed) (next.send_error_at :: rest) := by
  have first := queue_failed_first mem free run filled
  cases (queue_failed_resolution_readback mem s next n count run).1 with
  | unchanged => exact (filled free).elim
  | @queued i sock popped inside read failed nonempty refuse =>
    obtain ⟨⟨_, at_⟩, other⟩ := refuse_row rows read refuse
    refine ⟨fun h => ?_, tail.cons inside read nonempty failed (fun j sk below => first j sk below) at_
      (by simp) other⟩
    obtain ⟨_, sk, read', _, waits⟩ := (tail.mem_iff i).mp h
    obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans read'))
    cases waits

/-- From a filled or empty report slot to the last pull. `failed` are the rows
whose lookup had failed before the slot was filled. -/
theorem ColdWildcardResolvingRefill.drained {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64}
    {u' out : UdpState} (drain : UdpSendErrorDrain mem now u' out) :
    ∀ {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
      {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
      {lookups : ColdWildcardLookups},
      (tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos) →
      (∃ scanned, (∀ i, (uRowsDr mem).row scanned i = (uRowsDr mem).row u.rows i) ∧
        (uRowsDr mem).count scanned = ok n ∧
        Udp.queue_failed_v6 mem { u with rows := scanned, send_error := none } = ok u') →
      ColdWildcardResolvingRefill mem c₀ facts₀ n u u' l h q tagged tracked lookups →
      ∃ failed, UdpRowsWhere mem u.rows n (· = .Failed) failed ∧ ∃ q',
        ColdWildcardManyResolvingState mem c₀ facts₀ n out
          (l ++ (coldWildcardFailedRowsEvents tracked failed).ordinary)
          (h ++ (coldWildcardFailedRowsEvents tracked failed).pulls) q'
          (coldWildcardOrdinaryLeft tracked failed tagged) (coldWildcardHeadsGone failed tracked)
          (fun i => (lookups i).drained) none := by
  have rows := udpRowsOkOfLawful storage.rows
  induction drain with
  | @done u' free =>
    intro u l h q tagged tracked lookups ordered scan refill
    cases refill with
    | wildcard _ _ _ _ _ _ _ _ _ frame _ | ordinary _ _ _ _ _ _ _ _ _ _ _ _ frame _ =>
      rw [frame] at free; cases free
    | empty noneFailed frame state =>
      have same_ : (fun i => (lookups i).drained) = lookups := funext fun i => by
        cases l : lookups i with
        | failed hop => exact (state.lookupSound free i hop l).elim
        | none | resolving _ => rfl
      refine ⟨[], .empty fun i sock inside read => noneFailed i sock inside read, q, ?_⟩
      rw [same_, coldWildcardHeadsGone_nil]
      simpa [coldWildcardFailedRowsEvents, ColdWildcardEgressEvents.empty, coldWildcardOrdinaryLeft,
        udpHeadsRemoved] using state
  | @step u' mid out why _ owed once _ ih =>
    intro u l h q tagged tracked lookups ordered scan refill
    obtain ⟨_, pull⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, once⟩
    -- The next pull hands the report up and scans again.
    have next : ∀ {l₁ h₁ q₁ tagged₁ tracked₁ lookups₁ refusal},
        ColdWildcardManyResolvingState mem c₀ facts₀ n u' l₁ h₁ q₁ tagged₁ tracked₁ lookups₁ refusal →
        ∃ rest, UdpRowsWhere mem u'.rows n (· = .Failed) rest ∧ ∃ q',
          ColdWildcardManyResolvingState mem c₀ facts₀ n out
            (l₁ ++ (coldWildcardOwedReportEvents u'.send_error_at (some why) refusal).ordinary ++
              (coldWildcardFailedRowsEvents tracked₁ rest).ordinary)
            (h₁ ++ (coldWildcardOwedReportEvents u'.send_error_at (some why) refusal).pulls ++
              (coldWildcardFailedRowsEvents tracked₁ rest).pulls) q'
            (coldWildcardOrdinaryLeft tracked₁ rest tagged₁) (coldWildcardHeadsGone rest tracked₁)
            (fun i => (lookups₁ i).drained) none := by
      intro l₁ h₁ q₁ tagged₁ tracked₁ lookups₁ refusal st
      obtain ⟨rfl, atRow, l₂, h₂, q₂, _, taken, refill'⟩ := st.pull_send_error rows [] owed pull
      have scan' := (pull_ip_refusal_effect mem u' now owed atRow).symm.trans pull
      obtain ⟨_, scanned, back⟩ := Library.bind_ok_inv scan'
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj back
      obtain ⟨rest, list, q', final⟩ := ih st.body.ordered ⟨_, fun _ => rfl, st.body.count, scanned⟩ refill'
      refine ⟨rest, list, q', ?_⟩
      cases taken with
      | wildcard => simpa [coldWildcardOwedReportEvents] using final
      | ordinary => simpa [coldWildcardOwedReportEvents, pulled] using final
    cases refill with
    | empty _ frame _ => rw [frame] at owed; cases owed
    | wildcard before after occ phase hop split was first left frame state =>
      obtain ⟨rest, tail, q', final⟩ := next state
      obtain ⟨scanned, sameRows, count, scan⟩ := scan
      obtain ⟨fresh, list⟩ := scan_cons rows (s := { u with rows := scanned, send_error := none }) count rfl scan
        (by rw [owed]; simp) tail
      replace list := list.of_rows sameRows
      have slot : u'.send_error_at = occ.slot := by rw [frame]
      have why_ : why = .AddressUnreachable6 := by rw [frame] at owed; exact (Option.some.inj owed).symm
      rw [slot] at fresh list final
      subst why_ split
      have head := coldWildcardOccAt_of_mem ordered
        (List.mem_append_right before (List.mem_cons_self (a := ⟨occ, 0, phase⟩) (l := after)))
      dsimp only at head
      have trackers := coldWildcardAfterDrops_head (t := ⟨occ, 0, phase⟩) ordered rfl
      dsimp only at trackers
      have top : coldWildcardAt (before ++ ⟨occ, 0, phase⟩ :: after) occ.slot 0 = true := by
        rw [coldWildcardAt_eq_isSome, head]; rfl
      rw [← trackers, rowsEvents_other fresh, ordinaryLeft_other fresh, coldWildcardHeadsGone_cons fresh] at final
      have looks : (fun i => (lookups.set occ.slot .none i).drained) = fun i => (lookups i).drained := by
        funext i
        by_cases h : i = occ.slot
        · rw [h, ColdWildcardLookups.set_same, was]; rfl
        · rw [ColdWildcardLookups.set_other _ h]
      rw [looks] at final
      refine ⟨occ.slot :: rest, list, q', ?_⟩
      simpa [coldWildcardFailedRowsEvents, coldWildcardFailedRowEvents, head, ColdWildcardEgressEvents.append,
        coldWildcardOwedReportEvents, coldWildcardOrdinaryLeft, top] using final
    | ordinary i packet token earlier later inside first untracked split head failed other frame state =>
      obtain ⟨rest, tail, q', final⟩ := next state
      obtain ⟨scanned, sameRows, count, scan⟩ := scan
      obtain ⟨fresh, list⟩ := scan_cons rows (s := { u with rows := scanned, send_error := none }) count rfl scan
        (by rw [owed]; simp) tail
      replace list := list.of_rows sameRows
      have slot : u'.send_error_at = i := by rw [frame]
      have why_ : why = .AddressUnreachable6 := by rw [frame] at owed; exact (Option.some.inj owed).symm
      rw [slot] at fresh list final
      subst why_ split
      have none_ : coldWildcardOccAt tracked i 0 = none := by
        rw [coldWildcardAt_eq_isSome] at untracked; simpa using untracked
      have trackers : coldWildcardAfterDrops (coldWildcardOneGone i) tracked = tracked.map (·.behindHead i) :=
        coldWildcardAfterDrops_behind fun t ht hSlot => Nat.pos_of_ne_zero fun hPos => by
          rw [coldWildcardAt_iff.mpr ⟨t, ht, hSlot, hPos⟩] at untracked; cases untracked
      rw [← trackers, rowsEvents_other fresh, ordinaryLeft_other fresh, coldWildcardHeadsGone_cons fresh] at final
      have left : coldWildcardOrdinaryLeft tracked (i :: rest) (earlier ++ (i, packet) :: later) =
          coldWildcardOrdinaryLeft tracked rest (earlier ++ later) := by
        unfold coldWildcardOrdinaryLeft
        rw [List.filter_cons_of_pos (by simp [untracked]), udpHeadsRemoved_cons head]
      refine ⟨i :: rest, list, q', ?_⟩
      rw [left]
      simpa [coldWildcardFailedRowsEvents, coldWildcardFailedRowEvents, none_, ColdWildcardEgressEvents.append,
        coldWildcardOwedReportEvents, udpFailedRowsEvents, ipSendRefusalOf] using final

/-- From a state that owes a report: that report, then the failed rows. -/
theorem ColdWildcardManyResolvingState.drain_failed_lookup {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64}
    {u out : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {why : Nr}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (owed : u.send_error = some why) (drain : UdpSendErrorDrain mem now u out) :
    ∃ failed, UdpRowsWhere mem u.rows n (· = .Failed) failed ∧ ∃ q',
      ColdWildcardManyResolvingState mem c₀ facts₀ n out
        (l ++ (coldWildcardOwedReportEvents u.send_error_at (some why) refusal).ordinary ++
          (coldWildcardFailedRowsEvents tracked failed).ordinary)
        (h ++ (coldWildcardOwedReportEvents u.send_error_at (some why) refusal).pulls ++
          (coldWildcardFailedRowsEvents tracked failed).pulls) q'
        (coldWildcardOrdinaryLeft tracked failed tagged) (coldWildcardHeadsGone failed tracked)
        (fun i => (lookups i).drained) none := by
  cases drain with
  | done free => rw [free] at owed; cases owed
  | step _ once rest =>
    obtain ⟨_, pull⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, once⟩
    obtain ⟨rfl, atRow, l₂, h₂, q₂, _, taken, refill⟩ :=
      st.pull_send_error (udpRowsOkOfLawful storage.rows) [] owed pull
    have scan := (pull_ip_refusal_effect mem u now owed atRow).symm.trans pull
    obtain ⟨_, scanned, back⟩ := Library.bind_ok_inv scan
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj back
    obtain ⟨failed, list, q', final⟩ := refill.drained storage rest st.body.ordered
      ⟨_, fun _ => rfl, st.body.count, scanned⟩
    refine ⟨failed, list, q', ?_⟩
    cases taken with
    | wildcard => simpa [coldWildcardOwedReportEvents] using final
    | ordinary => simpa [coldWildcardOwedReportEvents, pulled] using final

end ResolvingIngressDrain

#print axioms ColdWildcardResolvingRefill.drained
#print axioms ColdWildcardManyResolvingState.drain_failed_lookup

end StackGlue.Poll
