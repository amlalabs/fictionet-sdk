import TcpLayer.Lemmas.Settle.SettleKeeps

/-! # A settlement with other memory keeps the TCP invariant

`settleWith_step`: `Tcp::settle` and `Tcp::refit` keep `TcpTopInvPlus` for what the host is configured with after
them (`Resized`). `settle_recoverable`: the deadlines that could be met before the settlement can be met after it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart
open TcpLayerTopJoin (settleWith SettleSized tcpNameId_row)

set_option autoImplicit false

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- A fresh row on other memory is a fresh row of that memory's size. -/
theorem TcpLayerTopStart.InitialRowFacts.withMemory {places sizes : RowPlaces} {row : conn.Conn Bf Rn}
    {replacement : memory.RowMemory Bf Rn} (fresh : InitialRowFacts laws places row)
    (sized : MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes)
    (fits : sizes.receive_bytes ≤ TcpEffect.maxHalf ∧ sizes.send_bytes ≤ TcpEffect.maxHalf) :
    InitialRowFacts laws sizes (TcpEffect.withMemory row replacement) := by
  obtain rfl := MemoryHas.eq_placesOf (laws := laws) (row := TcpEffect.withMemory row replacement) sized
  have half {b : Slice U8} (le : Slice.len b ≤ TcpEffect.maxHalf) : b.length ≤ Usize.max / 2 := by
    rwa [UScalar.le_equiv, Slice.len_val, TcpEffect.maxHalf_val] at le
  exact { fresh with
    cold_mask_sound := by
      refine fresh.cold_mask_sound.imp (fun sound cold => sound ?_) (fun sound cold => sound ?_)
      · unfold TcpEffect.withMemory coldTx at *; grind
      · unfold TcpEffect.withMemory coldRx at *; grind
    recv_ring := ⟨half fits.1, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩
    send_ring := ⟨half fits.2, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩
    recv_capacity := (Slice.len_val _).symm
    send_capacity := (Slice.len_val _).symm
    early_capacity := (Slice.len_val _).symm
    sack_capacity := (Slice.len_val _).symm
    flight_wf := ⟨FlightWf.of_new _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
    sack_board := ⟨Nat.zero_le _, trivial, fun _ member => by simp [TcpLayerSackInv.boardOf, TcpEffect.withMemory] at member⟩
    early_runs := ⟨Nat.zero_le _, trivial, fun _ member => by simp [TcpLayerSackInv.boardOf, TcpEffect.withMemory] at member⟩
    receive_shift := congrArg tcpShiftFor (Slice.len_val _).symm
    empty := ⟨rfl, fresh.empty.2⟩
    no_text := rfl }

namespace TcpLayerSettle

variable {config config' : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {s : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize}

theorem SettleAdds.hostless {latest : Nat} {did : Bool} (adds : SettleAdds mem s at_ latest did es) :
    toHostLog es = [] := by
  cases adds <;> rfl

/-- Other memory in the fresh row at `at_` keeps the invariant, for the memory that the next connections of the place
have then. -/
private theorem fit_keeps {row old : conn.Conn Bf Rn} {places sizes : RowPlaces} {replacement : memory.RowMemory Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s at_ row) (fresh : InitialRowFacts laws places row)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
    (sized : MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes)
    (fits : sizes.receive_bytes ≤ TcpEffect.maxHalf ∧ sizes.send_bytes ≤ TcpEffect.maxHalf)
    (resized : Resized config config' (names (toHostLog l)) at_.val (some sizes)) :
    TcpTopInvPlus mem laws config' key cookieKey deviceMtu
      { s with rows := back (some (TcpEffect.withMemory old replacement)) } l h := by
  obtain ⟨_, -, ⟨rows, -⟩, -, -⟩ := H.witness
  obtain ⟨n, counted, inside, held⟩ := slot
  obtain ⟨_, _, held', select'⟩ := laws.rows.1 s.rows at_
  cases Library.ok_inj (select.symm.trans select')
  cases Library.ok_inj (held.symm.trans held')
  obtain ⟨count, table⟩ := laws.rows.2.1 s.rows at_ row back select (TcpEffect.withMemory row replacement)
  -- A name of the place that no OPEN gave has the new memory.
  have next {g : U64} (unnamed : g = 0#u64 ∨ s.generation.val < g.val) :
      config'.places (tcpNameId ⟨at_, g⟩) = sizes := by
    rw [resized.fresh _ fun named => ?_, tcpNameId_row, ite_eq_left rfl]
    · rfl
    · have bounds := rows.gen_mono at_ g named
      rcases unnamed with rfl | later
      · exact absurd bounds.1 (by decide)
      · omega
  have cleared : (TcpEffect.withMemory row replacement).generation = 0#u64 := fresh.unnumbered
  have here : config'.places (slotRecordId at_ (TcpEffect.withMemory row replacement)) = sizes :=
    next (.inl cleared)
  have elsewhere {i : Usize} (other : i ≠ at_) (g : U64) :
      config'.places (tcpNameId ⟨i, g⟩) = config.places (tcpNameId ⟨i, g⟩) :=
    resized.elsewhere fun same => other (UScalar.eq_of_val_eq (by rw [same, tcpNameId_row]))
  obtain ⟨m, sized', enough, none_⟩ := rows.count_ok
  cases Library.ok_inj (counted.symm.trans sized')
  refine swap_keeps _ s.prepared H
    ⟨n, count.trans counted, resized.limits ▸ enough, fun i past g =>
      (elsewhere (fun same => absurd inside (by subst same; omega)) g).trans (none_ i past g)⟩
    (fun a b ha hb => (congrArg UScalar.val (Library.ok_inj (ha.symm.trans (count.symm.trans hb)))).le)
    (fun i found read => ?_) (fun i found read => ?_)
    (fun i found ⟨m, count', below, read⟩ g ungiven => ?_) resized.limits (resized.sameFor deviceMtu)
  · have read := (table i).symm.trans read
    split at read
    · next same =>
      subst same
      cases Library.ok_inj read
      exact .inr (here ▸ fresh.withMemory sized fits)
    · next other => exact .inl ⟨read, elsewhere other _⟩
  · by_cases same : i = at_
    · subst same
      cases Library.ok_inj (read.symm.trans held)
      exact .inr ⟨fresh.state, fresh.reset, by rw [fresh.reports, conn.Reports.EMPTY_eq]⟩
    · exact .inl (by rw [table i, ite_eq_right same]; exact read)
  · have read := (table i).symm.trans read
    split at read
    · next same =>
      subst same
      cases Library.ok_inj read
      rw [next ungiven, here]
    · next other =>
      rw [elsewhere other, slotRecordId, elsewhere other]
      exact rows.ungiven_places i found ⟨m, count ▸ count', below, read⟩ g ungiven

/-- A settlement returns, and keeps the invariant and the clock. When it cleared the place, the place has the memory
that came with the call. -/
theorem settleWith_step (at_ : Usize) {sizes : Option RowPlaces} (sized : SettleSized mem memoryOf sizes)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ did s' es, settleWith mem memoryOf s at_ sizes = ok (did, s') ∧ s'.clock = s.clock ∧ (did = false → s' = s) ∧
      SettleAdds mem s at_ ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) did es ∧
      ∀ config', Resized config config' (names (toHostLog l)) at_.val (if did then sizes else none) →
        TcpTopInvPlus mem laws config' key cookieKey deviceMtu s' (l ++ es) h := by
  obtain ⟨did, mid, es, settle, clock, same, adds, kept, fresh⟩ := settle_step at_ H
  cases sizes with
  | none => exact ⟨did, mid, es, settle, clock, same, adds, fun _ step => by rw [ite_self] at step; exact step.of_none ▸ kept⟩
  | some sizes =>
    obtain ⟨replacement, brought, sized⟩ := sized
    obtain ⟨⟨_, receive, receives⟩, ⟨_, send, sends⟩, -⟩ := id sized
    simp only [settleWith, brought]
    obtain ⟨⟨answer, s'⟩, run⟩ := TcpEffect.Tcp.refit_returns receive send ⟨_, settle⟩
      fun rows => by obtain ⟨_, _, -, select⟩ := laws.rows.1 rows at_; exact ⟨_, select⟩
    cases TcpEffect.Tcp.refit_cases run with
    | long =>
      exact ⟨false, s, [], run, rfl, fun _ => rfl, .stays, fun _ step => by
        rw [List.append_nil]; exact step.of_none ▸ H⟩
    | kept refused =>
      cases Library.ok_inj (settle.symm.trans refused)
      exact ⟨false, mid, es, run, clock, same, adds, fun _ step => step.of_none ▸ kept⟩
    | empty settled select =>
      cases Library.ok_inj (settle.symm.trans settled)
      obtain ⟨_, ⟨_, -, -, read⟩, -⟩ := fresh rfl
      obtain ⟨_, _, read', select'⟩ := laws.rows.1 mid.rows at_
      cases Library.ok_inj (select.symm.trans select')
      cases Library.ok_inj (read.symm.trans read')
    | fitted settled select readReceive readSend fits =>
      cases Library.ok_inj (settle.symm.trans settled)
      obtain ⟨row, slot, fresh⟩ := fresh rfl
      refine ⟨true, _, es, run, clock, nofun, adds, fun _ step => fit_keeps kept slot fresh select sized ?_ ?_⟩
      · cases Library.ok_inj (readReceive.symm.trans receive)
        cases Library.ok_inj (readSend.symm.trans send)
        rw [receives, sends] at fits
        exact (TcpEffect.lengths_fit_effect.mp fits).mp rfl
      · rwa [toHostLog_append, adds.hostless, List.append_nil]

/-- What could still be finished before a settlement can be finished after it. -/
theorem settle_recoverable {s' : Tcp M Bf Rn Rw Ow} {h' : List LayerEv} {t : Nat}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (after : TcpTopInvPlus mem laws config' key cookieKey deviceMtu s' (l ++ es) h')
    (hostless : toHostLog es = []) (sizeQuiet : ∀ e ∈ es, e.sizeQuiet = true)
    (callQuiet : ∀ e ∈ es, e.callQuiet = true)
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu))
    (clock : s'.clock = s.clock) (late : s.clock.val ≤ t) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t →
      (tcpHostForm config'.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es) t := by
  obtain ⟨_, reads, ⟨rows, -⟩, -, -⟩ := after.witness
  have same : toHostLog (l ++ es) = toHostLog l := by rw [toHostLog_append, hostless, List.append_nil]
  exact TcpLayerTopRecoverable.recoverable_of_rel_same_host before.clock_inv after.clock_inv after.host_queue
    (sizes.symm.reads (same ▸ reads)) rows same late (clock ▸ late) after.kept.allowed.2.2.2.2.1
    (fun old => lastRulesOk_append ⟨sizes.pathLimit old.1, old.2.1, sizes.releaseCloses old.2.2⟩ sizeQuiet callQuiet) sizes

end TcpLayerSettle
