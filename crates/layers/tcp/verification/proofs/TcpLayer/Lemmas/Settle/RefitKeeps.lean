import TcpLayer.Lemmas.Settle.SettleKeeps

/-! # A settlement with other memory keeps the TCP invariant

`settleWith_step`: `Tcp::settle` and `Tcp::refit` keep `TcpTopInvPlus` for what the host is configured with after
them (`Resized`). `settle_recoverable`: the deadlines that could be met before the settlement can be met after it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart
open TcpLayerTopJoin (settleWith SettleSized PlaceRests tcpNameId_row)

set_option autoImplicit false

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- A fresh row on other memory is a fresh row of that memory's size. -/
theorem TcpLayerTopStart.InitialRowFacts.withMemory {places sizes : RowPlaces} {row : conn.Conn Bf Rn}
    {replacement : memory.RowMemory Bf Rn} (fresh : InitialRowFacts laws places row)
    (sized : MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes)
    (fits : BuffersFit sizes) :
    InitialRowFacts laws sizes (TcpEffect.withMemory row replacement sizes.receive_bytes sizes.send_bytes) := by
  obtain ⟨⟨_, receive, receives⟩, ⟨_, send, sends⟩, ⟨_, early, earlies⟩, _, scoreboard, runs⟩ := sized
  cases Library.ok_inj (((bufLaw laws).as_ref _).symm.trans receive)
  cases Library.ok_inj (((bufLaw laws).as_ref _).symm.trans send)
  cases Library.ok_inj (((runsLaw laws).as_ref _).symm.trans early)
  cases Library.ok_inj (((runsLaw laws).as_ref _).symm.trans scoreboard)
  have length {α : Type} {octets : Slice α} {size : Usize} (is : Slice.len octets = size) : octets.length = size.val :=
    is ▸ (Slice.len_val _).symm
  have over : ¬ TcpEffect.Rests row := fun rests => nomatch fresh.state.symm.trans rests.2
  simp only [TcpEffect.withMemory, TcpEffect.onStorage, over, ↓reduceIte]
  exact { fresh with
    cold_mask_sound := by
      refine fresh.cold_mask_sound.imp (fun sound cold => sound ?_) (fun sound cold => sound ?_)
      · unfold coldTx at *; grind
      · unfold coldRx at *; grind
    recv_ring := ⟨⟨fits.1, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩, length receives⟩
    send_ring := ⟨⟨fits.2, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩, length sends⟩
    recv_capacity := rfl
    send_capacity := rfl
    early_capacity := length earlies
    sack_capacity := length runs
    flight_wf := ⟨FlightWf.of_new _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
    sack_board := ⟨Nat.zero_le _, trivial, fun _ member => by simp [TcpLayerSackInv.boardOf] at member⟩
    early_runs := ⟨Nat.zero_le _, trivial, fun _ member => by simp [TcpLayerSackInv.boardOf] at member⟩
    receive_shift := rfl
    empty := ⟨rfl, fresh.empty.2⟩
    no_text := rfl }

namespace TcpLayerSettle

variable {config config' : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {s : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize}

theorem SettleAdds.hostless {latest : Nat} {did : Bool} (adds : SettleAdds mem s at_ latest did es) :
    toHostLog es = [] := by
  cases adds <;> rfl

/-- A row that rests, on other memory. -/
private theorem withMemory_rests {row : conn.Conn Bf Rn} {replacement : memory.RowMemory Bf Rn} {receive send : Usize}
    (rests : TcpEffect.Rests row) : TcpEffect.withMemory row replacement receive send = rehouse row replacement := by
  simp only [TcpEffect.withMemory, TcpEffect.onStorage, rests, ↓reduceIte]

/-- Other memory in the row at `at_`, which is fresh or rests, keeps the invariant, for the memory that the next
connections of the place have then. -/
private theorem put_keeps {row old : conn.Conn Bf Rn} {sizes : RowPlaces} {replacement : memory.RowMemory Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s at_ row)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
    (ready : TcpEffect.Rests row ∨ ∃ places, InitialRowFacts laws places row)
    (sized : MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes)
    (fits : BuffersFit sizes) (resized : Resized config config' (names (toHostLog l)) at_.val (some sizes)) :
    TcpTopInvPlus mem laws config' key cookieKey deviceMtu { s with
      rows := back (some (TcpEffect.withMemory old replacement sizes.receive_bytes sizes.send_bytes)) } l h := by
  obtain ⟨_, -, ⟨rows, -⟩, -, -⟩ := H.witness
  obtain ⟨n, counted, inside, held⟩ := id slot
  obtain ⟨_, _, held', select'⟩ := laws.rows.1 s.rows at_
  cases Library.ok_inj (select.symm.trans select')
  cases Library.ok_inj (held.symm.trans held')
  set next := TcpEffect.withMemory row replacement sizes.receive_bytes sizes.send_bytes with is
  obtain ⟨count, table⟩ := laws.rows.2.1 s.rows at_ row back select next
  have there {i : Usize} {found : conn.Conn Bf Rn} (other : i ≠ at_)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some next)) i = ok (some found)) :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some found) := by
    rwa [table i, ite_eq_right other] at read
  have here {found : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some next)) at_ = ok (some found)) :
      found = next := by
    rw [table at_, ite_eq_left rfl] at read
    exact (Option.some.inj (Library.ok_inj read)).symm
  -- A name of the place that no OPEN gave has the new memory.
  have unnamed {g : U64} (ungiven : g = 0#u64 ∨ s.generation.val < g.val) :
      config'.places (tcpNameId ⟨at_, g⟩) = sizes := by
    rw [resized.fresh _ fun named => ?_, tcpNameId_row, ite_eq_left rfl]
    · rfl
    · have bounds := rows.gen_mono at_ g named
      rcases ungiven with rfl | later
      · exact absurd bounds.1 (by decide)
      · omega
  have elsewhere {i : Usize} (other : i ≠ at_) (g : U64) :
      config'.places (tcpNameId ⟨i, g⟩) = config.places (tcpNameId ⟨i, g⟩) :=
    resized.elsewhere fun same => other (UScalar.eq_of_val_eq (by rw [same, tcpNameId_row]))
  have has : placesOf laws next = sizes :=
    (MemoryHas.eq_placesOf laws (by simpa only [is, TcpEffect.withMemory, TcpEffect.onStorage_storage] using sized)).symm
  have moved : Rehoused laws row next ∧ config'.places (slotRecordId at_ next) = config.places (slotRecordId at_ next) ∨
      ClosedClean row ∧ InitialRowFacts laws (config'.places (slotRecordId at_ next)) next := by
    rcases ready with rests | ⟨_, fresh⟩
    · rw [is, withMemory_rests rests] at has ⊢
      obtain ⟨_, active, -⟩ := active_of_open rows slot (by rw [show row.state = .TimeWait from rests.2]; nofun)
      exact .inl ⟨.moved rests (has ▸ fits), resized.kept _ active.2.2.2.in_names⟩
    · refine .inr ⟨⟨fresh.state, fresh.reset, by rw [fresh.reports, conn.Reports.EMPTY_eq]⟩, ?_⟩
      rw [slotRecordId, unnamed (g := next.generation) (.inl fresh.unnumbered)]
      exact fresh.withMemory sized fits
  obtain ⟨m, sized', enough, none_⟩ := rows.count_ok
  cases Library.ok_inj (counted.symm.trans sized')
  refine swap_keeps _ s.prepared H
    ⟨n, count.trans counted, resized.limits ▸ enough, fun i past g =>
      (elsewhere (fun same => absurd inside (by subst same; omega)) g).trans (none_ i past g)⟩
    (fun a b ha hb => (congrArg UScalar.val (Library.ok_inj (ha.symm.trans (count.symm.trans hb)))).le)
    (fun i found read => ?_) (fun i found read => ?_)
    (fun i found ⟨m, count', below, read⟩ g ungiven => ?_) resized.limits (resized.sameFor deviceMtu) <;>
    by_cases same : i = at_
  · subst same
    obtain rfl := here read
    exact moved.imp (fun ⟨moved, same⟩ => ⟨row, held, moved, same⟩) And.right
  · exact .inl ⟨found, there same read, .same, elsewhere same _⟩
  · subst same
    cases Library.ok_inj (read.symm.trans held)
    exact moved.imp (fun ⟨moved, _⟩ => ⟨next, by rw [table i, ite_eq_left rfl], moved⟩) And.left
  · exact .inl ⟨found, by rw [table i, ite_eq_right same]; exact read, .same⟩
  · subst same
    obtain rfl := here read
    exact (unnamed ungiven).trans has.symm
  · rw [elsewhere same]
    exact rows.ungiven_places i found ⟨m, count ▸ count', below, there same read⟩ g ungiven

/-- A settlement returns, and keeps the invariant and the clock. When it cleared the place, or the row of the place
rests, the place has the memory that came with the call. -/
theorem settleWith_step (at_ : Usize) {sizes : Option RowPlaces} (sized : SettleSized mem memoryOf sizes)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ did s' es, settleWith mem memoryOf s at_ sizes = ok (did, s') ∧ s'.clock = s.clock ∧ (did = false → s' = s) ∧
      (SettleAdds mem s at_ ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) did es ∨
        did = true ∧ sizes.isSome ∧ PlaceRests mem s at_ ∧ es = []) ∧
      ∀ config', Resized config config' (names (toHostLog l)) at_.val (if did then sizes else none) →
        TcpTopInvPlus mem laws config' key cookieKey deviceMtu s' (l ++ es) h := by
  obtain ⟨did, mid, es, settle, clock, same, adds, kept, fresh⟩ := settle_step at_ H
  cases sizes with
  | none => exact ⟨did, mid, es, settle, clock, same, .inl adds, fun _ step => by rw [ite_self] at step; exact step.of_none ▸ kept⟩
  | some sizes =>
    obtain ⟨replacement, brought, sized⟩ := sized
    obtain ⟨⟨received, receive, receives⟩, ⟨sent, send, sends⟩, -⟩ := id sized
    simp only [settleWith, brought]
    obtain ⟨_, _, read, -⟩ := laws.rows.1 s.rows at_
    obtain ⟨⟨answer, s'⟩, run⟩ := TcpEffect.Tcp.refit_returns receive send read ⟨_, settle⟩
      fun rows => by obtain ⟨_, _, -, select⟩ := laws.rows.1 rows at_; exact ⟨_, select⟩
    have short (fits : memory.lengths_fit (Slice.len received) (Slice.len sent) = ok true) : BuffersFit sizes :=
      TcpLayerTopJoin.lengthsFit_some.mp (by rwa [receives, sends] at fits)
    cases TcpEffect.Tcp.refit_cases receive send run with
    | long =>
      exact ⟨false, s, [], run, rfl, fun _ => rfl, .inl .stays, fun _ step => by
        rw [List.append_nil]; exact step.of_none ▸ H⟩
    | kept refused =>
      cases Library.ok_inj (settle.symm.trans refused)
      exact ⟨false, mid, es, run, clock, same, .inl adds, fun _ step => step.of_none ▸ kept⟩
    | settled fits settled placed =>
      cases Library.ok_inj (settle.symm.trans settled)
      obtain ⟨row, slot, fresh⟩ := fresh rfl
      cases placed with
      | empty select =>
        obtain ⟨_, -, -, read⟩ := slot
        obtain ⟨_, _, read', select'⟩ := laws.rows.1 mid.rows at_
        cases Library.ok_inj (select.symm.trans select')
        cases Library.ok_inj (read.symm.trans read')
      | fitted select =>
        rw [receives, sends] at run
        refine ⟨true, _, es, run, clock, nofun, .inl adds, fun _ step =>
          put_keeps kept slot select (.inr ⟨_, fresh⟩) sized (short fits) ?_⟩
        rwa [toHostLog_append, adds.hostless, List.append_nil]
    | rested fits found rests placed =>
      cases placed with
      | empty select =>
        obtain ⟨_, _, read', select'⟩ := laws.rows.1 s.rows at_
        cases Library.ok_inj (select.symm.trans select')
        cases Library.ok_inj (found.symm.trans read')
      | fitted select =>
        rw [receives, sends] at run
        refine ⟨true, _, [], run, rfl, nofun, .inr ⟨rfl, rfl, ⟨_, found, rests⟩, rfl⟩, fun _ step => ?_⟩
        rw [List.append_nil]
        obtain ⟨_, -, ⟨rows, -⟩, -, -⟩ := H.witness
        exact put_keeps H (TcpLayerTopJoin.slotSome_of_read laws (rows.count_ok.imp fun _ => And.left) found) select
          (.inl rests) sized (short fits) step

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
