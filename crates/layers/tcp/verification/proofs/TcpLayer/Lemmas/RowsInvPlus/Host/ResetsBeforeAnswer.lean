import LayerOnTime
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Lemmas.Flow.RowFor
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmsCookie
import TcpLayer.Lemmas.Queue.GoFirst
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushResets
import TcpLayer.Lemmas.RowsInvPlus.Host.TickFound
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Top.Answers.ResetsOnRecord
import TcpLayer.Top.Join.ArriveSteps
import TcpLayer.Top.Join.FlushedRows
import TcpLayer.Top.Join.RowsKept

/-! # The step of the host before it answers a segment that may open a connection

The clock steps, and the row that the segment is for runs its due timers. If the segment asks to open, or confirms a cookie
of a listener, the resets owed for the pair go to the queue. Each part logs its events at the time of the call. Without
room for the resets the segment is left alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusPrepare
open TcpLayerStepClock (effNow effNow_val stepped stepped_eq step_clock_eq)
open TcpLayerTopTimersProgressWrap (OwesReset)
open TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s t : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv} {found : Option Usize} {now : U64}
  {ends : conn.Ends} {ended : Bool}

/-- Resets of ABORTs in the log that are for the pair of `ends` do not fit into the queue. -/
def NoRoom (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (ends : conn.Ends) : Prop :=
  ∃ st first, owedState l = some st ∧ first ≠ [] ∧ first.Sublist st.aborts ∧ (∀ a ∈ first, a.2.pair = endsToPair ends) ∧
    ((owedLaw laws).view s.owed).length < st.replies.length + first.length

/-- The host before the answer to a segment for the row `found`, which `asks` to open or may confirm a cookie. It is ready
for it once the resets are in the queue. -/
structure BeforeAnswer (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s t : Tcp M Bf Rn Rw Ow)
    (l es : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (network : fictionet_proto_tcp.segment.Network)
    (source destination : U16) (ends : conn.Ends) (found : Option Usize) (bytes : Slice U8) (asks ready : Bool) : Prop where
  rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t (l ++ es) h
  at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es
  fine : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
  owes : ready = false ∨ 0 < t.owed_len.val → 0 < s.owed_len.val ∨ OwesReset mem s (effNow s now)
  clock : t.clock = effNow s now
  noRoom : ready = false → NoRoom laws t (l ++ es) ends
  record : (∃ l₁, toHostLog l₁ = toHostLog l ∧
      FoundMayEnd mem laws config key cookieKey deviceMtu { s with clock := effNow s now } l₁ found) ∨
    (ready = false → NoRoom laws s l ends) ∧ (toHostLog (l ++ es) = toHostLog l ∨
      (ready = false → asks = true) ∧ FoundLives mem s t found (effNow s now))
  /-- A segment that does not ask to open waits for the resets only at a listener. -/
  listens : ready = false → asks = true ∨ ∃ i row, SlotSome mem t i row ∧
    TcpLayerTopHandshakeSpecs.ListenerTakes mem t row network source destination
  /-- A second tick at the same time gives up no keep-alive of the pair. -/
  once : ∀ {i row}, SlotSome mem t i row → row.ends = ends → TcpEffect.KeepAliveEligible row.state →
    ¬ TcpLayerTopTimersTickReset.GivesUp row (effNow s now)
  /-- No row owes a reset for the pair when the segment opens a connection. -/
  gone : ready = true → (asks = true ∨ ∃ i row, SlotSome mem t i row ∧
      TcpLayerTopHandshakeSpecs.ListenerTakes mem t row network source destination ∧
      cookie.Tcp.confirms_cookie mem t (some i) ends bytes (effNow s now) = ok true) →
    ∀ {i row}, SlotSome mem t i row → TcpEffect.resetEnds row.reset ≠ some ends
  /-- A second tick at the same time changes no connection that the segment is for. -/
  fixed : ∀ {i row}, SlotSome mem t i row → TcpLayerTopHandshakeSpecs.MatchesPeerConn row network source destination →
    TickFixed mem row (effNow s now)
  /-- What is owed for the pair is marked when the segment opens a connection. -/
  marks : ready = true → (asks = true ∨ ∃ i row, SlotSome mem t i row ∧
      TcpLayerTopHandshakeSpecs.ListenerTakes mem t row network source destination ∧
      cookie.Tcp.confirms_cookie mem t (some i) ends bytes (effNow s now) = ok true) →
    ∀ {i row}, Tcp.find_for mem t network source destination = ok (some i) → SlotSome mem t i row →
      row.state = .Listen ∨ row.state = .TimeWait → GoFirst mem t ends t.owed_len.val
  retired : RetiresWaits mem s t es

private theorem owes_of_step {count at_ : Usize} {time : Nat} {e : CallsEv Msg}
    (laws : TcpStorageLaws mem) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (there : e ∈ resetsFirstSteps mem s at_ ends time) : ∃ i row, SlotSome mem s i row ∧ row.reset ≠ .None := by
  simp only [resetsFirstSteps, counted, Result.match.ok] at there
  obtain ⟨i, inside, there⟩ := List.mem_flatMap.mp there
  have place : (⟨BitVec.ofNat _ i⟩ : Usize).val = i :=
    BitVec.toNat_ofNat .. |>.trans (Nat.mod_eq_of_lt ((List.mem_range.mp inside).trans count.hBounds))
  obtain ⟨b, first, -⟩ := reset_first_spec laws s.rows ⟨BitVec.ofNat _ i⟩ at_ ends
  have steps := resetFirstSteps_eq (t := time) first
  rw [usize_ofNat_val] at steps
  rw [steps] at there
  cases b with
  | false => cases there
  | true =>
    obtain ⟨row, _, _, _, _, _, _, _, read, reset, -⟩ := reset_first_owes (t := time) laws first
    exact ⟨_, row, ⟨count, counted, by rw [place]; exact List.mem_range.mp inside, read⟩, by rw [reset]; nofun⟩

private theorem toHostLog_resetsFirst (at_ : Usize) (time : Nat) : toHostLog (resetsFirstSteps mem s at_ ends time) = [] := by
  have aborts : ∀ e ∈ resetsFirstSteps mem s at_ ends time, ∃ n, e = .flushAbort time n := fun _ => flushAbort_of_mem_resetsFirst
  generalize resetsFirstSteps mem s at_ ends time = es at aborts
  induction es with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨⟨_, rfl⟩, later⟩ := List.forall_mem_cons.mp aborts
    exact ih later

/-- Rows whose resets went to the queue live on. -/
private theorem FoundLives.taken {ticked : Tcp M Bf Rn Rw Ow} {time : U64} (lives : FoundLives mem s ticked found time)
    (step : TcpLayerTier1.ResetsTaken mem ticked t) : FoundLives mem s t found time := by
  obtain ⟨i, row, row1, is, slot, four, ⟨count, counted, inside, read⟩, ends, live⟩ := lives
  rcases step.row i with same | ⟨_, before, after⟩
  · exact ⟨i, row, row1, is, slot, four, ⟨count, step.count.trans counted, inside, same.trans read⟩, ends, live⟩
  · cases Library.ok_inj (before.symm.trans read)
    exact ⟨i, row, _, is, slot, four, ⟨count, step.count.trans counted, inside, after⟩, ends, live.flushed⟩

/-- A row with the sockets of the segment holds its connection. -/
theorem matched_of_ends {network : fictionet_proto_tcp.segment.Network} {source destination : U16}
    {row : conn.Conn Bf Rn} (named : ends_of network source destination = ok ends) (same : row.ends = ends)
    (four : HasFourTuple row.state) : TcpLayerTopHandshakeSpecs.MatchesPeerConn row network source destination := by
  rw [TcpEffect.ends_of_eq] at named
  cases network <;> cases Library.ok_inj named <;> simp [TcpLayerTopHandshakeSpecs.MatchesPeerConn, same, four]

/-- Where a listener takes the segment after the timers, the row that the segment is for then listens. -/
private theorem listens_after (step : Ticked mem laws config key cookieKey deviceMtu s t l es h found ended)
    {counts : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok counts)
    {count : Usize} (counted' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16} {after : Option Usize}
    (before : Tcp.find_for mem s network source destination = ok found)
    (again : (if ended then Tcp.find_for mem t network source destination else ok found) = ok after)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem t i row)
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem t row network source destination) :
    ∃ j other, after = some j ∧ SlotSome mem t j other ∧ other.state = .Listen := by
  cases ended with
  | true =>
    obtain ⟨_, run, some_, none_⟩ :=
      TcpLayerTopHandshakeSpecs.find_for_spec laws.rows t count counted' network source destination
    cases Library.ok_inj (run.symm.trans again)
    cases after with
    | none => exact absurd takes.1 (none_ rfl i row slot).2
    | some j =>
      obtain ⟨other, there, matched | listens⟩ := some_ j rfl
      · exact absurd matched (takes.2 j other there)
      · exact ⟨j, other, rfl, there, listens.1.1⟩
  | false =>
    cases Library.ok_inj again
    obtain ⟨_, run, some_, none_⟩ :=
      TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s counts counted network source destination
    cases Library.ok_inj (run.symm.trans before)
    cases found with
    | none => exact absurd takes.1 (none_ rfl i row ((step.others slot).resolve_left nofun)).2
    | some j =>
      obtain ⟨old, there, how⟩ := some_ j rfl
      obtain ⟨other, slot', listens | ⟨ends, state⟩⟩ := step.stays rfl rfl there
      · exact ⟨j, other, rfl, slot', listens⟩
      · rcases how with matched | listens
        · exact absurd (matched.of_ends state ends) (takes.2 j other slot')
        · exact ⟨j, other, rfl, slot', state.trans listens.1.1⟩

/-- The row that holds the connection of the segment after the timers is the one that the segment is for. -/
private theorem matched_after (step : Ticked mem laws config key cookieKey deviceMtu s t l es h found ended)
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16} {after : Option Usize}
    (one : TcpLayerFlow.OneConnection mem s.rows network source destination)
    (before : Tcp.find_for mem s network source destination = ok found)
    (again : (if ended then Tcp.find_for mem t network source destination else ok found) = ok after)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem t i row)
    (matched : TcpLayerTopHandshakeSpecs.MatchesPeerConn row network source destination) :
    found = some i ∧ after = some i := by
  have was : found = some i := (step.others slot).elim id fun old =>
    Library.ok_inj (before.symm.trans (TcpLayerFlow.find_for_of_matched laws.rows one old matched))
  refine ⟨was, ?_⟩
  cases ended with
  | false => exact (Library.ok_inj again).symm.trans was
  | true =>
    obtain ⟨_, _, rows, -⟩ := step.rel.witness
    exact Library.ok_inj (again.symm.trans (TcpLayerFlow.find_for_of_matched laws.rows
      (TcpLayerFlow.oneConnection_of_rowsInv rows.1 _ _ _) slot matched))

/-- A connection may open where the row that the segment is for after the timers listens or is in TIME-WAIT. -/
private theorem opens_after (step : Ticked mem laws config key cookieKey deviceMtu s t l es h found ended)
    {counts : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok counts)
    {count : Usize} (counted' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16} {after : Option Usize}
    (one : TcpLayerFlow.OneConnection mem s.rows network source destination)
    (before : Tcp.find_for mem s network source destination = ok found)
    (again : (if ended then Tcp.find_for mem t network source destination else ok found) = ok after)
    {i : Usize} {row : conn.Conn Bf Rn} (found' : Tcp.find_for mem t network source destination = ok (some i))
    (slot : SlotSome mem t i row) (state : row.state = .Listen ∨ row.state = .TimeWait) :
    Tcp.may_open_from mem t after = ok true := by
  have at_ {j : Usize} {other : conn.Conn Bf Rn} (slot' : SlotSome mem t j other)
      (state : other.state = .Listen ∨ other.state = .TimeWait) : Tcp.may_open_from mem t (some j) = ok true := by
    obtain ⟨_, _, _, read⟩ := slot'
    exact TcpEffect.Tcp.may_open_from_of_row read state
  obtain ⟨_, run, some_, -⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows t count counted' network source destination
  cases Library.ok_inj (run.symm.trans found')
  obtain ⟨_, slot', how⟩ := some_ i rfl
  cases SlotSome.unique slot slot'
  obtain matched | takes := how
  · obtain ⟨-, rfl⟩ := matched_after step one before again slot matched
    exact at_ slot state
  · obtain ⟨_, _, rfl, there, listens⟩ := listens_after step counted counted' before again slot takes
    exact at_ there (.inl listens)

/-- **The step before the answer.** -/
theorem step_resets_before_answer (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) (now : U64)
    (endpoints : fictionet_interface_datagrams.DatagramEndpoints) {bytes : Slice U8} {source destination : U16}
    {asks : Bool} (asked : asks_to_open bytes = ok asks) (long : fixedHeaderLen ≤ bytes.length)
    (ports : TcpEffect.portsOf bytes = ok (source, destination))
    (named : ends_of (TcpEffect.endpointsNetwork endpoints) source destination = ok ends)
    (lookup : Tcp.find_for mem s (TcpEffect.endpointsNetwork endpoints) source destination = ok found) :
    ∃ ready t es, Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t) ∧
      BeforeAnswer mem laws config key cookieKey deviceMtu s t l es h now (TcpEffect.endpointsNetwork endpoints) source
        destination ends found bytes asks ready := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have clocked := TcpLayerTopTimersReset.effNow_eq_clock now H.clock_inv
  obtain ⟨H1, at1, fine1⟩ := step_clock_plus now H
  have quiet1 : toHostLog (l ++ if TcpLayerStepClock.clockAt now > s.clock then
        [.clockTick (TcpLayerStepClock.clockAt now).val] else []) = toHostLog l ∧
      owedState (l ++ if TcpLayerStepClock.clockAt now > s.clock then
        [.clockTick (TcpLayerStepClock.clockAt now).val] else []) = owedState l := by
    split
    · exact ⟨by rw [toHostLog_append]; exact List.append_nil _, by rw [owedState_append]; cases owedState l <;> rfl⟩
    · simp only [List.append_nil, and_self]
  generalize (if TcpLayerStepClock.clockAt now > s.clock then _ else _ : List (CallsEv Msg)) = es1 at H1 at1 fine1 quiet1
  rw [stepped_eq] at H1
  obtain ⟨ended, ticked, es2, tick, step⟩ := step_tick_found H1 deferred found
  have retired : RetiresWaits mem s ticked (es1 ++ es2) := by
    intro i old row first last id live changed
    exact step.retired.of_suffix i old row first last id live changed
  have clock2 : ticked.clock = effNow s now := step.clock
  have at2 := step.at_
  have fine2 := step.fine
  dsimp only at tick at2 fine2
  rw [clocked] at at2 fine2
  obtain ⟨_, _, rows1, -⟩ := H1.witness
  obtain ⟨_, counted1, -⟩ := rows1.1.count_ok
  obtain ⟨_, _, rows2, -⟩ := step.rel.witness
  obtain ⟨count, counted, -⟩ := rows2.1.count_ok
  have at12 := at_append at1 at2
  have fine12 : OnTime r l _ (r.clock l now) (r.clock l now) := fun known => by
    simpa [List.append_assoc] using fine2 (fine1 known)
  have H2 := step.rel
  rw [List.append_assoc] at H2
  obtain ⟨resets, counts, many⟩ := resets_first_spec laws ticked counted count ends (r.clock l now)
  have size := Slice.len_val ((owedLaw laws).view ticked.owed)
  have lenLe : ticked.owed_len.val ≤ ((owedLaw laws).view ticked.owed).length := H2.clock_inv.owed_len_le
  obtain ⟨room, left, roomVal⟩ := Library.sub_ok (Slice.len ((owedLaw laws).view ticked.owed)) ticked.owed_len
    (size ▸ lenLe)
  have owes : 0 < ticked.owed_len.val ∨ 0 < resets.val → 0 < s.owed_len.val ∨ OwesReset mem s (effNow s now)
    | .inl some_ => .inl (step.owed_len ▸ some_)
    | .inr some_ => by
      obtain ⟨_, there⟩ := List.exists_mem_of_length_pos (many ▸ some_)
      obtain ⟨i, row, slot, reset⟩ := owes_of_step laws counted there
      exact .inr (step.owes i row slot reset)
  have found2 := TcpLayerFindFor.find_for_congr_rows (s2 := { s with clock := effNow s now }) rfl (fun _ => rfl) lookup
  have one := TcpLayerFlow.oneConnection_of_rowsInv rows1.1 (TcpEffect.endpointsNetwork endpoints) source destination
  have rowed := TcpLayerFlow.rowFor_of_find_for laws.rows one counted1 found2
  obtain ⟨after, again⟩ : ∃ after, (if ended then
      Tcp.find_for mem ticked (TcpEffect.endpointsNetwork endpoints) source destination else ok found) = ok after := by
    cases ended with
    | false => exact ⟨_, rfl⟩
    | true => exact TcpLayerFindFor.find_for_ok laws.rows ticked _ source destination counted
  obtain ⟨confirms, confirmed, listener⟩ := TcpLayerCookieConfirmTotal.confirms_cookie_spec (mem := mem) laws.rows ticked after
    ends (effNow s now) long
  -- A row that confirms a cookie takes the segment, and it held no connection that lives on.
  have confirmedAt (yes : confirms = true) : (∃ i row, SlotSome mem ticked i row ∧ TcpLayerTopHandshakeSpecs.ListenerTakes mem
      ticked row (TcpEffect.endpointsNetwork endpoints) source destination) ∧
      (ended = false → ¬ FoundLives mem s ticked found (effNow s now)) := by
    obtain ⟨i, row, rfl, read, listens⟩ := listener yes
    have slot := TcpLayerTopJoin.slotSome_of_read laws ⟨_, counted⟩ read
    cases ended with
    | true =>
      exact ⟨⟨i, row, slot, TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens again⟩, nofun⟩
    | false =>
      cases Library.ok_inj again
      refine ⟨⟨i, row, slot, step.listens rfl slot listens found2⟩, fun _ => ?_⟩
      rintro ⟨_, _, row1, ⟨⟩, -, -, slot1, -, lives⟩
      cases TcpLayerTopJoin.SlotSome.unique slot slot1
      have := lives.state
      rw [show row.state = _ from listens] at this
      exact this.elim id nofun
  have heard {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem ticked i row)
      (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem ticked row (TcpEffect.endpointsNetwork endpoints) source destination)
      (yes : cookie.Tcp.confirms_cookie mem ticked (some i) ends bytes (effNow s now) = ok true) : confirms = true := by
    obtain ⟨j, other, rfl, slot', listens⟩ := listens_after step counted1 counted found2 again slot takes
    obtain ⟨_, _, _, read⟩ := slot
    obtain ⟨_, _, _, read'⟩ := slot'
    exact Library.ok_inj (confirmed.symm.trans
      ((TcpLayerCookieConfirmTotal.confirms_cookie_listening read' listens read takes.1.1 ..).trans yes))
  have once {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem ticked i row) (same : row.ends = ends)
      (eligible : TcpEffect.KeepAliveEligible row.state) : ¬ TcpLayerTopTimersTickReset.GivesUp row (effNow s now) := by
    exact step.once (matched_after step one found2 again slot
      (matched_of_ends named same (by rcases eligible with is | is | is <;> rw [is] <;> trivial))).1 slot eligible
  have settled {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem ticked i row)
      (matched : TcpLayerTopHandshakeSpecs.MatchesPeerConn row (TcpEffect.endpointsNetwork endpoints) source destination) :
      Lives row (effNow s now) ∨ ¬ TcpLayerTopTimersTickEarly.TickDue row (effNow s now) :=
    step.settled (matched_after step one found2 again slot matched).1 slot matched.1
  have run : Tcp.resets_before_answer mem s now endpoints bytes =
      if asks || confirms then TcpEffect.clearPair mem ticked after ends else ok (true, ticked) := by
    simp only [TcpEffect.Tcp.resets_before_answer_eq, ports, TcpEffect.transport_network_eq, named, step_clock_eq, rowed,
      stepped_eq, tick, again, TcpEffect.opensAt, asked, confirmed, bind_ok, uncurry_apply_pair]
    cases asks <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.true_or, Bool.false_or]
  by_cases opens : (asks || confirms) = true
  swap
  · rw [ite_eq_right opens] at run
    exact ⟨_, _, _, run, H2, at12, fine12, fun waits => owes (.inl (waits.resolve_left nofun)), clock2, nofun,
      step.record.imp (fun ends => ⟨_, quiet1.1, ends⟩) fun ⟨_, kept⟩ => ⟨nofun, kept.imp
        (fun none_ => by rw [none_, List.append_nil, quiet1.1]) fun lives => ⟨nofun, lives.2⟩⟩, nofun, once,
      fun _ how => absurd (how.elim (by simp [·]) fun ⟨_, _, slot, takes, yes⟩ => by simp [heard slot takes yes]) opens,
      fun slot matched => tickFixed_of_settled H2 slot matched.1 (settled slot matched), fun _ how =>
        absurd (how.elim (by simp [·]) fun ⟨_, _, slot, takes, yes⟩ => by simp [heard slot takes yes]) opens, retired⟩
  obtain ⟨mayOpen, may⟩ := TcpEffect.Tcp.may_open_from_total laws.rows ticked after
  simp only [opens, ↓reduceIte, TcpEffect.clearPair, may, counted, counts, (owedLaw laws).as_ref, left, bind_ok] at run
  rw [run]
  by_cases full : resets > room
  · rw [ite_eq_left full]
    have more : room.val < resets.val := full
    have noRoom : NoRoom laws ticked (l ++ es1 ++ es2) ends := by
      obtain ⟨st, there, length, -, -, forth, -⟩ := step.rel.host_queue.owed_match
      obtain ⟨_, there', iff⟩ := TcpLayerAnswers.resetsFit_iff step.rel.host_queue.owed_match ⟨count, counted⟩ count ends
      cases there.symm.trans there'
      obtain ⟨first, sub, pair, over⟩ := iff.mp fun fits => by have := fits resets counts; omega
      refine ⟨st, first, there, ?_, sub, fun a inside => (pair a inside).resolve_left ?_, over⟩
      · rintro rfl
        simp only [List.length_nil] at over
        omega
      · obtain ⟨i, row, _, _, _, _, _, _, _, ⟨_, counted', below, -⟩, named, -⟩ := forth a.1 a.2 (sub.subset inside)
        cases Library.ok_inj (counted.symm.trans counted')
        rw [← named, TcpLayerTopJoin.slotRecordId_row]
        omega
    have cookie (none_ : asks = false) : confirms = true := by simpa only [none_, Bool.false_or] using opens
    refine ⟨_, _, _, rfl, H2, at12, fine12, fun _ => owes (.inr (by omega)), clock2, fun _ => List.append_assoc .. ▸ noRoom,
      step.record.imp (fun ends => ⟨_, quiet1.1, ends⟩) fun ⟨state, kept⟩ => ⟨fun _ => ?_, kept.imp
        (fun none_ => by rw [none_, List.append_nil, quiet1.1]) fun ⟨stays, lives⟩ => ⟨fun _ => ?_, lives⟩⟩, fun _ =>
            ?_, once, nofun, fun slot matched => tickFixed_of_settled H2 slot matched.1 (settled slot matched), nofun, retired⟩
    · cases asks with
      | true => exact .inl rfl
      | false => exact .inr (confirmedAt (cookie rfl)).1
    · obtain ⟨st, first, there, some_, sub, pair, over⟩ := noRoom
      exact ⟨st, first, by rw [← quiet1.2, ← state, there], some_, sub, pair, step.owed ▸ over⟩
    · exact Bool.of_not_eq_false fun none_ => (confirmedAt (cookie none_)).2 stays lives
  rw [ite_eq_right full]
  have clock12 := clock_append_at at12
  obtain ⟨s', moved, late, taken, gone, H3, fine3, -⟩ := step_flush_resets_first_plus (eff := effNow s now) (now := now) H2
    (by rw [clock2, effNow_val]; omega) count ends mayOpen (by
      have : ¬ room.val < resets.val := full
      rw [clock12, ← many]; omega)
  rw [clock12] at H3 fine3
  have clock3 : s'.clock = effNow s now := UScalar.eq_of_val_eq (Nat.le_antisymm (by omega) (by
    have before := H2.clock_inv.clock_eq
    have after := H3.clock_inv.clock_eq
    rw [latest_append] at after
    rw [clock2] at before
    omega))
  rw [show ({ ticked with clock := effNow s now } : Tcp M Bf Rn Rw Ow) = ticked by rw [← clock2],
    show ({ s' with clock := effNow s now } : Tcp M Bf Rn Rw Ow) = s' by rw [← clock3]] at moved
  rw [moved, bind_ok]
  have flushed := RowsRel.of_resetsTaken taken
  have flushKept : RowsKept mem ticked s' := flushed.mono fun _ old _ same =>
    same.elim (· ▸ SameHolder.refl old) (· ▸ .of_waiter (by keeps_row))
  have flushStable : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
      ticked s' := flushed.mono fun _ _ _ same => same.elim (fun eq => eq ▸ rfl) (fun eq => eq ▸ rfl)
  refine ⟨_, _, _, rfl, by rwa [List.append_assoc] at H3, at_append at12 fun e there time is => ?_, fun known => by
    simpa [List.append_assoc] using fine3 (fine12 known), ?_, clock3, nofun, ?_, nofun, fun slot same eligible => ?_,
        fun _ _ => gone.pair laws, fun slot matched => ?_, fun _ _ _ _ found' slot state => ?_,
    retired.append (.of_stable flushStable) flushKept⟩
  · obtain ⟨_, rfl⟩ := flushAbort_of_mem_resetsFirst there
    exact (Option.some.inj is).symm
  · intro some_
    refine owes ?_
    obtain ⟨_, before, length, -⟩ := H2.host_queue.owed_match
    obtain ⟨_, after, length', -⟩ := H3.host_queue.owed_match
    by_contra none_
    rw [List.length_eq_zero_iff.mp (by omega : (resetsFirstSteps mem ticked count ends (r.clock l now)).length = 0),
      List.append_nil, before] at after
    cases after
    have := some_.resolve_left nofun
    omega
  · refine step.record.imp (fun ends => ⟨_, quiet1.1, ends⟩) fun ⟨_, kept⟩ => ?_
    refine ⟨nofun, kept.imp (fun none_ => ?_) fun lives => ⟨nofun, FoundLives.taken lives.2 taken⟩⟩
    rw [← List.append_assoc, toHostLog_append, none_, List.append_nil, quiet1.1, toHostLog_resetsFirst, List.append_nil]
  · obtain ⟨_, before, rfl | rfl⟩ := taken.back slot
    · exact once before same eligible
    · exact fun up => once before same eligible ⟨up.wake, up.time_wait, up.orphan, up.silent⟩
  · obtain ⟨_, before, rfl | rfl⟩ := taken.back slot
    · exact tickFixed_of_settled H3 slot matched.1 (settled before matched)
    · exact tickFixed_of_settled H3 slot matched.1 ((settled before matched).imp_left (·.flushed))
  · obtain ⟨_, before, same⟩ := taken.back slot
    cases Library.ok_inj (may.symm.trans (opens_after step counted1 counted one found2 again (taken.find_for found') before
      (by rcases same with rfl | rfl <;> exact state)))
    obtain ⟨_, marked⟩ := TcpEffect.flush_resets_first_marks moved
    exact .of_opening laws H3.clock_inv.owed_ring marked

end TcpLayerTopRowsInvPlusHost
