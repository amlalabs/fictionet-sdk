import LayerOnTime
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Specs.ListenerPassive
import TcpLayer.Lemmas.Handshake.SynRecv.ReturnedListener
import TcpLayer.Lemmas.RowsInvPlus.Host.DueRow
import TcpLayer.Lemmas.RowsInvPlus.Host.Lives
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SlotUpdate
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Calm
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Ecn
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Quiet.ResetPrepared
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Top.Join.WaitersHeld

/-! # The due timers of the row that a segment is for, before the segment is answered

They log nothing, or no reply and no reset and the row lives on, or the row's record is one that a timer may end.
A reset that the row owes afterwards is one of a keep-alive that gives up. A row in LISTEN afterwards takes the segment. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusPrepare TcpLayerTickRowForTake
open TcpLayerTopCloseArriveCommon TcpLayerTopTimersProgressWrap
open TcpLayerTopAssembly (IsOpenDataState)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s t : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv} {found : Option Usize} {now : U64}

/-- The row found holds a connection whose record a timer may end. -/
def FoundMayEnd (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (found : Option Usize) : Prop :=
  ∃ i row cs, found = some i ∧ SlotSome mem s i row ∧ HasFourTuple row.state ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey) ∧ RowsInv mem laws config key cookieKey deviceMtu s cs l ∧
    RowMayEnd laws deviceMtu cs l i row

/-- The row found holds a connection in `s`, and in `t` it still does, after its due timers. -/
def FoundLives (mem : memory.Memory M Bf Rn Rw Ow) (s t : Tcp M Bf Rn Rw Ow) (found : Option Usize) (now : U64) : Prop :=
  ∃ i row row1, found = some i ∧ SlotSome mem s i row ∧ HasFourTuple row.state ∧ SlotSome mem t i row1 ∧
    row1.ends = row.ends ∧ Lives row1 now

/-- What the due timers of the row found left behind. `ended` says that they ended its connection. -/
structure Ticked (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s t : Tcp M Bf Rn Rw Ow)
    (l es : List (CallsEv Msg)) (h : List LayerEv) (found : Option Usize) (ended : Bool) : Prop where
  rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t (l ++ es) h
  at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val es
  fine : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es s.clock.val s.clock.val
  clock : t.clock = s.clock
  owed : t.owed = s.owed
  owed_len : t.owed_len = s.owed_len
  owes : ∀ i row, SlotSome mem t i row → row.reset ≠ .None → OwesReset mem s s.clock
  record : FoundMayEnd mem laws config key cookieKey deviceMtu s l found ∨
    owedState (l ++ es) = owedState l ∧ (es = [] ∨ ended = false ∧ FoundLives mem s t found s.clock)
  listens : ∀ {i row network source destination}, found = some i → SlotSome mem t i row → row.state = .Listen →
    Tcp.find_for mem s network source destination = ok found →
    TcpLayerTopHandshakeSpecs.ListenerTakes mem t row network source destination
  others : ∀ {i row}, SlotSome mem t i row → found = some i ∨ SlotSome mem s i row
  settled : ∀ {i row}, found = some i → SlotSome mem t i row → HasFourTuple row.state →
    Lives row s.clock ∨ ¬ TcpLayerTopTimersTickEarly.TickDue row s.clock
  stays : ended = false → ∀ {i old}, found = some i → SlotSome mem s i old →
    ∃ row, SlotSome mem t i row ∧ (row.state = .Listen ∨ row.ends = old.ends ∧ row.state = old.state)
  retired : TcpLayerTopJoin.RetiresWaits mem s t es

/-- A second tick at the same time gives up no keep-alive. -/
theorem Ticked.once {ended : Bool} (ticked : Ticked mem laws config key cookieKey deviceMtu s t l es h found ended) {i : Usize}
    {row : conn.Conn Bf Rn} (is : found = some i) (slot : SlotSome mem t i row)
    (eligible : TcpEffect.KeepAliveEligible row.state) : ¬ TcpLayerTopTimersTickReset.GivesUp row s.clock := fun up => by
  have open_ : IsOpenDataState row.state := by rcases eligible with is | is | is <;> rw [is] <;> trivial
  obtain lives | early := ticked.settled is slot (IsLiveState.four (.inl open_))
  · exact (lives.quiet open_).1 ⟨up.silent.1, up.silent.2.1⟩
  · exact early ((TcpEffect.tickWakeDue_iff.mp up.wake).elim .inl fun far => .inr (.inr far))

/-- A second tick at the same time changes no connection. -/
theorem tickFixed_of_settled (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem t i row) (four : HasFourTuple row.state)
    (settled : Lives row now ∨ ¬ TcpLayerTopTimersTickEarly.TickDue row now) : TickFixed mem row now := by
  obtain ⟨_, _, rows, notBefore, due⟩ := rel.witness
  exact settled.elim (·.fixed (TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1 notBefore due slot) four)) .of_early

private theorem ticked_quiet {ended : Bool} (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t l h)
    (clock : t.clock = s.clock)
    (owed : t.owed = s.owed) (owed_len : t.owed_len = s.owed_len)
    (owes : ∀ i row, SlotSome mem t i row → row.reset ≠ .None → OwesReset mem s s.clock)
    (listens : ∀ {i row network source destination}, found = some i → SlotSome mem t i row → row.state = .Listen →
      Tcp.find_for mem s network source destination = ok found →
      TcpLayerTopHandshakeSpecs.ListenerTakes mem t row network source destination)
    (others : ∀ {i row}, SlotSome mem t i row → found = some i ∨ SlotSome mem s i row)
    (settled : ∀ {i row}, found = some i → SlotSome mem t i row → HasFourTuple row.state →
      Lives row s.clock ∨ ¬ TcpLayerTopTimersTickEarly.TickDue row s.clock)
    (stays : ended = false → ∀ {i old}, found = some i → SlotSome mem s i old →
      ∃ row, SlotSome mem t i row ∧ (row.state = .Listen ∨ row.ends = old.ends ∧ row.state = old.state))
    (retired : TcpLayerTopJoin.RetiresWaits mem s t []) :
    Ticked mem laws config key cookieKey deviceMtu s t l [] h found ended where
  rel := (List.append_nil l).symm ▸ rel
  at_ := fun _ there => absurd there List.not_mem_nil
  fine := fun fine => (List.append_nil l).symm ▸ fine
  clock
  owed
  owed_len
  owes
  record := .inr ⟨by rw [List.append_nil], .inl rfl⟩
  listens
  others
  settled
  stays
  retired

section

variable {i : Usize} {row row1 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}

/-- The host once the timers of a row left `row1` there. -/
private abbrev written (s : Tcp M Bf Rn Rw Ow) (back : Option (conn.Conn Bf Rn) → Rw) (row1 : conn.Conn Bf Rn) :
    Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }

include laws in
private theorem slot_written
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (slot : SlotSome mem s i row) (j : Usize) (other : conn.Conn Bf Rn) :
    SlotSome mem (written s back row1) j other ↔ j = i ∧ other = row1 ∨ j ≠ i ∧ SlotSome mem s j other :=
  TcpLayerTopTimersTickFrame.slot_cases (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable) slot j other

/-- The other rows are as they were, and this one owes no reset but one of its keep-alive. -/
private theorem owes_written (at_ : ∀ j other, SlotSome mem (written s back row1) j other ↔
      j = i ∧ other = row1 ∨ j ≠ i ∧ SlotSome mem s j other) (slot : SlotSome mem s i row)
    (one : row1.reset = row.reset ∨ TcpLayerTopTimersTickReset.GivesUp row s.clock) (j : Usize) (other : conn.Conn Bf Rn)
    (there : SlotSome mem (written s back row1) j other) (reset : other.reset ≠ .None) : OwesReset mem s s.clock := by
  rcases (at_ j other).mp there with ⟨rfl, rfl⟩ | ⟨-, before⟩
  · exact ⟨_, row, slot, one.imp (fun same none_ => reset (same.trans none_)) id⟩
  · exact ⟨_, _, before, .inl reset⟩

private theorem stays_written (at_ : ∀ j other, SlotSome mem (written s back row1) j other ↔
      j = i ∧ other = row1 ∨ j ≠ i ∧ SlotSome mem s j other) (slot : SlotSome mem s i row)
    (leaves : TcpEffect.TimersLeave row row1) (states : row1.state = .Listen ∨ row1.state = row.state) {j : Usize}
    {old : conn.Conn Bf Rn} (is : some i = some j) (before : SlotSome mem s j old) :
    ∃ next, SlotSome mem (written s back row1) j next ∧
      (next.state = .Listen ∨ next.ends = old.ends ∧ next.state = old.state) := by
  cases is
  cases TcpLayerTopJoin.SlotSome.unique before slot
  exact ⟨row1, (at_ i row1).mpr (.inl ⟨rfl, rfl⟩), states.imp_right fun same => ⟨congrArg (·.1) leaves.rest, same⟩⟩

/-- The other rows keep their wait, and this one does unless it returned to LISTEN. -/
private theorem retired_written (at_ : ∀ j other, SlotSome mem (written s back row1) j other ↔
      j = i ∧ other = row1 ∨ j ≠ i ∧ SlotSome mem s j other) (slot : SlotSome mem s i row)
    (ended : row1.incarnation.state ≠ .Closed → row1.incarnation.wait_v6 ≠ row.incarnation.wait_v6 →
      TcpLayerTopJoin.ReturnedToListen (slotRecordId i row) es) :
    TcpLayerTopJoin.RetiresWaits mem s (written s back row1) es := by
  intro j old current earlier later id live changed
  rcases (at_ j current).mp later with ⟨rfl, rfl⟩ | ⟨-, same⟩
  · obtain rfl := TcpLayerTopJoin.SlotSome.unique slot earlier
    exact .inl (id.symm ▸ ended live changed)
  · obtain rfl := TcpLayerTopJoin.SlotSome.unique earlier same
    exact (changed rfl).elim

/-- The row after its timers takes the segment if it is in LISTEN. -/
private theorem listens_written {cs cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey)) (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (slot : SlotSome mem s i row)
    (rows' : RowsInv mem laws config key cookieKey deviceMtu (written s back row1) cs' l')
    (leaves : TcpEffect.TimersLeave row row1)
    (states : row1.state = row.state ∨ row1.state = .Closed ∨ row.state = .SynReceived ∧ row1.state = .Listen)
    {j : Usize} {current : conn.Conn Bf Rn} {network : fictionet_proto_tcp.segment.Network} {source destination : U16}
    (is : some i = some j) (slot' : SlotSome mem (written s back row1) j current) (listening : current.state = .Listen)
    (before : Tcp.find_for mem s network source destination = ok (some i)) :
    TcpLayerTopHandshakeSpecs.ListenerTakes mem (written s back row1) current network source destination := by
  cases is
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) mutable
  obtain rfl : current = row1 := ((slot_written (laws := laws) mutable slot i current).mp slot').elim And.right
    fun other => absurd rfl other.1
  obtain ⟨-, _, -, matched, -⟩ := (rows'.slot_wf i current slot').listener listening
  refine TcpLayerTopHandshakeSynRecvDue.listenerTakes_after_tick reads rows
    (TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl) slot slot' listening ?_
    (TcpLayerTopHandshakeSpecs.opened_of_listens matched listening) leaves before
  rcases states with same | gone | ⟨half, -⟩
  · exact .inl (same ▸ listening)
  · cases listening.symm.trans gone
  · exact .inr half

end

/-- The timers of the row are due. -/
private theorem step_tick_due (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (slot : SlotSome mem s i row)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey)) (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (reached : TcpLayerTopTimersTickEarly.TickDue row s.clock) :
    ∃ ended t es, TcpEffect.tickFound mem s s.clock (some i) = ok (ended, t) ∧
      Ticked mem laws config key cookieKey deviceMtu s t l es h (some i) ended := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot
  have at_ {row1 : conn.Conn Bf Rn} := slot_written (laws := laws) (row1 := row1) mutable slot
  have others {row1 : conn.Conn Bf Rn} {j : Usize} {other : conn.Conn Bf Rn}
      (there : SlotSome mem (written s back row1) j other) : some i = some j ∨ SlotSome mem s j other :=
    ((at_ j other).mp there).imp (fun is => congrArg some is.1.symm) And.right
  obtain ⟨row1, back', closed, _, tick, mutable', run, -, rfl⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv slot reached
  cases Library.ok_inj (mutable.symm.trans mutable')
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv reached
  have owes := owes_written at_ slot ((TcpLayerTopTimersTickReset.tick_reset (TcpLayerTopTimersTickCloseRow.tick_premises inv four)
    tick).symm.imp And.right And.left)
  have states (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i row s.clock
      closed (raiseFlags row1 { s with rows := back (some row1) })) : (closed = true ↔ row1.state = .Closed) ∧
      (row1.state = row.state ∨ row1.state = .Closed ∨ row.state = .SynReceived ∧ row1.state = .Listen) := by
    obtain ⟨_, _, _, _, _, _, row', slot', out⟩ := out
    rcases (TcpLayerTopTimersTickFrame.slot_cases (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable) slot
      i row').mp slot' with ⟨-, rfl⟩ | ⟨other, -⟩
    · exact ⟨out.1, out.2.imp_right (.imp_right fun ⟨was, now, _⟩ => ⟨was, now⟩)⟩
    · exact absurd rfl other
  have settled (states : row1.state = row.state ∨ row1.state = .Closed ∨ row.state = .SynReceived ∧ row1.state = .Listen)
      {j : Usize} {next : conn.Conn Bf Rn} (is : some i = some j)
      (slot' : SlotSome mem (raiseFlags row1 { s with rows := back (some row1) }) j next) (four' : HasFourTuple next.state) :
      Lives next s.clock ∨ ¬ TcpLayerTopTimersTickEarly.TickDue next s.clock := by
    cases is
    obtain rfl : next = row1 := ((at_ i next).mp slot').elim And.right fun other => absurd rfl other.1
    have same : next.state = row.state := states.resolve_right <| by
      rintro (is | ⟨-, is⟩) <;> rw [is] at four' <;> exact four'
    have before := H.clock_inv.clock_lt_far
    by_cases live : IsLiveState next.state
    · refine .inl (lives_of_tick inv (same ▸ live) (reached.resolve_right ?_) tick same)
      rintro (⟨waits, -⟩ | ⟨far, -⟩)
      · rw [same, waits] at live
        exact live.elim id nofun
      · exact absurd (congrArg UScalar.val far) (Nat.ne_of_lt before)
    · obtain ⟨-, times, -, -, -, least, -⟩ := TcpLayerTopTimersQuiet.tick_quiet_timers _ _ _ _ (runsLaw laws) s.clock s.clock row
        next (TcpLayerTopTimersQuiet.quietRowWf_of_rel H.toRel slot) le_rfl tick
      obtain ⟨retransmit, ack, timeWait, idle, persist⟩ := times before
      have persist := persist.resolve_right fun ⟨_, _, is, _⟩ => by
        change next.state = _ ∨ next.state = _ ∨ next.state = _ ∨ next.state = _ ∨ next.state = _ ∨ next.state = _ at is
        rcases is with is | is | is | is | is | is <;> exact live (by rw [is]; simp [IsLiveState, IsOpenDataState])
      refine .inr ?_
      rintro (⟨due, -⟩ | ⟨-, due, -⟩ | ⟨far, -⟩)
      · change next.incarnation.timers.wake.val ≤ _ at due
        omega
      · change next.incarnation.timers.time_wait.val ≤ _ at due
        omega
      · exact absurd (congrArg UScalar.val far) (Nat.ne_of_lt before)
  have stays (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i row s.clock
      closed (raiseFlags row1 { s with rows := back (some row1) })) (goes : closed = false) {j : Usize}
      {old : conn.Conn Bf Rn} (is : some i = some j) (before : SlotSome mem s j old) :=
    stays_written at_ slot (TcpEffect.tick_leaves tick) (by
      obtain ⟨closes, same | gone | ⟨-, listens⟩⟩ := states out
      · exact .inr same
      · cases goes.symm.trans (closes.mpr gone)
      · exact .inl listens) is before
  have marker (live : row1.incarnation.state ≠ .Closed)
      (changed : row1.incarnation.wait_v6 ≠ row.incarnation.wait_v6) : row1.incarnation.state = .Listen :=
    ((TcpEffect.tick_marker tick).resolve_left changed).resolve_left live
  have retired {es} (logged : TcpLayerTopTimersTickRelOut.TickReturnLogged mem
      (raiseFlags row1 { s with rows := back (some row1) }) i (slotRecordId i row) s.clock es) :
      TcpLayerTopJoin.RetiresWaits mem s (raiseFlags row1 { s with rows := back (some row1) }) es :=
    retired_written at_ slot fun live changed => by
      obtain ⟨tag, member, event⟩ := logged row1 ((at_ i row1).mpr (.inl ⟨rfl, rfl⟩)) (marker live changed)
      exact ⟨tag, member, event ▸ .timeout _⟩
  by_cases ends : RowMayEnd laws deviceMtu cs l i row
  · obtain ⟨out, es, returned, rel, at_, -, cs', reads', rows', notBefore', due', -, fine⟩ :=
      tick_row_due_records_plus H.toRel reads rows notBefore due slot run reached
        (rows.2.records i row slot).orphan_deadline fun _ => deferred
    exact ⟨_, _, es, run, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩, rel.only_logged,
      rel.opened⟩, at_, fine, rfl, rfl, rfl, owes, .inl ⟨i, row, cs, rfl, slot, four, reads, rows.1, ends⟩,
      listens_written reads rows.1 mutable slot rows'.1 (TcpEffect.tick_leaves tick) (states out).2, others,
          settled (states out).2, stays out, retired returned⟩
  have goes : closed = false := Bool.eq_false_iff.mpr fun closes => ends <|
    rowMayEnd_of_closed H.toRel reads rows slot four (closes ▸ run)
  have open_ : row.state ≠ .TimeWait := fun waits => ends (rowMayEnd_of_timeWait four waits)
  have lives (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i row s.clock
      closed (raiseFlags row1 { s with rows := back (some row1) })) (state : IsLiveState row.state)
      (wake : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val) (same : row1.ends = row.ends) :
      FoundLives mem s (raiseFlags row1 { s with rows := back (some row1) }) (some i) s.clock := by
    obtain ⟨closes, states⟩ := states out
    refine ⟨i, row, _, rfl, slot, four, ((TcpLayerTopTimersTickFrame.slot_cases
      (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable) slot i row1).mpr (.inl ⟨rfl, rfl⟩)), same,
      lives_of_tick inv state wake tick (states.resolve_right ?_)⟩
    rintro (gone | ⟨half, -⟩)
    · cases goes.symm.trans (closes.mpr gone)
    · rw [half] at state
      exact state.elim id nofun
  rcases due_row_cases H.toRel reads rows notBefore due slot reached with plain | ⟨release, first⟩ | may
  · by_cases opening : row.state = .SynSent ∨ row.state = .SynReceived
    · -- A row that waits for the acknowledgment of its SYN probes no window.
      have calm : TcpLayerTopTimersTickCalm.TickCalm row s.clock := ⟨plain, fun _ _ ⟨_, _, past, _⟩ =>
        Nat.ne_of_gt past (congrArg UScalar.val ((inv.syn_una_iss_sync four).1 opening))⟩
      obtain ⟨out, rel, rows', notBefore', due'⟩ := tick_row_out_calm_plus H.toRel reads rows notBefore due rfl slot
        reached (calm.withNow _) run
      exact ⟨_, _, [], run, ticked_quiet ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, reads, rows', notBefore', due'⟩,
        rel.only_logged, rel.opened⟩ rfl rfl rfl owes (listens_written reads rows.1 mutable slot rows'.1
            (TcpEffect.tick_leaves tick) (states out).2)
        others (settled (states out).2) (stays out)
        (retired_written at_ slot fun live changed => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four
          ((TcpLayerTopTimersTickCalm.slotInv_plain_main inv four rfl
            (TcpLayerTopTimersTickCalm.tick_calm_main inv four rfl calm tick)).2.1.symm.trans (marker live changed))).elim)⟩
    · obtain ⟨out, es, returned, rel, at_, -, cs', reads', rows', notBefore', due', -, fine, owed⟩ := tick_row_out_plain_plus
        H.toRel reads rows notBefore due rfl slot reached plain run
      exact ⟨_, _, es, run, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩,
        rel.only_logged, rel.opened⟩, at_, fine, rfl, rfl, rfl, owes, .inr ⟨owed goes, .inr ⟨goes, lives out
          (isLiveState_of_four four open_ opening) (TcpLayerTopTimersTickRelCalm.finite_wake_before_close inv reached
            plain.timeWait plain.orphan) (ends_of_plain_tick inv four plain tick)⟩⟩,
        listens_written reads rows.1 mutable slot rows'.1 (TcpEffect.tick_leaves tick) (states out).2, others,
            settled (states out).2, stays out, retired returned⟩
  · obtain ⟨out, es, returned, rel, at_, -, fine, -, cs', reads', rows', notBefore', due', -, owed⟩ :=
      tick_row_out_ecn_release_plus H.toRel reads rows notBefore due rfl slot mutable release first
        ((TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s.clock).trans tick) run
    have opening : ¬ (row.state = .SynSent ∨ row.state = .SynReceived) := fun is => Bool.false_ne_true <|
      ((TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus rows slot release first).1
        (is.imp_right .inl) ((inv.syn_una_iss_sync four).1 is)).1.symm.trans release.timer_held
    exact ⟨_, _, es, run, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩, rel.only_logged,
      rel.opened⟩, at_, fine, rfl, rfl, rfl, owes, .inr ⟨owed goes, .inr ⟨goes, lives out
        (isLiveState_of_four four open_ opening) release.wake_due (ends_of_release inv release first tick)⟩⟩,
      listens_written reads rows.1 mutable slot rows'.1 (TcpEffect.tick_leaves tick) (states out).2, others,
          settled (states out).2, stays out, retired returned⟩
  · exact absurd may ends

/-- The row that the segment is for runs its due timers. -/
theorem step_tick_found (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) (found : Option Usize) :
    ∃ ended t es, TcpEffect.tickFound mem s s.clock found = ok (ended, t) ∧
      Ticked mem laws config key cookieKey deviceMtu s t l es h found ended := by
  match found with
  | none =>
    exact ⟨false, s, [], rfl, ticked_quiet H rfl rfl rfl (fun i row slot reset => ⟨i, row, slot, .inl reset⟩) nofun .inr nofun
      (fun _ _ _ is => nomatch is) (.of_stable (.of_rows (fun _ _ => rfl) rfl))⟩
  | some i =>
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  obtain ⟨count, counted, -⟩ := rows.1.count_ok
  obtain ⟨_ | row, back, read, mutable⟩ := laws.rows.1 s.rows i
  · refine ⟨false, s, [], ?_, ticked_quiet H rfl rfl rfl (fun i row slot reset => ⟨i, row, slot, .inl reset⟩) ?_ .inr ?_ ?_
      (.of_stable (.of_rows (fun _ _ => rfl) rfl))⟩
    · rw [TcpEffect.tickFound, (tick_row_for_take_effect mem s i s.clock _ _).mpr (.vacant mutable),
        laws.rows.2.2.2 s.rows i _ mutable]
    · rintro _ _ _ _ _ ⟨⟩ ⟨_, _, _, there⟩
      cases Library.ok_inj (there.symm.trans read)
    · rintro _ _ ⟨⟩ ⟨_, _, _, there⟩
      cases Library.ok_inj (there.symm.trans read)
    · rintro - _ _ ⟨⟩ ⟨_, _, _, there⟩
      cases Library.ok_inj (there.symm.trans read)
  have inside : i.val < count.val := by
    by_contra outside
    cases Library.ok_inj ((laws.rows.2.2.1 s.rows count i counted (Nat.le_of_not_lt outside)).symm.trans read)
  have slot : SlotSome mem s i row := ⟨count, counted, inside, read⟩
  have at_ {row1 : conn.Conn Bf Rn} := slot_written (laws := laws) (row1 := row1) mutable slot
  have others {row1 : conn.Conn Bf Rn} {j : Usize} {other : conn.Conn Bf Rn}
      (there : SlotSome mem (written s back row1) j other) : some i = some j ∨ SlotSome mem s j other :=
    ((at_ j other).mp there).imp (fun is => congrArg some is.1.symm) And.right
  by_cases reached : TcpLayerTopTimersTickEarly.TickDue row s.clock
  · exact step_tick_due H deferred mutable slot reads rows notBefore due reached
  · have run := tick_row_for_take_spec mem s i s.clock row _ back mutable
      (tickRun_quiet _ _ _ _ row s.clock (fun wake => reached (.inl wake)) fun far => reached (.inr (.inr far)))
    have now : (if s.clock > row.now then s.clock else row.now) = s.clock := by
      have := H.clock_inv.row_now_le i row slot
      split
      · rfl
      · scalar_tac
    rw [now] at run
    have kept := rel_row_now_bump_plus H.toRel reads rows notBefore due slot
      (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable)
      (fun owed => by simp [raiseFlags, owed]) (fun owed => by simp [raiseFlags, owed])
      (H.clock_inv.row_now_le i row slot) rfl
    obtain ⟨_, _, rows', -⟩ := kept.witness
    refine ⟨_, _, [], run, ticked_quiet kept rfl rfl rfl (owes_written at_ slot (.inl rfl))
      (listens_written reads rows.1 mutable slot rows'.1 ⟨id, rfl⟩ (.inl rfl)) others
      (fun is slot' _ => .inr fun due => ?_) (fun _ _ _ is before =>
        stays_written (row1 := { row with now := s.clock }) at_ slot ⟨id, rfl⟩ (.inr rfl) is before)
      (retired_written at_ slot fun _ changed => absurd rfl changed)⟩
    cases is
    obtain rfl := ((at_ i _).mp slot').elim And.right fun other => absurd rfl other.1
    exact reached due

end TcpLayerTopRowsInvPlusHost
