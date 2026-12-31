import RfcFormTcpCalls.RefusalsDue
import RfcFormTcpCalls.Sizes
import RfcFormTcpUniqAcks
import TcpLayer.Lemmas.Late.EventsBefore
import TcpLayer.Lemmas.Late.WaitingRow
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening

/-! # The row that a connection open after a call had before it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config config' : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {own own' cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
  {h h' : List LayerEv}

/-- `inc` is open after `l ++ es` and had events by the end of `l`. Its connection had a row then, whose log has these
events, and both shift the window alike. -/
theorem row_log_before
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu))
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (rel' : TcpTopRel mem laws config' key cookieKey deviceMtu s' (l ++ es) h')
    (reads' : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) own' (tcpCookieTags cookieKey))
    (rows' : RowsInv mem laws config' key cookieKey deviceMtu s' own' (l ++ es))
    (reads : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (l ++ es))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (open_ : established inc.agreed inc.proto = true) {option : List Nat → Nat}
    (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {before : List (Ev Msg)}
    (at_ : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, before))
    (some_ : proj (entries before) ≠ []) :
    ∃ i row inc₀, ActiveRowInc deviceMtu mem laws s own l i row inc₀ ∧ slotRecordId i row = nm ∧
      nm ∈ names (toHostLog l) ∧ inc₀.proto = proj (entries before) ∧ ended inc₀.proto = false ∧
      (windowScaleSeen inc₀.proto = true → inc₀.agreed.sndShift = inc.agreed.sndShift) ∧
      (own nm).length = (cs nm).length := by
  replace reads₀ := sizes.reads reads₀
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
  have clean := Uniq.listenClean_every_reading (reads'.1 _ named) (reads.1 _ named)
    (rows'.reopen_no_syn_data _ named) (rows'.listen_start_clean _ named)
  have stays := TcpLayerReceiveGives.stays_of_logged reads rel'.only_logged nm
  have two := reads.1 _ named
  rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append] at stays two
  by_cases named₀ : nm ∈ names (toHostLog l)
  swap
  · -- A record without an event has no open connection.
    exfalso
    rw [not_named named₀] at at_ stays two
    obtain ⟨_, inside, there⟩ := current_start at_
    rw [there, carried_quiet two stays clean inside] at some_
    exact some_ rfl
  obtain ⟨inc₀, last₀, same, ⟨rest, whole⟩, size⟩ := events_before (reads₀.1 _ named₀) two stays
    (rows.reopen_no_syn_data _ named₀) (rows.listen_start_clean _ named₀) clean last live at_ some_
  have proto : inc.proto = inc₀.proto ++ proj (entries rest) := by
    rw [same, ← Uniq.proj_append, ← Uniq.entries_append, whole]; rfl
  have live₀ : ended inc₀.proto = false :=
    TcpLayerTopRecoverable.ended_prefix_false _ (proj (entries rest)) (proto ▸ live)
  have member₀ := List.mem_of_getLast? last₀
  obtain ⟨i, row, slot, up, rfl, matched⟩ : ActiveRowOwns deviceMtu mem laws s l nm inc₀ := by
    by_contra other
    exact Bool.false_ne_true (live₀.symm.trans (rows.closed_inc_ended nm named₀ inc₀ member₀ other).1)
  -- Both readings shift the window alike over the events before the call.
  obtain ⟨_, _, inc', active', called, -, -, same', scale, -⟩ := row_same_events rel' reads' rows' reads named member live
    (TcpLayerNothingLeft.holds_tcb live
      (.inl fun start => nomatch (phase_synchronized_of_established open_).symm.trans start)) first took
  have member' := called ▸ List.mem_of_getLast? active'.2.2.1
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named₀).2.2.2.2.2.2.2.2 inc₀ member₀
  obtain ⟨_, _, _, trace'⟩ := (reads'.1 _ named).2.2.2.2.2.2.2.2 inc' member'
  refine ⟨i, row, inc₀, ⟨slot, up, last₀, matched⟩, rfl, named₀, same, live₀, fun seen => ?_, size⟩
  · have pos : 0 < inc₀.proto.length := List.length_pos_iff.mpr (same ▸ some_)
    have valid := trace'.valid_trace
    change ValidTraceUntimed _ _ _ _ inc'.agreed inc'.proto at valid
    rw [same', proto] at valid
    have allowed := Uniq.agreedOk_of_validTraceUntimed_prefix valid pos
      (by rw [List.length_append]; exact Nat.le_add_right _ _)
    rw [List.take_left' rfl] at allowed
    have events := trace₀.events_ok
    have later : TakesFirst inc'.agreed inc₀.proto := fun r syn =>
      rows'.first_values _ named inc' member' r (by rw [same', proto]; exact peerSyn_append syn _)
    refine (TookScale.same events matched.our_syns_ws
      (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace₀.valid_trace) allowed
      (.of_first events (rows.first_values _ named₀ inc₀ member₀) (option := (·.headD 0)) fun _ _ => rfl)
      (.of_first events later fun _ _ => rfl) seen).trans (scale ?_)
    rw [same', proto]
    exact Uniq.windowScaleSeen_mono _ _ seen

/-- `inc` is open after `l ++ es`, and stood after `l` with nothing in flight before an open window. Then the row of its
connection did too. -/
theorem row_before
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu))
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (rel' : TcpTopRel mem laws config' key cookieKey deviceMtu s' (l ++ es) h')
    (reads' : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) own' (tcpCookieTags cookieKey))
    (rows' : RowsInv mem laws config' key cookieKey deviceMtu s' own' (l ++ es))
    (reads : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (l ++ es))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (open_ : established inc.agreed inc.proto = true) {option : List Nat → Nat}
    (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {before : List (Ev Msg)}
    (at_ : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, before))
    (rested : RestedWith false inc.agreed (entries before)) :
    ∃ i row inc₀, ActiveRowInc deviceMtu mem laws s own l i row inc₀ ∧ slotRecordId i row = nm ∧
      HasFourTuple row.state ∧ RestedWith false inc₀.agreed (entries inc₀.log) := by
  obtain ⟨i, row, inc₀, active, called, -, same, -, shift, -⟩ := row_log_before sizes reads₀ rows rel' reads' rows' reads named
    member live open_ first took at_ fun none_ => by
      have stood := rested.1.1
      rw [none_, Unsent.established (.inl rfl)] at stood
      cases stood
  have alike := SameProto.of_scale shift
  unfold RestedWith Rested at rested
  rw [← same] at rested
  have rested₀ : RestedWith false inc₀.agreed (entries inc₀.log) :=
    ⟨⟨alike.established.trans rested.1.1, alike.core.2.1.trans (rested.1.2.trans alike.core.2.2.1.symm)⟩,
      alike.zero.trans rested.2⟩
  refine ⟨i, row, inc₀, active, called, ?_, rested₀⟩
  cases state : row.state with
  | Closed => exact active.2.1 state
  | Listen => exact not_established_of_opening active.2.2.2 (.inl state) rested₀.1.1
  | _ => trivial

end TcpLayerLate
