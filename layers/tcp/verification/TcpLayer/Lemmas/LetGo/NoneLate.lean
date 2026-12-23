import TcpLayer.Lemmas.LetGo.AckWaits
import TcpLayer.Lemmas.LetGo.Readings
import TcpLayer.Lemmas.RowsInvPlus.Host.Unblocked
import TcpLayer.Top.Calls.Relation

/-! # Once the layer below lets go no ACK is late, under every reading of the log

RFC 9293 3.8.6.3 (MUST-40): `wake_in_time` and `none_late` speak of the invariant's own reading of the
log. A connection that owes an ACK in any other reading owes it in that one too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' free : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}

/-- What `nm`'s open connections owe an ACK for, in the reading `cs` of `l`, came less than 500 ms
before `now`. -/
def NoneLateIn (l : List (CallsEv Msg)) (cs : Nat → List (Inc Msg)) (now : Nat) : Prop :=
  ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm, ended inc.proto = false →
    ∀ i x, Unacked inc i x → now < x.t + ackDelayMs

/-- A connection open in some reading, with an event of the protocol, is the connection of a row in the
invariant's reading `own`, with the same events up to the SYN it was opened again with. -/
theorem row_of_open {own cs : Nat → List (Inc Msg)}
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (some_ : inc.proto ≠ []) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      inc₀ ∈ own nm ∧ Uniq.ProtoRel inc₀.proto inc.proto := by
  have given₀ := reads₀.1 nm named
  obtain ⟨inc₀, member₀, live₀, rel⟩ := open_in_clean given₀ (reads.1 nm named)
    (rows.reopen_no_syn_data nm named) (rows.listen_start_clean nm named) member live some_
  obtain ⟨at_, row, slot, open_, rfl, same⟩ : ActiveRowOwns deviceMtu mem laws s l nm inc₀ := by
    by_contra other
    have closed := (rows.closed_inc_ended nm named inc₀ member₀ other).1
    rw [live₀] at closed; cases closed
  exact ⟨at_, row, inc₀, ⟨slot, open_,
    TcpLayerTopTimersFinished.getLast?_of_not_ended given₀.2.1 member₀ live₀, same⟩, rfl, member₀, rel⟩

/-- A connection that owes an ACK in some reading is the connection of a row in the invariant's reading
`own`, and owes that ACK there. -/
theorem row_owes {own cs : Nat → List (Inc Msg)}
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {i : Nat} {x : Rx} (owed : Unacked inc i x) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      Unacked inc₀ i x := by
  obtain ⟨received, needs, never⟩ := owed
  have given₀ := reads₀.1 nm named
  have given := reads.1 nm named
  obtain ⟨at_, row, inc₀, active, rfl, member₀, rel⟩ := row_of_open reads₀ rows reads named member live
    (by intro none_; rw [none_] at received; cases received)
  obtain ⟨_, _, _, trace₀⟩ := given₀.2.2.2.2.2.2.2.2 inc₀ member₀
  obtain ⟨_, _, _, trace⟩ := given.2.2.2.2.2.2.2.2 inc member
  have valid := trace.valid_trace
  change ValidTraceUntimed _ _ _ _ inc.agreed inc.proto at valid
  rw [← List.append_nil inc.proto] at valid
  have agree {r : Rx} (at_ : inc₀.proto[i]? = some (.received r)) := Uniq.needsAck_and_acksRx_eq
    trace₀.valid_trace valid rel (rows.all_syns_ws _ named inc₀ member₀) at_
  simp only [List.append_nil] at agree
  -- The SYN a connection was opened again with is owed no ACK of its own, in either reading.
  have later : 0 < i := by
    refine Nat.pos_of_ne_zero fun first => ?_
    subst first
    obtain ⟨y, received₀⟩ : ∃ y, inc₀.proto[0]? = some (.received y) := by
      rcases rel with same | ⟨y, _, _, there, -⟩
      · exact ⟨x, by rw [same]; exact received⟩
      · exact ⟨y, by rw [there]; rfl⟩
    rw [((agree received₀).1 rfl).2 x received] at needs
    cases needs
  have received₀ : inc₀.proto[i]? = some (.received x) := (rel.getElem?_pos later).trans received
  obtain ⟨-, needsSame, acksSame⟩ := (agree received₀).2 later
  have needs₀ := needsSame.trans needs
  exact ⟨at_, row, inc₀, active, rfl, received₀, needs₀, fun k t after sent =>
    (acksSame needs₀ t).trans (never k t after ((rel.getElem?_pos (by omega)).symm.trans sent))⟩

/-- With nothing put off, the wake is 0 or comes before any owed ACK is 500 ms late. -/
theorem wakes_in_time (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (nothing : s.deferred_mask = 0#u8) {w : U64} (run : (tcpTakes mem).LayerInst.wake s = ok w) :
    w = 0#u64 ∨ ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey) → NoneLateIn l cs w.val := by
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := rel.witness
  refine or_iff_not_imp_left.mpr fun later cs reads nm named inc member live i x owed => ?_
  obtain ⟨at_, row, inc₀, active, -, owed₀⟩ := row_owes reads₀ rows reads named member live owed
  exact (wake_in_time rows due notBefore rel.host_queue nothing run active owed₀).resolve_left later

/-- With nothing put off, a `prepare` that has no segment leaves no ACK 500 ms late. -/
theorem prepare_leaves_none_late (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (nothing : s.deferred_mask = 0#u8) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) {h' : List LayerEv}
    (after : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') (cs : Nat → List (Inc Msg))
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey)) :
    NoneLateIn (l ++ es) cs (max s.clock.val (callTime now)) := by
  obtain ⟨own, reads₀, rows, -, due⟩ := after.witness
  intro nm named inc member live i x owed
  obtain ⟨at_, row, inc₀, active, -, owed₀⟩ := row_owes reads₀ rows reads named member live owed
  exact none_late rel nothing run due after.host_queue active owed₀

end TcpLayerLetGo
