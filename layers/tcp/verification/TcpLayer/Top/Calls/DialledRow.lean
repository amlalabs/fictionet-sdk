import TcpLayer.Top.Calls.AnswerLog
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Top.Calls.IoAnswersCore

/-! # The open row of an active OPEN, and what its connection ran

`ranIn log nm`: the protocol events on the record `nm`. While each segment behind the first one carries an ACK, the
record has one connection log and it holds these events (`sole_log`): RFC 9293 3.10.7.4 reopens a connection only in
TIME-WAIT, on a SYN without ACK. `DialledRow`: a row that has the name of an active OPEN and is not CLOSED matches
that log (`dialledRow_of_open`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

/-- The protocol events on the record `nm`. -/
def ranIn {Message : Type} (log : List (HostEv Message)) (nm : Nat) : List Event :=
  proj (entries ((subLog nm log).map Tagged.ev))

section

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- Each segment behind the first one carries an ACK. -/
def Acked (p : List Event) : Prop :=
  ∀ before x later, p = before ++ .received x :: later → rxs before ≠ [] → x.seg.header.flags.ack = true

/-- One segment is no segment behind the first one. -/
theorem Acked.of_one {p : List Event} (one : (rxs p).length ≤ 1) : Acked p := fun before x later is some_ => by
  have := List.length_pos_of_ne_nil some_
  rw [is, rxs, List.filterMap_append, List.length_append, ← rxs] at one
  simp [Event.rx?] at one
  omega

/-- The record of an active OPEN whose segments behind the first one carry an ACK has one connection log. -/
theorem sole_log (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {z : Inc Message} (last : (cs nm).getLast? = some z)
    (loud : ¬ (NoSegments z.proto ∧ (entries z.log).any Entry.openCall = false))
    (acked : Acked (ranIn log nm)) :
    z.log = (subLog nm log).map Tagged.ev := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have events := record.ownEvents
  cases logs : cs nm with
  | nil => rw [logs] at last; cases last
  | cons c rest =>
    have at0 : (cs nm)[0]? = some c := by rw [logs]; rfl
    have carried := (first_of_recReads record at0).2
    rw [logs, List.map_cons, List.flatten_cons] at events
    cases rest with
    | nil =>
      cases (by simpa [logs] using last : c = z)
      rw [Conn.log, carried, List.nil_append, events]; simp
    | cons e more =>
      obtain ⟨x, m, _, _, ends, -, -, reopens⟩ :=
        reopened_of_going reads openFirst clean opened last loud at0 (e := e) (by rw [logs]; rfl)
      rw [Conn.log, carried, List.nil_append] at ends
      obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at0)
      obtain ⟨before, whole⟩ := List.getLast?_eq_some_iff.mp ends
      have proto : c.proto = proj (entries before) ++ [.received x] := by
        rw [Conn.proto, Conn.log, carried, List.nil_append, whole, TcpLayerTopJoin.entries_append, proj_append]; rfl
      have recv := (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _
        (proto ▸ mem_withPrefix_split _ _ [])).recv_ok.action
      split at recv
      · exact nomatch reopens.symm.trans recv
      · obtain ⟨syn, -, -, past⟩ := actionOk_reopen_isInitialSyn _ _ _ _ recv reopens
        have := acked (proj (entries before)) x _ (by
          rw [ranIn, events, whole, List.append_assoc, TcpLayerTopJoin.entries_append, proj_append]
          rfl) fun none_ => by
          have := (received_of_unheard (a := c.agreed) none_).2
          simp only [phase, established, this, Option.isSome_none, Bool.false_and, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte] at past
          split at past <;> simp at past
        simp [Segment.isInitialSyn, this] at syn

end

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}

/-- The row `row` with the name `nm` is open, and the connection log `c` that it matches holds what the record ran. -/
structure DialledRow (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (nm : TcpName)
    (row : conn.Conn Bf Rn) (cs : Nat → List (Inc Msg)) (c : Inc Msg) (net : Network) : Prop where
  rows : RowsInv mem laws config key cookieKey deviceMtu s cs (project l)
  active : ActiveRowInc deviceMtu mem laws s cs (project l) nm.row row c
  log : c.log = (subLog (tcpNameId nm) (toHostLog (project l))).map Tagged.ev
  over : network c.pair = some net
  events : ∀ pe ∈ withPrefix c.proto, EventOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) c.agreed pe

theorem DialledRow.ran {cs : Nat → List (Inc Msg)} {c : Inc Msg} {net : Network}
    (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net) :
    c.proto = ranIn (toHostLog (project l)) (tcpNameId nm) := by rw [Conn.proto, dialled.log]; rfl

theorem dialledRow_of_open (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) b route))⟩ ∈ toHostLog (project l))
    (acked : Acked (ranIn (toHostLog (project l)) (tcpNameId nm)))
    (slot : SlotSome mem s nm.row row) (same : row.generation = nm.generation)
    (open_ : row.incarnation.state ≠ .Closed) :
    ∃ cs c net, DialledRow laws config key cookieKey deviceMtu s l nm row cs c net ∧
      c.pair = ⟨⟨here, port⟩, remote⟩ := by
  have openFirst := let ⟨_, _, base, _⟩ := rel; base.open_first.first (tcpNameId nm)
  obtain ⟨cs, z, own, rows, last, now_⟩ := dial_last rel opened
  have named := mem_names_of_conn_mem opened
  obtain ⟨c, active, -⟩ := TcpLayerAcceptance.active_of_open rows slot open_
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [same]
  obtain rfl : c = z := Option.some.inj ((is ▸ active.2.2.1).symm.trans last)
  have going := active.2.2.2.not_ended
  have inside := TcpLayerCookie.mem_subLog_of_conn_mem' opened
  have loud := fun quiet : _ ∧ _ => quiet_log quiet.1 quiet.2 (now_.resolve_left (Bool.eq_false_iff.mp going))
  have log := sole_log own openFirst (rows.listen_start_clean _ named) inside last loud acked
  have pairIs := (log_of_active own openFirst (rows.listen_start_clean _ named) inside c
    (List.mem_of_getLast? last)).resolve_right loud
  obtain ⟨net, over, -, trace⟩ := (own.1 _ named).2.2.2.2.2.2.2.2 c (List.mem_of_getLast? last)
  exact ⟨cs, c, net, ⟨rows, active, log, over, trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2⟩, pairIs⟩

end TcpTop
