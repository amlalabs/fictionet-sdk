import TcpLayer.Effect.Tcp.PersistentListenerSlot
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Effect.Tcp.BoundToPeer
import TcpLayer.Lemmas.Cookie.Tag

/-! # The row `persistent_listener_slot` finds is a port the host keeps

`persistent_listener_slot` answers a row that holds the segment's port from
its passive OPEN, is not released, is not CLOSED and covers the segment's
destination address. Under the row invariants (`RowsInv`) such a row is the
live row of a record whose latest passive OPEN awaits the segment's pair: in
LISTEN (`held … |>.listening`), or past LISTEN with a connection it accepted
still open (`kept`, RFC 4987 3.6 layer of the host form).

`persistent_slot_kept` states it, and `keptAt_of_port` what the record of a row past LISTEN
keeps. They read `passive_binding_sync` (the listener port and bound address follow the
record's last OPEN), `release_orphaned` (a released record's row is released),
the state-to-phase match and the row-to-record match of `RowsInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- What a passive OPEN on port `port` bound to `bound` awaits takes the pair of a segment
that arrived on `net` from `sp` to `dp` exactly when the ports agree and the bound address
covers the segment's destination (`bound_to_peer`). -/
theorem awaits_takes_iff (bound : conn.Bound) (port : U16)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends) :
    (⟨boundToAddr bound, UInt16.ofNat port.val, none⟩ : Awaits AddressesRoutes.Address).takes
        (endsToPair ends) ↔
      port = dp ∧ bound_to_peer bound net = ok true := by
  cases net with
  | V4 src dst =>
    unfold ends_of at hends
    obtain rfl := TcpLayerScoreboard.ok_inj hends
    cases bound with
    | Any =>
      simp [Awaits.takes, endsToPair, boundToAddr, TcpEffect.bound_to_peer_eq,
        TcpLayerDispatch.u16_ofNat_inj]
    | V4 a =>
      simp [Awaits.takes, endsToPair, boundToAddr, TcpEffect.bound_to_peer_eq,
        TcpLayerDispatch.u16_ofNat_inj, TcpLayerDispatch.bv32_inj, and_comm]
    | V6 a =>
      simp [Awaits.takes, endsToPair, boundToAddr, TcpEffect.bound_to_peer_eq]
  | V6 src dst =>
    unfold ends_of at hends
    obtain rfl := TcpLayerScoreboard.ok_inj hends
    cases bound with
    | Any =>
      simp [Awaits.takes, endsToPair, boundToAddr, TcpEffect.bound_to_peer_eq,
        TcpLayerDispatch.u16_ofNat_inj]
    | V4 a =>
      simp [Awaits.takes, endsToPair, boundToAddr, TcpEffect.bound_to_peer_eq]
    | V6 a =>
      simp [Awaits.takes, endsToPair, boundToAddr, TcpEffect.bound_to_peer_eq,
        TcpLayerDispatch.u16_ofNat_inj, TcpLayerDispatch.bv128_inj, and_comm]

section

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}

/-- The record of a row that holds the port `port` from its passive OPEN and is not CLOSED. -/
theorem record_of_port
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    {port : U16} (slot : SlotSome mem s i row) (live : row.state ≠ .Closed)
    (held : row.listener_port = some port) :
    ∃ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
      current (cs (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog l)).length =
        some (inc, inc.log) ∧
      listens inc.log = true ∧
      awaitsAt (slotRecordId i row) (toHostLog l) =
        some ⟨boundToAddr row.bound, UInt16.ofNat port.val, none⟩ := by
  obtain ⟨inc, ⟨-, -, last, matched⟩, -⟩ := active_of_open rows slot live
  have passive : listens inc.log = true := by
    by_contra active
    rw [matched.passive_binding_sync.2 (Bool.eq_false_iff.mpr active)] at held
    cases held
  obtain ⟨_, same, awaits⟩ := matched.passive_binding_sync.1 passive
  obtain rfl := Option.some.inj (held.symm.trans same)
  exact ⟨inc, matched, TcpLayerTopRecoverable.current_of_recReads_last (reads.1 _ matched.in_names) last,
    passive, awaits⟩

/-- The record of a row in LISTEN awaits what its passive OPEN named. -/
theorem listening_of_port
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    {port : U16} (slot : SlotSome mem s i row) (listen : row.state = .Listen)
    (held : row.listener_port = some port) :
    ⟨boundToAddr row.bound, UInt16.ofNat port.val, none⟩ ∈ (HostForm.held cs (toHostLog l)).listening := by
  obtain ⟨inc, matched, now, passive, awaits⟩ :=
    record_of_port reads rows slot (by rw [listen]; exact conn.State.noConfusion) held
  have start : phase inc.agreed (proj (entries inc.log)) = .start :=
    matched.phase_eq.trans (by simp [rowPhase, listen])
  have open_ : ended (proj (entries inc.log)) = false := matched.not_ended
  refine List.mem_flatMap.mpr ⟨_, matched.in_names, ?_⟩
  show _ ∈ (stateOf (cs _) (subLog _ (toHostLog l)).length (awaitsAt _ (toHostLog l))).listening
  unfold stateOf
  rw [now, awaits]
  simp [open_, start, passive]

/-- What the record of a row past LISTEN keeps: the port and the address of its passive OPEN. -/
theorem keptAt_of_port
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    {port : U16} (slot : SlotSome mem s i row) (live : row.state ≠ .Closed) (past : row.state ≠ .Listen)
    (held : row.listener_port = some port) (owned : row.orphaned = false) :
    keptAt cs (toHostLog l) (slotRecordId i row) =
      [⟨boundToAddr row.bound, UInt16.ofNat port.val, none⟩] := by
  obtain ⟨inc, matched, now, passive, awaits⟩ := record_of_port reads rows slot live held
  have started : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
    have same : phase inc.agreed (proj (entries inc.log)) = rowPhase row := matched.phase_eq
    rw [same]
    cases state : row.state with
    | Closed => exact absurd state live
    | Listen => exact absurd state past
    | SynSent =>
      rw [(matched.live_sync (by rw [state]; trivial)).2 state] at passive
      cases passive
    | _ => simp [rowPhase, state]
  have unreleased : releasedIn inc.log = false :=
    Bool.eq_false_iff.mpr fun released => by simp [matched.release_orphaned.1 released] at owned
  have opened : openedPassively (entries inc.log) = true := passive
  have open_ : ended (proj (entries inc.log)) = false := matched.not_ended
  unfold keptAt
  rw [now, awaits]
  simp [open_, started, opened, unreleased]

/-- **The row `persistent_listener_slot` finds is a port the host keeps.** Under `RowsInv`,
when `persistent_listener_slot` answers a row for a segment on `net` from `sp` to `dp`, some
record's latest passive OPEN awaits the segment's pair (`ends_of`): a record in LISTEN, or a
record past LISTEN whose accepted connection is open and not released (`kept`). -/
theorem persistent_slot_kept
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends) {i : Usize}
    (slot : Tcp.persistent_listener_slot mem s net dp = ok (some i)) :
    (∃ k ∈ kept cs (toHostLog l), k.takes (endsToPair ends)) ∨
      ∃ lw ∈ (held cs (toHostLog l)).listening, lw.takes (endsToPair ends) := by
  obtain ⟨n, row, count, below, hit, -⟩ := TcpEffect.persistent_listener_slot_first mem net dp slot
  have present : SlotSome mem s i row := ⟨n, count, below, hit.read⟩
  have takes := (awaits_takes_iff row.bound dp net sp dp ends hends).mpr ⟨rfl, hit.bound⟩
  by_cases listen : row.state = .Listen
  · exact .inr ⟨_, listening_of_port reads rows present listen hit.listener, takes⟩
  · obtain ⟨_, matched, -⟩ := record_of_port reads rows present hit.state hit.listener
    refine .inl ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_eraseDups.mpr matched.in_names, ?_⟩, takes⟩
    rw [keptAt_of_port reads rows present hit.state listen hit.listener hit.kept]
    exact List.mem_singleton_self _

end

end TcpLayerDispatch
