import TcpLayer.Effect.Tcp.PersistentListenerSlot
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

`persistent_slot_kept` states it; `persistent_slot_kept_of_no_listener` is the
form the cookie steps read, where no record in LISTEN takes the pair. They
read `passive_binding_sync` (the listener port and bound address follow the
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

/-- The row `persistent_listener_slot` answers is a row of the host: it is read at its
place, below the row count, and holds the port, is not released, is not CLOSED and covers
the destination address. -/
theorem persistent_slot_hit {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {dp : U16} {i : Usize}
    (slot : Tcp.persistent_listener_slot mem s net dp = ok (some i)) :
    ∃ row, SlotSome mem s i row ∧ row.listener_port = some dp ∧ row.orphaned = false ∧
      row.state ≠ .Closed ∧ bound_to_peer row.bound net = ok true := by
  cases (TcpEffect.persistent_listener_slot_effect mem s net dp _).mp slot with
  | scan count search =>
    cases search with
    | hit _ below _ at_i =>
      cases at_i with
      | holds read listener kept state bound =>
        exact ⟨_, ⟨_, count, below, read⟩, listener, kept, state, bound⟩

/-- **The row `persistent_listener_slot` finds is a port the host keeps.** Under `RowsInv`,
when `persistent_listener_slot` answers a row for a segment on `net` from `sp` to `dp`, some
record's latest passive OPEN awaits the segment's pair (`ends_of`): a record in LISTEN, or a
record past LISTEN whose accepted connection is open and not released (`kept`). -/
theorem persistent_slot_kept {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends) {i : Usize}
    (slot : Tcp.persistent_listener_slot mem s net dp = ok (some i)) :
    (∃ k ∈ kept cs (toHostLog l), k.takes (endsToPair ends)) ∨
      ∃ lw ∈ (held cs (toHostLog l)).listening, lw.takes (endsToPair ends) := by
  obtain ⟨row, hslot, hport, horph, hlive, hbound⟩ := persistent_slot_hit slot
  -- the record the row matches: the last incarnation of `slotRecordId i row`
  have hmatched : LastIncMatched deviceMtu laws (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row := by
    have wf := hRows.slot_wf i row hslot
    cases hst : row.state with
    | Closed => exact absurd hst hlive
    | Listen => exact (wf.listener hst).2
    | _ => exact (wf.connected (by rw [hst]; trivial)).matched
  obtain ⟨inc, hlast, hm, -⟩ := hmatched
  let nm := slotRecordId i row
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hcur : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_of_recReads_last (hR.1 nm hnm) hlast
  -- the record listens on the row's port at the row's address
  have hli : listens inc.log = true := by
    cases h : listens inc.log with
    | true => rfl
    | false => rw [hm.passive_binding_sync.2 h] at hport; cases hport
  obtain ⟨p, hp, haw⟩ := hm.passive_binding_sync.1 hli
  rw [hport] at hp
  obtain rfl := Option.some.inj hp
  have htakes : (⟨boundToAddr row.bound, UInt16.ofNat dp.val, none⟩ :
      Awaits AddressesRoutes.Address).takes (endsToPair ends) :=
    (awaits_takes_iff row.bound dp net sp dp ends hends).mpr ⟨rfl, hbound⟩
  have hnotEnded : ended (proj (entries inc.log)) = false := hm.not_ended
  cases hst : row.state with
  | Closed => exact absurd hst hlive
  | Listen =>
    -- a record in LISTEN that awaits the pair
    right
    refine ⟨_, ?_, htakes⟩
    simp only [held, List.mem_flatMap]
    refine ⟨nm, hnm, ?_⟩
    have hphase : phase inc.agreed (proj (entries inc.log)) = .start := by
      have := hm.phase_eq
      simp only [rowPhase, hst] at this
      exact this
    show _ ∈ (stateOf (cs nm) (subLog nm (toHostLog l)).length (awaitsAt nm (toHostLog l))).listening
    unfold stateOf
    rw [hcur, haw]
    simp [hnotEnded, hphase, hli]
  | SynSent =>
    have hft : HasFourTuple row.state := by rw [hst]; trivial
    have := (hm.live_sync hft).2 hst
    rw [hli] at this; cases this
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    -- a record past LISTEN whose accepted connection is open and not released
    left
    refine ⟨_, ?_, htakes⟩
    have hphase : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
      have := hm.phase_eq
      simp only [rowPhase, hst] at this
      rw [show proj (entries inc.log) = inc.proto from rfl, this]
      decide
    have hrel : releasedIn inc.log = false := by
      cases h : releasedIn inc.log with
      | false => rfl
      | true => rw [hm.release_orphaned.1 h] at horph; cases horph
    have hopen : openedPassively (entries inc.log) = true := hli
    simp only [kept, List.mem_flatMap]
    refine ⟨nm, List.mem_eraseDups.mpr hnm, ?_⟩
    unfold keptAt
    rw [hcur, haw]
    simp [hnotEnded, hphase, hopen, hrel]

/-- The form the cookie steps read: with no record in LISTEN taking the pair, the row
`persistent_listener_slot` finds is a port the host keeps (`kept`). -/
theorem persistent_slot_kept_of_no_listener {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookies : Option Cookie.Tag}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends)
    (noListener : ∀ lw ∈ (held cs (toHostLog l)).listening, ¬ lw.takes (endsToPair ends))
    {i : Usize} (slot : Tcp.persistent_listener_slot mem s net dp = ok (some i)) :
    ∃ k ∈ kept cs (toHostLog l), k.takes (endsToPair ends) := by
  rcases persistent_slot_kept hR hRows net sp dp ends hends slot with kept | ⟨lw, member, takes⟩
  · exact kept
  · exact absurd takes (noListener lw member)

end TcpLayerDispatch
