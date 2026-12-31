import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): an ICMP error no TCB holds (RFC 9293 §3.9.2.2)

When the native host finds no connection row for the pair an ICMP error
quotes, the error is set aside as `.unmatchedIcmp`, which `UnmatchedIcmpOk`
allows only when no TCB holds the pair in any reading of the host log.
`icmp_unmatched_of_no_slot` gives that from the invariant's reading, the
row table, and the log fact that every accepted active OPEN is its record's
first event (`OpenFirst`; a native active OPEN takes a fresh connection
name, `Conn::open_active`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveDispatch (recordAt_tcb mem_held_tcbs_iff)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpNoMatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Each record's last log in the invariant's reading has ended, is in
LISTEN with no protocol event, or holds its own pair as a TCB. -/
theorem canonical_last {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {c : Inc Msg} (last : (cs nm).getLast? = some c) :
    ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ Uniq.tcbsOf c = [c.pair] := by
  by_cases owns : ActiveRowOwns deviceMtu mem laws s l nm c
  · obtain ⟨i, row, slot, notClosed, id, rowMatch⟩ := owns
    cases hst : row.state with
    | Closed => exact (notClosed hst).elim
    | Listen =>
      obtain ⟨listens, -, empty, -⟩ := rowMatch.listen_sync hst
      exact Or.inr (Or.inl ⟨empty, listens⟩)
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
      | TimeWait =>
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      right; right
      have heldRow := recordAt_tcb hreads hrows slot hft
      rw [id] at heldRow
      have tcbs := Uniq.recordAt_tcbs (hreads.1 nm named) last
      rw [heldRow] at tcbs
      rw [← tcbs, ← rowMatch.pair_eq hft]
  · exact Or.inl (hrows.closed_inc_ended nm named c (List.mem_of_getLast? last) owns).1

/-- RFC 9293 §3.9.2.2 (MUST-54): when no row of the native table holds the
pair `p` as a TCB, no reading of the host log holds `p` as a TCB, so an ICMP
error quoting `p` may be set aside (`UnmatchedIcmpOk`). -/
theorem icmp_unmatched_of_no_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (openFirst : ∀ nm, Uniq.OpenFirst (subLog nm (toHostLog l)))
    {p : Lookup.Pair AddressesRoutes.Address}
    (noSlot : ∀ i row, SlotSome mem s i row → HasFourTuple row.state → endsToPair row.ends ≠ p) :
    ∀ cs', HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs' (tcpCookieTags cookieKey) →
      p ∉ (held cs' (toHostLog l)).tcbs := by
  intro cs' reads' held'
  obtain ⟨cs, hreads, hrows, -, -⟩ := hRel.witness
  have heldCs : p ∈ (held cs (toHostLog l)).tcbs := by
    simp only [held, List.mem_flatMap] at held' ⊢
    obtain ⟨nm, named, holds⟩ := held'
    rw [Uniq.recordAt_every_reading hreads reads'
      (fun nm named => ⟨hrows.reopen_no_syn_data nm named, hrows.listen_start_clean nm named⟩)
      openFirst
      (fun nm x logged t la b r op call opens => kept_activeOpen_local hRel.kept logged call opens)
      (fun nm named c last => canonical_last hreads hrows named last) named] at holds
    exact ⟨nm, named, holds⟩
  obtain ⟨i, row, slot, hft, pair⟩ := (mem_held_tcbs_iff hreads hrows p).mp heldCs
  exact noSlot i row slot hft pair

/-- `icmp_unmatched_of_no_slot` in the form `connection_spec` gives when no
row holds the quoted ends. -/
theorem icmp_unmatched_of_no_connection {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (openFirst : ∀ nm, Uniq.OpenFirst (subLog nm (toHostLog l)))
    {ends : conn.Ends}
    (noConnection : ∀ j r, SlotSome mem s j r → ¬ (HasFourTuple r.state ∧ r.ends = ends)) :
    ∀ cs', HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs' (tcpCookieTags cookieKey) →
      endsToPair ends ∉ (held cs' (toHostLog l)).tcbs :=
  icmp_unmatched_of_no_slot hRel openFirst fun i row slot hft pair =>
    noConnection i row slot ⟨hft, TcpLayerTopHandshakeOpen.endsToPair_inj pair⟩

#print axioms icmp_unmatched_of_no_slot
#print axioms icmp_unmatched_of_no_connection

end TcpLayerTopHandshakeIcmpNoMatch
