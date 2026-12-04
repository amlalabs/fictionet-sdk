import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard

/-! # Phase 1 (`Handshake`): the passive OPEN's listener rule

v2.2's `HostRules` keep at most one record listening on an overlapping binding
of a port (`awaitsOverlap`, both orders). A passive OPEN creates a new record
that listens on its binding, so the host log after it keeps that rule only if
no other record already listens on an overlapping binding.

`Conn::open_passive` runs after `Tcp.listen_conflicts(at, port, bound)`, which
refuses the OPEN with `PortInUse` when another LISTEN row on the port has a
bound that overlaps the new one. `passive_open_no_overlap` reads the host
rule off that check: every listening entry of a record is a LISTEN row's
binding (`listening_row`), and two such bindings overlap only on the same port
with overlapping bounds (`awaitsOverlap_rows`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenListen

variable {M Bf Rn Rw Ow : Type}

/-- With `listen_conflicts` false for the `Closed` slot `at_`, no record listens
on a binding that overlaps the passive OPEN's binding `(cb, lp)`, in either order. -/
theorem passive_open_no_overlap {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {lp : U16} {cb : conn.Bound}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row) (hcl : row.state = .Closed)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false)
    {nm' : Nat} {aw' : Lookup.Awaits AddressesRoutes.Address}
    (h : aw' ∈ (recordAt cs (toHostLog l) nm').listening) :
    let aw : Lookup.Awaits AddressesRoutes.Address :=
      ⟨boundToAddr cb, UInt16.ofNat lp.val, none⟩
    awaitsOverlap aw aw' = false ∧ awaitsOverlap aw' aw = false := by
  intro aw
  obtain ⟨j, r2, hs2, hl2, rfl⟩ := TcpLayerTopHandshakeSynRecvListenRules.listening_row hR hRows h
  have ⟨n_cnt, hcnt, _, hr1⟩ := hslot
  have hj : j ≠ at_ := by
    intro hj
    subst hj
    obtain ⟨_, _, -, hr2⟩ := hs2
    rw [hr1] at hr2
    obtain rfl : row = r2 := Option.some.inj (TcpLayerArrive.ok_inj hr2)
    rw [hcl] at hl2; cases hl2
  obtain ⟨b, hb, hiff⟩ :=
    TcpLayerTopHandshakeSpecs.listen_conflicts_spec laws.rows s n_cnt hcnt at_ lp cb
  rw [hconf] at hb
  obtain rfl : false = b := TcpLayerArrive.ok_inj hb
  constructor
  · cases hov : awaitsOverlap aw ⟨boundToAddr r2.bound, UInt16.ofNat r2.ends.local_port.val, none⟩ with
    | false => rfl
    | true =>
      obtain ⟨hp, hbo⟩ := TcpLayerTopHandshakeSynRecvSettle.awaitsOverlap_rows _ _ _ _ hov
      rw [TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_symm] at hbo
      exact absurd (hiff.mpr ⟨j, r2, hj, hs2, hl2, hp.symm, hbo⟩) Bool.false_ne_true
  · cases hov : awaitsOverlap ⟨boundToAddr r2.bound, UInt16.ofNat r2.ends.local_port.val, none⟩ aw with
    | false => rfl
    | true =>
      obtain ⟨hp, hbo⟩ := TcpLayerTopHandshakeSynRecvSettle.awaitsOverlap_rows _ _ _ _ hov
      exact absurd (hiff.mpr ⟨j, r2, hj, hs2, hl2, hp, hbo⟩) Bool.false_ne_true

end TcpLayerTopHandshakeOpenListen
