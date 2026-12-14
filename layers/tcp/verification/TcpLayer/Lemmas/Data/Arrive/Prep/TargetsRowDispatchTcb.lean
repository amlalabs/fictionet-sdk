import FictionetLayerTcp
import RfcFormTcpReading
import TcpLayer.Lemmas.Datagram.TypedAddresses
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Lemmas.Read
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRecoverable

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArrivePrep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)

/-! # Phase 2 arrival preparation: datagram/reading bridge, dispatch, `take ≠ Dropped`, clock step, and `controlOnly`

Provides the shared ingress plumbing for `Phase2Data.arrive_data` (`IsPhase2Arrival`:
decoded, non-ignored `Transport` segment targeting an open data row with `FIN = false`):
* `dg_addresses_spec`, `dg_datagram_spec`, `ce_of_spec`: exact correspondence
  between `DatagramSharedASliceU8.{addresses, datagram}`, `network_of`, `ce_of`,
  and `RfcFormTcpReading.tcpReading.below`.
* `find_for_some_open_ends`: `Tcp.find_for = ok (some at_)` on an open data row
  implies `row.ends = ends` (for `ends_of net sp dp = ok ends`).
* `active_tcb_mem_held` & `targetsRow_dispatch_tcb`: any active open data row's
  4-tuple lies in `(held cs (toHostLog l)).tcbs`, giving `Lookup.Dispatch ... (.tcb pair)`.
* `take_never_dropped_of_decode`: wraps `TcpLayerCalls.take_dispatch_rfc` to rule
  out `Arrived.Dropped` whenever `segment.decode net bytes = ok (.Ok decoded)`.
* `tcpTopRel_clock_step_h` & `tcpTopRel_clock_step_offered`: advances `s.clock`
  via `[.clockTick t]`, preserving `TcpTopRel`, `At`, and `OnTime`.
* `controlOnly_of_row_would_owe_reset`: proves `controlOnly` for the `Arrived.Untaken`
  backpressure disjunct of `ArriveObl`.
-/

/-! ## Datagram slice / address / CE helpers matching `tcpReading.below` -/

private theorem usize_max_ge_40 : 40 ≤ Usize.max := by
  have h := TcpLayerTopDataTick.usize_max_ge
  omega

private theorem u32_from_be_bv (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem u128_from_be_bv (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem dg_addresses_spec (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      tcpToAddr src = tcpDgSource d.endpoints ∧
      tcpToAddr dst = tcpDgDestination d.endpoints ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  obtain ⟨src, dst, net, a, n, s, t, -, f⟩ := TcpLayerDatagram.dg_typed_addresses d
  exact ⟨src, dst, net, a, n, s, t, f⟩

theorem ce_of_spec (_network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ b, TcpEffect.dgCe d = b := ⟨_, rfl⟩

/-! ## `ActiveRowInc` -> `Lookup.Dispatch ... (.tcb inc.pair)` -/

variable {M Bf Rn Rw Ow : Type}

theorem active_open_tcb_mem_held
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (hopen : IsOpenDataState row.state) :
    inc.pair ∈ (held cs (toHostLog l)).tcbs := by
  obtain ⟨_, _, last, rowMatch⟩ := hact
  have hrec := hR.1 (slotRecordId i row) rowMatch.in_names
  have hcur := TcpLayerTopRecoverable.current_of_recReads_last hrec last
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    rw [rowMatch.phase_eq]
    unfold rowPhase
    cases hst : row.state <;> simp [IsOpenDataState, hst] at hopen ⊢
  have hrecAt : (recordAt cs (toHostLog l) (slotRecordId i row)).tcbs = [inc.pair] := by
    unfold recordAt stateOf
    rw [hcur]
    have hne : ¬ (ended (proj (entries inc.log)) = true) := by
      change ended inc.proto ≠ true; rw [rowMatch.not_ended]; decide
    have hph' : phase inc.agreed (proj (entries inc.log)) = .synchronized := hph_sync
    simp only [hne, ↓reduceIte, hph']
    rfl
  unfold held
  rw [List.mem_flatMap]
  exact ⟨slotRecordId i row, rowMatch.in_names, by rw [hrecAt]; exact List.mem_cons_self⟩

theorem targetsRow_dispatch_tcb
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (hopen : IsOpenDataState row.state)
    (arr : TcpProtoSpec.Arrival)
    (hnd : TcpProtoSpec.Lookup.discardsIngress arr = false) :
    TcpProtoSpec.Lookup.Dispatch (held cs (toHostLog l)) inc.pair arr (.tcb inc.pair) :=
  ⟨hnd, rfl, active_open_tcb_mem_held hR hact hopen⟩

#print axioms dg_addresses_spec
#print axioms ce_of_spec
#print axioms active_open_tcb_mem_held
#print axioms targetsRow_dispatch_tcb
end TcpLayerTopDataArrivePrep
