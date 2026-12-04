import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwListener

/-! # Phase 3 (close): the listener found after the TIME-WAIT timeout takes the segment

A TIME-WAIT arrival past its deadline closes the row in the actual tick. The
native receive then looks the segment up again and reaches a listener. These
proofs follow that actual writeback: the listener row is not ticked again, the
segment goes straight to `arrive_row_with`, and the host relation after the
timeout is the starting point. The cases are a reset owed for an ACK, an
accepted SYN, and the reset for a SYN whose MSS leaves no room.
-/

/-- The listener selected by `find_for` is the one the host dispatches the
arrival to, and it listens on the segment's destination port. (The same facts
as `TcpLayerTopHandshakeArrivalRoute.selected_listener_dispatch`, whose module
does not build on this base.) -/
theorem listener_dispatch {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {index : Usize} {row : conn.Conn Bf Rn}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (networkEq : network_of src dst = ok (some net))
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some index)) :
    row.ends.local_port = decoded.fields.destination_port ∧
    ∀ arr : HostForm.Arriving,
      arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
        ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn arr.arrival = false → discardsBroadcast arr.arrival = false →
      ∃ awaits, Lookup.Dispatch (held cs (toHostLog l)) arr.pair arr.arrival (.listen awaits) ∧
        Holds cs (toHostLog l) (slotRecordId index row) (.listen awaits) := by
  have oldRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows index = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨found, read, present, _⟩ := find_for_spec laws.rows s count counted net
    decoded.fields.source_port decoded.fields.destination_port
  rw [find] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨observed, slot, matching⟩ := present index rfl
  obtain ⟨_, _, _, readRow⟩ := slot
  rw [oldRead] at readRow
  obtain rfl := Option.some.inj (Result.ok_injective readRow)
  have listener : MatchesPeerListen row net decoded.fields.destination_port ∧
      ∀ j other, SlotSome mem s j other →
        ¬ MatchesPeerConn other net decoded.fields.source_port decoded.fields.destination_port := by
    rcases matching with active | listening
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, listens] at active)
    · exact listening
  refine ⟨listener.1.2.1, fun arr pair noSyn noGroup => ?_⟩
  let awaits : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have takes : awaits.takes arr.pair := by
    rw [pair]
    exact ((matchesPeerListen_iff_takes row src dst net _ _ networkEq).mp listener.1).2
  have free : arr.pair ∉ (held cs (toHostLog l)).tcbs := by
    intro heldTuple
    obtain ⟨j, other, slot, four, paired⟩ :=
      (mem_held_tcbs_iff reads rows arr.pair).mp heldTuple
    rw [pair] at paired
    exact listener.2 j other slot
      ((matchesPeerConn_iff_endsToPair other src dst net _ _ networkEq).mpr ⟨four, paired⟩)
  have listed : awaits ∈ (held cs (toHostLog l)).listening :=
    (mem_held_listening_iff reads rows awaits).mpr ⟨index, row, selected, listens, rfl⟩
  exact ⟨awaits, ⟨Bool.or_eq_false_iff.mpr ⟨noGroup, noSyn⟩, free, listed, takes⟩,
    congrArg Lookup.Records.listening (recordAt_listen reads rows selected listens)⟩

/-- The native ends of a received segment name the arrival's pair. -/
theorem ends_pair {net : fictionet_proto_tcp.segment.Network}
    {src dst : fictionet_core.addresses.Address} {sp dp : U16} {ends : conn.Ends}
    (network : network_of src dst = ok (some net))
    (endsRead : ends_of net sp dp = ok ends) :
    endsToPair ends = ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩ := by
  obtain ⟨checked, run, endsLocal, endsRemote, endsNet⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net sp dp
  obtain rfl := Result.ok_injective (run.symm.trans endsRead)
  cases src with
  | V4 a =>
    cases dst with
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst net
      simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
    | V6 _ => simp [network_of] at network
  | V6 a =>
    cases dst with
    | V4 _ => simp [network_of] at network
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst net
      simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]

/-- The listener reached after the timer close reads the arrival at the
actual clock: `arrive_row_with` on the stored listener is `listen` on the
listener at that clock. -/
theorem listener_row_reads {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network) (ce : Bool)
    (clock : U64) (ends : conn.Ends)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (listens : row.state = .Listen)
    (wakeFar : row.incarnation.timers.wake = seq.FAR) (rowClock : row.now.val ≤ clock.val) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock =
      listen bR bM eR eM { row with now := clock } key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted seg ends clock := by
  unfold arrive_row_with
  have bump : (if clock > row.now then (ok clock : Result U64) else ok row.now) = ok clock := by
    split
    · rfl
    · congr 1
      exact UScalar.eq_of_val_eq (Nat.le_antisymm rowClock (Nat.le_of_not_gt ‹_›))
  have wake : seq.reached row.incarnation.timers.wake clock = ok false := by
    rw [wakeFar]
    unfold seq.reached
    simp
  rw [bump, bind_ok, wake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    show row.incarnation.state = .Listen from listens, readEnds]

/-- Compose the timeout burst with the listener's own record. -/
theorem finish_after_listener {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s final : Tcp M Bf Rn Rw Ow} {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, final))
    (related : TcpTopRel mem laws config key final (l ++ events ++ suffix) (h ++ .below b :: answer .Done))
    (atTime : (tcpHostForm config.receive_bytes key).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val) :
    ArriveObl mem laws config key s l h now b := by
  refine ⟨.Done, final, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [← List.append_assoc] using related
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

/-- Every row's Timestamp offer setting is the latest one in its log (the
`settings_reads` row clause). -/
def OfferTimestampsRead {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) : Prop :=
  ∀ (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
    row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened

end TcpLayerTopCloseArriveTwListener
