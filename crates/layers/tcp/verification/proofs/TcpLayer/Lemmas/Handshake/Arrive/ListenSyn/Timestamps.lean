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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveListenSyn: the listener's Timestamps settings across a passive open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

theorem listener_timestamp_of_row_readback {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (i : Usize) (row : conn.Conn Bf Rn)
    (selected : SlotSome mem s i row) (listen : row.state = .Listen)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (offer : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      row.settings.offer_timestamps = (Settings.read {} (entries inc.log)).timestamps) :
    row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId i row) := by
  obtain ⟨_, inc, latest, matched, _⟩ :=
    (rows.slot_wf i row selected).listener listen
  have current := current_of_active_row reads latest matched
  unfold tsForNewAt
  rw [current]
  exact offer inc matched

theorem passive_open_timestamp_defaults {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (row row' : conn.Conn B E) (port : U16) (bound : conn.Bound) (time : Nat) {generation : U64}
    (closed : row.state = .Closed)
    (run : user.Conn.open_passive bR bM eR eM row port bound generation = ok (.Ok (), row')) :
    row'.settings.offer_timestamps =
      (Settings.read {} ([.user time (.openPassive (boundToAddr bound))] : List (Entry Msg))).timestamps := by
  obtain ⟨_, actual, operation, completed, _, _⟩ :=
    TcpLayerTopHandshakeConnSpecs.open_passive_spec bR bM eR eM lw row port bound generation
  have output := (Prod.mk.inj (TcpLayerArrive.ok_inj (operation.symm.trans run))).2
  subst actual
  exact (completed closed).offer_timestamps

theorem listen_again_timestamp_from_history {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (agreed : Agreed) (history : List (Ev Msg))
    (run : arrive.Conn.listen_again bR bM eR eM row = ok row')
    (offer : row.settings.offer_timestamps = (Settings.read {} (entries history)).timestamps) :
    row'.settings.offer_timestamps = (Settings.read {} (entries (listenCarried agreed history))).timestamps := by
  obtain ⟨_, actual, _, actualRun, frame, _, _, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM row
  have output := TcpLayerArrive.ok_inj (actualRun.symm.trans run)
  rw [output] at frame
  rw [listenCarried_read _ agreed history, frame]
  exact offer

theorem accept_listener_timestamp_with_receive_with_mtu {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (laws : PoolProofs.Lawful bR bM) (row accepted : conn.Conn B E)
    (mss : Option U16) (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (history : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    (listens : row.state = .Listen)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss scale sack sg ends now mtu = ok accepted)
    (offer : row.settings.offer_timestamps = (Settings.read {} history).timestamps) :
    accepted.settings.offer_timestamps = (Settings.read {} (history ++ [.received rx more])).timestamps := by
  obtain ⟨_, _, settings, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
    bR bM eR eM laws row accepted mss scale sack sg ends now mtu listens run
  rw [settings, TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser {}
    history (.received rx more) (fun _ _ h => nomatch h)]
  exact offer

theorem accept_listener_timestamp_with_receive {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (laws : PoolProofs.Lawful bR bM) (row accepted : conn.Conn B E)
    (mss : Option U16) (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (history : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    (listens : row.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM row mss scale sack sg ends now = ok accepted)
    (offer : row.settings.offer_timestamps = (Settings.read {} history).timestamps) :
    accepted.settings.offer_timestamps = (Settings.read {} (history ++ [.received rx more])).timestamps :=
  accept_listener_timestamp_with_receive_with_mtu (mtu := 0#u32) bR bM eR eM laws row accepted mss scale sack sg ends now history rx more listens run offer

end TcpLayerTopHandshakeArriveListenSyn
