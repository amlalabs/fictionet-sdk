import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeConnOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-- `accept_syn` clears the persist probe position, which a LISTEN row already holds clear. -/
theorem accept_syn_with_mtu_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (mtu : U32) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack seg ends now mtu = ok c')
    (far : c.retrans.probe_at = seq.FAR) :
    c'.retrans.probe_at = c.retrans.probe_at :=
  (accept_syn_with_mtu_retrans_and_repair bR bM eR eM lw c c' mss ws sack seg ends now mtu listen run).2.1.trans
    far.symm

theorem accept_syn_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c')
    (far : c.retrans.probe_at = seq.FAR) :
    c'.retrans.probe_at = c.retrans.probe_at :=
  accept_syn_with_mtu_probe_at (mtu := 0#u32) bR bM eR eM lw c c' mss ws sack seg ends now listen run far

end TcpLayerTopHandshakeListenSynTrace
