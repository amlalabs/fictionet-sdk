import RfcFormTcpR3Fixtures
import StackProofs.Acceptance.Rules
import TcpProtoSpec.EndpointSatisfiable

/-! # What the host of the written records chose, and what the handshake of its connection agreed -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses
open TcpProtoSpec.Satisfiable (lp rp)

set_option autoImplicit false

namespace StackAccept.HeldBack

abbrev Msg := fictionet_interface_datagrams.IcmpMessage

/-- The peer's MSS, no scaling and no timestamps. -/
def agreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

/-- The secret of the host, and its part of the initial sequence numbers: the one of this connection is 1000. -/
def key : Secret := Std.Array.repeat 32#usize 0#u8
def isn (secret : Secret) (net : Network) (from_ to_ : UInt16) : Nat :=
  if secret = key ∧ net = exNet ∧ from_ = lp ∧ to_ = rp then 750 else 0

def offsets : Offsets where
  isn := isn
  timestamp _ _ _ _ := 0
  cookie _ _ _ _ _ := 0
  udpPort _ _ := {}
  option vs := vs.headD 0
  option_mem _ _ := List.mem_cons_self

/-- What the host chose, for a connection with a receive buffer of 65,535 octets on a device with the packet size `mtu`. -/
def host (secret : Secret) : LocalConfig where
  initialPathLimit := 1480
  initialIpv6PathLimit := some 1460
  mmsR := 1480
  rcvBuff := 65535
  rcvShiftWanted := 0
  clock := { ticks := id, offset := 0 }
  tsOffset _ _ _ := 0
  isnClock := fun t => t / 4
  isnOffset := isn secret
  rfc5961Rst := true
  rfc5961Syn := true
  rfc5961Ack := true
  maxSndWndCap := none
  boundAckByAcknowledged := true
  checkSynSentTsEcho := true
  ackThrottle := true
  rfc6191 := true
  dropListenSynFin := true
  keepAliveAbortRst := true
  acceptWindowOverlap := true
  acceptRightEdgeEmpty := true
  invalidAckPaceMs := some 500
  delayedPathMtuRetry := true

end StackAccept.HeldBack
