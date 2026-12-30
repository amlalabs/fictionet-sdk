import RfcFormTcpHost

import RfcFormTcpHost.Facts4
/-! # Fixtures for the TCP `rfc-form` witnesses -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Concrete test fixtures -/

def addr1 : AddressesRoutes.Address := .v4 0x0a000001#32
def addr2 : AddressesRoutes.Address := .v4 0x0a000002#32

theorem addr1_ne_addr2 : addr1 ≠ addr2 := by decide

def p1 : Pair AddressesRoutes.Address :=
  ⟨⟨addr1, 12345⟩, ⟨addr2, 80⟩⟩

def p2 : Pair AddressesRoutes.Address :=
  ⟨⟨addr1, 12346⟩, ⟨addr2, 80⟩⟩

theorem p1_ne_p2 : p1 ≠ p2 := by decide

def net12 : Network := exNet

theorem network_p1 : network p1 = some net12 := rfl
theorem network_p2 : network p2 = some net12 := rfl

private def rtoStd : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }

def ecfg : EndpointConfig where
  rto := rtoStd
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .count 3
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

theorem ecfg_valid : ecfg.Valid := by
  unfold EndpointConfig.Valid ecfg rtoStd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ h; cases h
  · intro n h; cases h; decide
  · intro n h; cases h; decide
  · intro r2 h; cases h; trivial
  · intro r2 h; cases h; trivial
  · intro ms h; cases h; decide
  · intro n h; cases h
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def sendMore1 : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none,
    localAddress := addr1 }

def recvMore1 : RecvMore :=
  { localAddress := addr1, ipOptions := [], diffserv := 0 }

/-- Valid wire `<SYN>` for `p1` (`12345 → 80`, `t = 1`), reusing `exWireSend`. -/
def syn1Tx : Tx := exWireSend

/-- Valid wire `<SYN>` for `p1` at `t = 2` (same bytes/segment, timestamp `2`). -/
private def syn1At2Tx : Tx := { exWireSend with t := 2 }

/-- 20-byte IPv4 `<SYN>` for `p2` (`12346 → 80`, `seq = 1250`, the ISN clock at 2 ms (MUST-8), `window = 64240`)
with valid checksum over `net12`. -/
def syn2Raw : Bytes :=
  beBytes 2 12346 ++ beBytes 2 80 ++ beBytes 4 1250 ++ beBytes 4 0 ++
    [0x50, 0x02] ++ beBytes 2 64240 ++ [0x00, 0x00, 0x00, 0x00]

def syn2Cksum : Nat := computedChecksum net12 syn2Raw

def syn2Bytes : Bytes :=
  (syn2Raw.set 16 (UInt8.ofNat (syn2Cksum / 256))).set 17 (UInt8.ofNat (syn2Cksum % 256))

def syn2Seg : Segment :=
  { header := parseHeader syn2Bytes, options := [], data := [] }

def syn2Tx : Tx :=
  { t := 2
    bytes := syn2Bytes
    seg := syn2Seg
    ect := false
    dontFragment := true
    pathProbeLimit := none
    loc := { rcvWnd := 64240, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

def evOpenActive (p : Pair AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨some p, some (.active p.localSocket.port p.remoteSocket),
    .entry (.user t (.openActive (some p.localSocket.address) false none))⟩

/-- Active OPEN tagged with `pair := none` (specifically exercising `m1`). -/
def evOpenActiveNone (p : Pair AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨none, some (.active p.localSocket.port p.remoteSocket),
    .entry (.user t (.openActive (some p.localSocket.address) false none))⟩

def evSyn1 : Tagged Unit :=
  ⟨some p1, none, .entry (.sent syn1Tx sendMore1)⟩

def evSyn1At2 : Tagged Unit :=
  ⟨some p1, none, .entry (.sent syn1At2Tx sendMore1)⟩

def evSyn2 : Tagged Unit :=
  ⟨some p2, none, .entry (.sent syn2Tx sendMore1)⟩

def evOpenPassive (t : Nat) : Ev Unit :=
  .entry (.user t (.openPassive (some addr1)))

def passiveClosedEvs (t : Nat) : List (Ev Unit) :=
  [ .entry (.user t (.openPassive (some addr1)))
  , .entry (.user t .close)
  , .entry (.wire (.closed t .userClose)) ]

end R3Witnesses
end TcpProtoSpec
