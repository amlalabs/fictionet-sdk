import MptcpEngineSpec.Satisfiable

namespace MptcpEngine.Interface.Satisfiable.Execution

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open MptcpSpec MptcpEngine MptcpEngine.Interface

def config : Config := { administratorNoChecksum := true }

def random : RandomSource := source 1 (fun _ => (7, 13))

def tuple : Tuple :=
  ⟨⟨.v4 [192, 0, 2, 1], 1234⟩, ⟨.v4 [192, 0, 2, 2], 443⟩⟩

def synAck : Segment :=
  { path := 0, tuple, syn := true, seq := 0, window := 100,
    options := [.capable (.synAckV1 ⟨false, false, 1⟩ 11)] }

def dataAck : Segment :=
  { path := 0, tuple, window := 100,
    options := [.dss { dataAck := some (.long (wire 7 1)) }] }

def sendByte : Dispatch :=
  { path := 0, dsn := 1, ssn := 1, count := 1, mappingLength := 1 }

def peerByte : Segment :=
  { path := 0, tuple, subAck := 2, window := 100, data := [43],
    options := [.dss {
      dataAck := some (.long (wire 7 2)),
      mapping := some { dsn := .long (wire 11 1), ssn := 1, dataLevelLength := 1, checksum := none } }] }

def sendFin : Dispatch :=
  { path := 0, dsn := 2, ssn := 0, count := 0, mappingLength := 1, dataFin := true }

def peerFin : Segment :=
  { path := 0, tuple, seq := 2, subAck := 2, window := 100,
    options := [.dss {
      dataAck := some (.long (wire 7 3)), dataFin := true,
      mapping := some { dsn := .long (wire 11 2), ssn := 0, dataLevelLength := 1, checksum := none } }] }

/-- A concrete driver establishes MPTCP, sends and retransmits one byte,
receives one byte, exchanges DATA_FIN and services TIME-WAIT expiry. -/
def inputs : List (Nat × Input) :=
  [(0, .open tuple), (0, .packet synAck true), (0, .packet dataAck true),
   (0, .send [42]), (0, .dispatch sendByte), (1, .tick),
   (1, .dispatch sendByte), (1, .packet peerByte true), (1, .receive 1),
   (1, .close), (1, .dispatch sendFin), (1, .packet peerFin true),
   (1, .pathClosed 0), (1, .receive 1), (240001, .tick)]

/-- The state after a driver prefix, without expanding its later events. -/
noncomputable def stateAfter : Nat → State
  | 0 => Initial config []
  | n + 1 =>
    let command := inputs[n]?.getD (0, .drain)
    finish (act random { stateAfter n with now := command.1 } command.2)

theorem driver_step (n : Nat) :
    let command := inputs[n]?.getD (0, .drain)
    stateAfter (n + 1) = (impl 1).step random (stateAfter n) command.1 command.2 := rfl

noncomputable def beforePeer : State := stateAfter 7

theorem before_peer_now : beforePeer.now = 1 := rfl

theorem before_peer_fields :
    beforePeer.localKey = 7 ∧ beforePeer.peerKey = 11 ∧
    beforePeer.sndNxt = 2 ∧ beforePeer.rcvNxt = 1 ∧
    beforePeer.sendQueue = [42] ∧ beforePeer.sent.length = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def receivePath : Path :=
  { id := 0, tuple, phase := .established, sndNxt := 2,
    sndUna := 2, rcvNxt := 2, window := 100, connectionEdge := 102,
    dataAckSeen := true, opened := true }

def oldPath : Path := { receivePath with sndUna := 1, rcvNxt := 1, connectionEdge := 101 }

noncomputable def receiveState : State :=
  receiveAck { bufferSubflow beforePeer oldPath peerByte with dssSeen := true }
    peerByte (.long (wire 7 2))

theorem before_peer_path : getPath beforePeer 0 = some oldPath := by
  decide +kernel

def peerMapping : Mapping :=
  { dsn := .long (wire 11 1), ssn := 1, dataLevelLength := 1, checksum := none }

def byteDeclaration : Declared :=
  { path := 0, dsn := 1, ssn := 1, dataLevelLength := 1,
    dataFin := false, checksum := none, wide := true }

theorem byte_declaration : declaration receiveState peerByte peerMapping false = byteDeclaration := by
  decide +kernel

theorem receive_state_fields : receiveState.mappings = [] ∧ receiveState.delivered = 1 ∧
    receiveState.peerFin = none ∧ receiveState.rcvNxt = 1 ∧
    getPath receiveState 0 = some receivePath := by
  decide +kernel

theorem byte_mapping_valid : mappingValid receiveState peerByte
    (declaration receiveState peerByte peerMapping false) := by
  rw [byte_declaration]
  obtain ⟨hm, hd, hf, hr, hp⟩ := receive_state_fields
  simp [mappingValid, hm, hd, hf, hr, byteDeclaration, peerByte, mappingFits,
    Declared.dataLength, hp, receivePath]

structure ByteReady (s : State) : Prop where
  paths : s.paths = [receivePath]
  buffered : s.subHeld = [{ path := 0, offset := 1, byte := 43 }]
  held : s.held = []
  peerFin : s.peerFin = none
  delivered : s.delivered = 1
  receiveNext : s.rcvNxt = 1
  receiveEdge : 1 < s.receiveEdge
  finAcknowledged : s.finAcknowledged = false
  infinite : s.receivedInfinite = false
  sendQueue : s.sendQueue = []
  receiveBuffer : 0 < s.config.receiveBuffer

theorem receive_state_ready : ByteReady receiveState := by
  constructor <;> decide +kernel

#print axioms before_peer_fields
#print axioms driver_step
#print axioms before_peer_now
#print axioms before_peer_path
#print axioms byte_declaration
#print axioms receive_state_fields
#print axioms byte_mapping_valid
#print axioms receive_state_ready

end MptcpEngine.Interface.Satisfiable.Execution
