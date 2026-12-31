import RfcFormUdp

/-! # Two sockets of different sizes

What `Sockets` says of a socket of 1,500 octets on port 68 and one of 9,000 on port 54, each case as UDP answers it. -/

set_option autoImplicit false

namespace Udp.Host.SocketsExamples

def small : ReceivePort := ⟨none, 68, none⟩
def large : ReceivePort := ⟨none, 54, none⟩

def two : Sockets := (Sockets.bind [{ octets := 1500 }, { octets := 9000 }] 0 small).bind 1 large

def from68 (source : Option Address) (destination : Address) : SendRequest :=
  { srcPort := 68, source, destination, dstPort := 67, data := [] }

def zero : Address := .v4 [0, 0, 0, 0] rfl
def broadcast : Address := .v4 [255, 255, 255, 255] rfl
def other : Address := .v4 [10, 0, 0, 2] rfl

end Udp.Host.SocketsExamples
