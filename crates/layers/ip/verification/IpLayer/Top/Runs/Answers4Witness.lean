import IpLayer.Top.Runs.Answers4

/-! Three messages that answer a packet, and the same three with one octet of the packet's changed. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop.Answers4Witness

/-- An Echo Request from 10.0.1.9 to 10.0.1.1, and the reply to it. -/
def request : List UInt8 :=
  [0x45, 0, 0, 28, 0, 7, 0, 0, 64, 1, 0, 0, 10, 0, 1, 9, 10, 0, 1, 1, 8, 0, 0, 0, 0x12, 0x34, 0x56, 0x78]

def reply (last : UInt8) : List UInt8 :=
  [0x45, 0, 0, 28, 0, 0, 0x40, 0, 64, 1, 0, 0, 10, 0, 1, 1, 10, 0, 1, 9, 0, 0, 0, 0, 0x12, 0x34, 0x56, last]

/-- A UDP datagram from 10.0.1.9, and the Port Unreachable about it. -/
def datagram : List UInt8 :=
  [0x45, 0, 0, 28, 0, 2, 0, 0, 64, 17, 0, 0, 10, 0, 1, 9, 10, 0, 1, 1, 0, 53, 27, 88, 0, 8, 0, 0]

def unreachable (identification : UInt8) : List UInt8 :=
  [0x45, 0, 0, 56, 0, 0, 0x40, 0, 64, 1, 0, 0, 10, 0, 1, 1, 10, 0, 1, 9, 3, 3, 0, 0, 0, 0, 0, 0,
    0x45, 0, 0, 28, 0, identification, 0, 0, 64, 17, 0, 0, 10, 0, 1, 9, 10, 0, 1, 1, 0, 53, 27, 88, 0, 8, 0, 0]

/-- The first fragment of a longer reply. -/
def firstFragment (last : UInt8) : List UInt8 :=
  [0x45, 0, 0, 28, 0, 0, 0x20, 0, 64, 1, 0, 0, 10, 0, 1, 1, 10, 0, 1, 9, 0, 0, 0, 0, 0x12, 0x34, 0x56, last]

example : Answers4 request (reply 0x78) := by unfold Answers4 Message4; decide
example : ¬ Answers4 request (reply 0x79) := by unfold Answers4 Message4; decide
example : Answers4 request (firstFragment 0x78) := by unfold Answers4 Message4; decide
example : ¬ Answers4 request (firstFragment 0x79) := by unfold Answers4 Message4; decide
example : Answers4 datagram (unreachable 2) := by unfold Answers4 Message4; decide
example : ¬ Answers4 datagram (unreachable 3) := by unfold Answers4 Message4; decide

end IpLayerTop.Answers4Witness
