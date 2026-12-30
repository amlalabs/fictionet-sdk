import TcpLayer.Top.Calls.DialsNumbered

/-! # The number that the clock gives a dial

`clockNumber` for two sockets and a time, and the row of a dial that has its number (`NumberedAs.clockNumber`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Bf Rn : Type} {key : Std.Array U8 32#usize}
  {row : conn.Conn Bf Rn} {pair : Lookup.Pair Address}

/-- "ISN = M + F(localip, localport, remoteip, remoteport, secretkey)", where M is the 4 microsecond timer (RFC 9293
3.4.1), for a dial between the sockets of `pair` to which the clock gave its number at `time`. -/
noncomputable def clockNumber (key : Std.Array U8 32#usize) (pair : Lookup.Pair Address) (time : Nat) : Option UInt32 :=
  (network pair).map fun net =>
    .ofNat (time / isnMicrosPerCount + tcpIsnOffset key net pair.localSocket.port pair.remoteSocket.port)

theorem NumberedAs.clockNumber {seq : UInt32} (numbered : NumberedAs key row pair seq) :
    clockNumber key pair row.incarnation.isn_chosen_at.val = some seq := by
  obtain ⟨-, rfl, clock, rfl⟩ := numbered
  unfold FreshIssSelected at clock
  rw [clock]
  unfold TcpTop.clockNumber endsToPair network
  cases row.incarnation.ends.network <;> rfl

end TcpTop
