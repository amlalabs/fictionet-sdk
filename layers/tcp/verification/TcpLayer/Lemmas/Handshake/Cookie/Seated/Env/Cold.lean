import TcpLayer.Lemmas.Handshake.Cookie.Seated.Accepted

/-!
# The seated row's cold-side facts

* `Run.seatedCold`: the seated row's cold mask is sound (the accepted row's,
  which the seat and the <SYN,ACK> mark leave alone).
* `Run.seatedNever`: the seated row never paced an invalid ACK
  (`invalid_ack_at` = FAR: `start_sending` reset `recv_cold`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

theorem Run.seatedCold
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    ColdMaskSound (TcpEffect.cookieSynAckSent seatedRow sent eff) := by
  obtain ⟨start, -, -, heq⟩ := run.closed
  rw [heq]
  exact run.acceptedFacts.facts.coldMask

theorem Run.seatedNever
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.recv_cold.invalid_ack_at = seq.FAR := by
  obtain ⟨start, -, -, heq⟩ := run.closed
  rw [heq]
  exact run.acceptedFacts.invalidAck

#print axioms Run.seatedCold
#print axioms Run.seatedNever

end TcpLayerCookieSeatedPremises
