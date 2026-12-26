import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveIcmpEnd

/-- ICMP and its path and congestion notices leave the retransmission estimate alone. -/
theorem rtoAfter_path_reduction (p : RtoProfile) (a : Agreed)
    (tr : List (Entry fictionet_interface_datagrams.IcmpMessage)) (t limit : Nat)
    (err : IcmpError fictionet_interface_datagrams.IcmpMessage) (current : Option CongestionVars) :
    rtoAfter p a (((tr ++ [.icmp t err]) ++ [.wire (.pathMtuReduced t limit)]) ++
      current.toList.map (Entry.congestion t)) = rtoAfter p a tr := by
  have path (log : List (Entry fictionet_interface_datagrams.IcmpMessage)) :
      rtoAfter p a (log ++ [.wire (.pathMtuReduced t limit)]) = rtoAfter p a log := by
    have quiet : TcpProtoSpec.Progress.Quiet (.pathMtuReduced t limit) := ⟨rfl, rfl⟩
    have same : established a (proj (log ++ [.wire (.pathMtuReduced t limit)])) =
        established a (proj log) := by
      rw [TcpLayerTopDataRfc.proj_append]
      change established a (proj log ++ [.pathMtuReduced t limit]) = _
      unfold established
      rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet]
    unfold rtoAfter
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [rtoStep]
    rw [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
    rfl
  have tail (log : List (Entry fictionet_interface_datagrams.IcmpMessage)) :
      rtoAfter p a (log ++ current.toList.map (Entry.congestion t)) = rtoAfter p a log := by
    cases current with
    | none => simp
    | some record =>
      exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl nofun nofun nofun
  rw [tail, path, TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral p a tr (.icmp t err)
    rfl nofun nofun nofun]

end TcpLayerTopHandshakeArriveIcmpEnd
