import TcpLayer.Inv.TopInv.ListenerDiffserv
import TcpLayer.Lemmas.HandshakeStays.Ack

/-! # Before a connection is synchronized its Diffserv field is its listener's -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerHandshakeStays

theorem listenerDiffserv_of_unsynchronized {M : Type} (tr : List (Entry M))
    (before : phase anyAgreed (proj tr) ≠ .synchronized) :
    listenerDiffserv tr = diffservNow tcpEndpointConfig tr := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    rw [SendStream.proj_append] at before
    have earlier : phase anyAgreed (proj tr) ≠ .synchronized := fun synced => before (synchronized_append synced _)
    rw [listenerDiffserv_snoc, ih earlier]
    unfold diffservNow settingsNow listenerSet
    rw [Settings.read_append]
    split
    · rw [ite_eq_right earlier]; rfl
    · cases e with
      | user t call => cases call <;> first | rfl | (rename_i other; exact (other _ _ rfl).elim)
      | _ => rfl

end TcpLayerHandshakeStays
