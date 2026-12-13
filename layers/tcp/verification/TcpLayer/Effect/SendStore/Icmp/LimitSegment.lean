import TcpLayer.Effect.SendStore.Icmp.PathMtu
import Library

/-! # Send buffer storage after applying a TCP segment limit -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

private theorem lower_send_mss_storage {B E : Type}
    {bRef : core.convert.AsRef B (Slice U8)} {bMut : core.convert.AsMut B (Slice U8)}
    {eRef : core.convert.AsRef E (Slice assemble.Run)} {eMut : core.convert.AsMut E (Slice assemble.Run)}
    {before after : conn.Conn B E} {mss options : U64}
    (run : icmp.Conn.lower_send_mss bRef bMut eRef eMut before mss options = ok after) :
    after.send_buffer.storage = before.send_buffer.storage := by
  unfold icmp.Conn.lower_send_mss at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  change (if _ then _ else _) = ok _ at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    change (if _ then _ else _) = ok _ at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact (congrArg (fun r => r.send_buffer.storage) (Library.ok_inj run)).symm
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact (congrArg (fun r => r.send_buffer.storage) (Library.ok_inj run)).symm
      · exact (congrArg (fun r => r.send_buffer.storage) (Library.ok_inj run)).symm
  · exact (congrArg (fun r => r.send_buffer.storage) (Library.ok_inj run)).symm

/-- Applying either kind of segment limit preserves the original send
buffer, including when the congestion state is updated. -/
theorem limit_segment_storage {B E : Type}
    {bRef : core.convert.AsRef B (Slice U8)} {bMut : core.convert.AsMut B (Slice U8)}
    {eRef : core.convert.AsRef E (Slice assemble.Run)} {eMut : core.convert.AsMut E (Slice assemble.Run)}
    {before after : conn.Conn B E} {limit : icmp.Limit} {total header : U16}
    (run : icmp.Conn.limit_segment bRef bMut eRef eMut before limit total header = ok after) :
    after.send_buffer.storage = before.send_buffer.storage := by
  unfold icmp.Conn.limit_segment at run
  cases limit with
  | PathMtu mtu => exact «fictionet_layer_tcp.icmp.Conn.path_mtu» run
  | Segment bound =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact (congrArg (fun r => r.send_buffer.storage) (Library.ok_inj run)).symm
    · obtain ⟨⟨stamps, options⟩, _, run⟩ := Library.bind_ok_inv run
      let staged : conn.Conn B E :=
        { before with incarnation := { before.incarnation with
          agreed := { before.incarnation.agreed with stamps := stamps } } }
      change icmp.Conn.lower_send_mss bRef bMut eRef eMut staged _ options = ok after at run
      exact lower_send_mss_storage (before := staged) run

end TcpSendStore

