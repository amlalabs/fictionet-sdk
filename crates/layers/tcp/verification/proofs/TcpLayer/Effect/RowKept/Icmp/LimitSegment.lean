import TcpLayer.Effect.RowKept.Icmp.PathMtu
import Library

/-! # A TCP segment limit keeps its row (`RowKept`) -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

private theorem lower_send_mss_kept {B E : Type} {seat : Seat}
    {bRef : core.convert.AsRef B (Slice U8)} {bMut : core.convert.AsMut B (Slice U8)}
    {eRef : core.convert.AsRef E (Slice assemble.Run)} {eMut : core.convert.AsMut E (Slice assemble.Run)}
    {before after : conn.Conn B E} {mss options : U64}
    (run : icmp.Conn.lower_send_mss bRef bMut eRef eMut before mss options = ok after) :
    RowKept eMut seat after before := by
  unfold icmp.Conn.lower_send_mss at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  change (if _ then _ else _) = ok _ at run
  split at run
  · obtain ⟨⟨state, _⟩, read, run⟩ := Library.bind_ok_inv run
    have listens : state = .Listen → before.incarnation.state = .Listen := by state_by read
    have dials : state = .SynSent → before.incarnation.state = .SynSent := by state_by read
    have opening : state = .SynSent ∨ state = .SynReceived → Opening before := .imp dials (by state_by read)
    change (if _ then _ else _) = ok _ at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact Library.ok_inj run ▸ .same rfl rfl rfl (listens := listens) (dials := dials) (opening := opening)
        (lasts := fun _ => .same rfl opening)
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact Library.ok_inj run ▸ .same rfl rfl rfl (listens := listens) (dials := dials) (opening := opening)
          (lasts := fun _ => .same rfl opening)
      · exact Library.ok_inj run ▸ .same rfl rfl rfl (listens := listens) (dials := dials) (opening := opening)
          (lasts := fun _ => .same rfl opening)
  · exact Library.ok_inj run ▸ .same rfl rfl rfl

/-- Applying either kind of segment limit keeps the row,
including when the congestion state is updated. -/
theorem limit_segment_kept {B E : Type} {seat : Seat}
    {bRef : core.convert.AsRef B (Slice U8)} {bMut : core.convert.AsMut B (Slice U8)}
    {eRef : core.convert.AsRef E (Slice assemble.Run)} {eMut : core.convert.AsMut E (Slice assemble.Run)}
    {before after : conn.Conn B E} {limit : icmp.Limit} {total header : U16}
    (run : icmp.Conn.limit_segment bRef bMut eRef eMut before limit total header = ok after) :
    RowKept eMut seat after before := by
  unfold icmp.Conn.limit_segment at run
  cases limit with
  | PathMtu mtu => exact «fictionet_layer_tcp.icmp.Conn.path_mtu» run
  | Segment bound =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact Library.ok_inj run ▸ .same rfl rfl rfl
    · obtain ⟨⟨stamps, options⟩, _, run⟩ := Library.bind_ok_inv run
      let staged : conn.Conn B E :=
        { before with incarnation := { before.incarnation with
          agreed := { before.incarnation.agreed with stamps := stamps } } }
      change icmp.Conn.lower_send_mss bRef bMut eRef eMut staged _ options = ok after at run
      exact (lower_send_mss_kept (before := staged) run).trans (.same rfl rfl rfl)

end TcpRowKept
