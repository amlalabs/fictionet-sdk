import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.RowKept.Arrive.Reset
import TcpLayer.Effect.RowKept.User.AcceptSyn
import TcpLayer.Effect.RowKept.User.AcceptSynWithMtu

/-! # `listen_with_mtu` keeps its row (`RowKept`)

A run of `listen_with_mtu` on the row `self` answers a row `r` with
`RowKept r self`, read through `listen_with_mtu_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.listen_with_mtu»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize}
    {mss : Option Std.U16}
    {window_scale : Option Std.U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg}
    {ends : conn.Ends}
    {now : Std.U64}
    {mtu : Std.U32}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.listen_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key mss window_scale sack_permitted seg ends now mtu = ok (x0, r))
    (listening : self.incarnation.state = .Listen) (takes : seat.takes) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  rw [_root_.TcpEffect.listen_with_mtu_eq] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact .same rfl rfl rfl
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact .same rfl rfl rfl
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  case isFalse => obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact .same rfl rfl rfl
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact .same rfl rfl rfl
  obtain ⟨seated, accepted, h⟩ := Library.bind_ok_inv h
  obtain ⟨i, stamped, h⟩ := Library.bind_ok_inv h
  have kept : RowKept coreconvertAsMutESliceRunInst seat { seated with incarnation := i } self := by
    have accepted := «fictionet_layer_tcp.user.Conn.accept_syn_with_mtu» (seat := seat) accepted listening takes
    split at stamped
    · obtain ⟨_, -, stamped⟩ := Library.bind_ok_inv stamped
      obtain rfl := Library.ok_inj stamped; exact accepted.written rfl rfl rfl
    · obtain rfl := Library.ok_inj stamped; exact accepted.written rfl rfl rfl
  split at h
  · obtain ⟨_, reset, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact («fictionet_layer_tcp.arrive.Conn.reset» reset).trans kept
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact kept

end TcpRowKept
