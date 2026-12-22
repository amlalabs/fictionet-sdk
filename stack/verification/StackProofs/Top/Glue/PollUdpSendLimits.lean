import FictionetStack.Groups.sockets_udp_calls_ends_of
import FictionetStack.Groups.sockets_udp_calls_unheld
import FictionetStack.Groups.sockets_udp_calls_path_limits
import Library

/-! # The most octets a UDP send may have

`limits_to` gives the two limits a send is held to: the interface's own, and under `Do` the remote's
family lowered to what the path is known to take. They are never above the interface's own, so a send
that passes them passes those too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- `path_limits`, exactly: the remote's family is held to the path MTU without its IP header, the
other family's limit stays. -/
theorem path_limits_eq {R MB : Usize} (stack : Stack R MB) (remote : addresses.Address) (limits : Usize × Usize) :
    sockets.udp_calls.path_limits stack remote limits = (do
      let mtu ← Stack.path_mtu stack remote
      match remote with
      | .V4 _ => do
        let most ← sockets.udp.payload_max
          (core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) fictionet_layer_ip.v4.HEADER) LENGTH4_MAX
        ok (if most < limits.1 then most else limits.1, limits.2)
      | .V6 _ => do
        let most ← sockets.udp.payload_max
          (core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) fictionet_layer_ip.v6.HEADER) LENGTH6_MAX
        ok (limits.1, if most < limits.2 then most else limits.2)) := by
  obtain ⟨l4, l6⟩ := limits
  unfold sockets.udp_calls.path_limits
  refine congrArg (Bind.bind (Stack.path_mtu stack remote)) (funext fun mtu => ?_)
  simp only [lift, Std.bind_ok]
  cases remote <;> dsimp only <;> refine congrArg (Bind.bind (sockets.udp.payload_max _ _)) (funext fun most => ?_) <;>
    (simp only [uncurry_apply_pair]; split <;> rfl)

private theorem payload_max_returns (size most : Usize) : ∃ r, sockets.udp.payload_max size most = ok r := by
  unfold sockets.udp.payload_max
  by_cases zero : size = 0#usize
  · simp [zero]
  · by_cases less : size < most <;> simp [zero, less]

theorem path_limits_le {R MB : Usize} {stack : Stack R MB} {remote : addresses.Address} {limits found : Usize × Usize}
    (run : sockets.udp_calls.path_limits stack remote limits = ok found) :
    found.1 ≤ limits.1 ∧ found.2 ≤ limits.2 := by
  rw [path_limits_eq] at run
  obtain ⟨mtu, _, run⟩ := Library.bind_ok_inv run
  cases remote <;> obtain ⟨most, _, run⟩ := Library.bind_ok_inv run <;> obtain rfl := Library.ok_inj run <;>
    dsimp only <;> split <;> constructor <;> scalar_tac

theorem path_limits_returns {R MB : Usize} {stack : Stack R MB} {remote : addresses.Address}
    (path : ∃ mtu, Stack.path_mtu stack remote = ok mtu) (limits : Usize × Usize) :
    ∃ found, sockets.udp_calls.path_limits stack remote limits = ok found := by
  obtain ⟨mtu, path⟩ := path
  rw [path_limits_eq, path, Std.bind_ok]
  cases remote <;> dsimp only
  all_goals
    obtain ⟨most, run⟩ := payload_max_returns (core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) _) _
    rw [run, Std.bind_ok]
    exact ⟨_, rfl⟩

section Sockets

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A socket that does not ask for `Do` is held to the interface's own limits. -/
theorem limits_to_of_not_do {R MB : Usize} (table : UdpSocks) (stack : Stack R MB)
    {mode : fictionet_interface_datagrams.DfMode} (other : mode ≠ .Do) (remote : addresses.Address) :
    sockets.udp_calls.UdpSockets.limits_to udp table stack mode remote =
      ok (table.payload4_max, table.payload6_max) := by
  cases mode with
  | Do => exact absurd rfl other
  | Want | Dont => rfl

theorem limits_to_do {R MB : Usize} (table : UdpSocks) (stack : Stack R MB) (remote : addresses.Address) :
    sockets.udp_calls.UdpSockets.limits_to udp table stack .Do remote =
      sockets.udp_calls.path_limits stack remote (table.payload4_max, table.payload6_max) := rfl

theorem limits_to_le {R MB : Usize} {table : UdpSocks} {stack : Stack R MB}
    {mode : fictionet_interface_datagrams.DfMode} {remote : addresses.Address} {limits : Usize × Usize}
    (run : sockets.udp_calls.UdpSockets.limits_to udp table stack mode remote = ok limits) :
    limits.1 ≤ table.payload4_max ∧ limits.2 ≤ table.payload6_max := by
  cases mode with
  | Do => exact path_limits_le (limits := (table.payload4_max, table.payload6_max)) run
  | Want | Dont =>
    obtain rfl := Library.ok_inj run
    constructor <;> scalar_tac

theorem limits_to_returns {R MB : Usize} (table : UdpSocks) {stack : Stack R MB}
    (mode : fictionet_interface_datagrams.DfMode) {remote : addresses.Address}
    (path : ∃ mtu, Stack.path_mtu stack remote = ok mtu) :
    ∃ limits, sockets.udp_calls.UdpSockets.limits_to udp table stack mode remote = ok limits := by
  cases mode with
  | Do => exact path_limits_returns path _
  | Want | Dont => exact ⟨_, rfl⟩

end Sockets

section Ends

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- A send that `ends_of` takes under two limits, it takes the same way under larger ones. -/
theorem ends_of_mono {row : Socket M P} {to_ : sockets.udp.UdpTo} {size : Usize} {small large : Usize × Usize}
    (le : small.1 ≤ large.1 ∧ small.2 ≤ large.2)
    {ends : addresses.Address × addresses.Address × SourceCheck}
    (run : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size small = ok (.Ok ends)) :
    sockets.udp_calls.ends_of refM mutM refP mutP row to_ size large = ok (.Ok ends) := by
  obtain ⟨s4, s6⟩ := small
  obtain ⟨l4, l6⟩ := large
  obtain ⟨le4, le6⟩ := le
  dsimp only at le4 le6
  unfold sockets.udp_calls.ends_of at run ⊢
  by_cases ports : (row.port = 0#u16 || to_.remote.port = 0#u16) = true
  · rw [ite_eq_left ports] at run
    cases Library.ok_inj run
  rw [ite_eq_right ports] at run ⊢
  cases remote : to_.remote.address with
  | V4 r | V6 r =>
    simp only [remote, lift, Std.bind_ok] at run ⊢
    split at run
    · cases Library.ok_inj run
    rename_i nonzero
    rw [ite_eq_right nonzero]
    simp only [uncurry_apply_pair] at run ⊢
    split at run
    · cases Library.ok_inj run
    rename_i fits
    rw [ite_eq_right (by scalar_tac)]
    exact run

/-- The addresses and the source check native code finds for a datagram of `len` octets to `to_` from
`row`, whose entry has the DF mode `mode`, under the limits it finds for that remote. -/
abbrev udpSendEnds {UM UE U Q Rows Addr : Type} (udp : sockets.UdpMemory UM UE U Q Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U Q Rows Addr) {R MB : Usize} (stack : Stack R MB)
    (mode : fictionet_interface_datagrams.DfMode) (row : Socket U Q) (to_ : sockets.udp.UdpTo) (len : Usize) :
    Result (core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError) := do
  let limits ← sockets.udp_calls.UdpSockets.limits_to udp table stack mode to_.remote.address
  sockets.udp_calls.ends_of
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst row to_ len limits

/-- The limits native code found, and what `ends_of` answered under them. The table may differ in its
entries, which are not read. -/
theorem udpSendEnds_of {UM UE U Q Rows Addr : Type} {udp : sockets.UdpMemory UM UE U Q Rows Addr}
    {table : sockets.udp.UdpSockets UM UE U Q Rows Addr} {entries : UE} {R MB : Usize} {stack : Stack R MB}
    {mode : fictionet_interface_datagrams.DfMode} {row : Socket U Q} {to_ : sockets.udp.UdpTo} {len : Usize}
    {limits : Usize × Usize}
    {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}
    (found : sockets.udp_calls.UdpSockets.limits_to udp { table with entries := entries } stack mode
      to_.remote.address = ok limits)
    (run : sockets.udp_calls.ends_of
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst row to_ len limits = ok answer) :
    udpSendEnds udp table stack mode row to_ len = ok answer := by
  have same : sockets.udp_calls.UdpSockets.limits_to udp table stack mode to_.remote.address = ok limits := by
    cases mode <;> exact found
  unfold udpSendEnds
  rw [same, Std.bind_ok]
  exact run

/-- A send taken under the limits native code finds is taken the same way under the table's own. -/
theorem udpSendEnds_taken {UM UE U Q Rows Addr : Type} {udp : sockets.UdpMemory UM UE U Q Rows Addr}
    {table : sockets.udp.UdpSockets UM UE U Q Rows Addr} {R MB : Usize} {stack : Stack R MB}
    {mode : fictionet_interface_datagrams.DfMode} {row : Socket U Q} {to_ : sockets.udp.UdpTo} {len : Usize}
    {ends : addresses.Address × addresses.Address × SourceCheck}
    (run : udpSendEnds udp table stack mode row to_ len = ok (.Ok ends)) :
    sockets.udp_calls.ends_of
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst row to_ len
      (table.payload4_max, table.payload6_max) = ok (.Ok ends) := by
  obtain ⟨limits, found, run⟩ := Library.bind_ok_inv run
  exact ends_of_mono (limits_to_le found) run

end Ends

end StackGlue.Poll
