import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.UdpSourced
import FictionetStack.Groups.sockets_udp_UdpSendError
import FictionetStack.Groups.sockets_udp_calls_unheld
import FictionetStack.Groups.sockets_udp_calls_path_limits
import Library
import FictionetStack.Groups.sockets_udp_calls_limits_to
import FictionetStack.Groups.sockets_Use
import FictionetStack.Groups.sockets_udp_UdpSockets
import StackProofs.Effect.Stack.Sizes
import FictionetLayerUdp.Groups.fits

/-! # The most octets a UDP send may have

`limits_to` gives the two limits a send is held to: the interface's own, and under `Do` the remote's
family lowered to what the path is known to take. They are never above the interface's own, so a send
that passes them passes those too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- `path_limits`, exactly: the remote's family is held to the path MTU without its IP header, the
other family's limit stays. -/
theorem path_limits_eq {im : IpMemory} (stack : stackOn! lm im) (remote : addresses.Address) (limits : Usize × Usize) :
    sockets.udp_calls.path_limits lm.mem im.mem stack remote limits = (do
      let mtu ← Stack.path_mtu lm.mem im.mem stack remote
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
  refine congrArg (Bind.bind (Stack.path_mtu lm.mem im.mem stack remote)) (funext fun mtu => ?_)
  simp only [lift, Std.bind_ok]
  cases remote <;> dsimp only <;> refine congrArg (Bind.bind (sockets.udp.payload_max _ _)) (funext fun most => ?_) <;>
    (simp only [uncurry_apply_pair]; split <;> rfl)

/-- The most data octets of a datagram whose UDP length may be `size`, and by its Length field `most`. -/
def payloadMax (size most : Usize) : Usize := core.num.Usize.saturating_sub (if size < most then size else most) HEADER

theorem payload_max_eq (size most : Usize) : sockets.udp.payload_max size most = ok (payloadMax size most) := by
  unfold sockets.udp.payload_max payloadMax
  split <;> rw [Std.bind_ok]

theorem payloadMax_val (size most : Usize) : (payloadMax size most).val = min size.val most.val - 8 := by
  have header : HEADER.val = 8 := by unfold HEADER; rfl
  unfold payloadMax
  rw [Library.usize_saturating_sub_val, header]
  split <;> scalar_tac

theorem payload_max_spec (size most : Usize) :
    ∃ r, sockets.udp.payload_max size most = ok r ∧ r.val = min size.val most.val - 8 :=
  ⟨_, payload_max_eq size most, payloadMax_val size most⟩

theorem payload_max_val {size most r : Usize}
    (run : sockets.udp.payload_max size most = ok r) : r.val = min size.val most.val - 8 := by
  obtain ⟨r', run', hv⟩ := payload_max_spec size most
  obtain rfl := Library.ok_inj (run.symm.trans run')
  exact hv

theorem payload_max_eq_of_val {size most r : Usize}
    (hv : r.val = min size.val most.val - 8) :
    sockets.udp.payload_max size most = ok r := by
  obtain ⟨r', run', hv'⟩ := payload_max_spec size most
  have eq : r' = r := UScalar.eq_of_val_eq (hv'.trans hv.symm)
  exact eq ▸ run'

theorem payload_max_zero (most : Usize) :
    sockets.udp.payload_max 0#usize most = ok 0#usize :=
  payload_max_eq_of_val (by simp)

theorem payload_max_returns (size most : Usize) : ∃ r, sockets.udp.payload_max size most = ok r :=
  let ⟨r, hr, _⟩ := payload_max_spec size most; ⟨r, hr⟩

theorem path_limits_le {im : IpMemory} {stack : stackOn! lm im} {remote : addresses.Address} {limits found : Usize × Usize}
    (run : sockets.udp_calls.path_limits lm.mem im.mem stack remote limits = ok found) :
    found.1 ≤ limits.1 ∧ found.2 ≤ limits.2 := by
  rw [path_limits_eq] at run
  obtain ⟨mtu, _, run⟩ := Library.bind_ok_inv run
  cases remote <;> obtain ⟨most, _, run⟩ := Library.bind_ok_inv run <;> obtain rfl := Library.ok_inj run <;>
    dsimp only <;> split <;> constructor <;> scalar_tac

theorem path_limits_returns {im : IpMemory} {stack : stackOn! lm im} {remote : addresses.Address}
    (path : ∃ mtu, Stack.path_mtu lm.mem im.mem stack remote = ok mtu) (limits : Usize × Usize) :
    ∃ found, sockets.udp_calls.path_limits lm.mem im.mem stack remote limits = ok found := by
  obtain ⟨mtu, path⟩ := path
  rw [path_limits_eq, path, Std.bind_ok]
  cases remote <;> dsimp only
  all_goals
    obtain ⟨most, run⟩ := payload_max_returns (core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) _) _
    rw [run, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- The most data octets of a datagram (IPv4, IPv6) that the interface sends whole. -/
def udpLimits {im : IpMemory} (stack : stackOn! lm im) : Usize × Usize :=
  (payloadMax stack.sizes.1 LENGTH4_MAX, payloadMax stack.sizes.2 LENGTH6_MAX)

theorem limits_to_do {im : IpMemory} (stack : stackOn! lm im) (remote : addresses.Address) :
    sockets.udp_calls.limits_to lm.mem im.mem stack .Do remote = sockets.udp_calls.path_limits lm.mem im.mem stack remote (udpLimits stack) := by
  rcases sizes : stack.sizes with ⟨size4, size6⟩
  simp only [sockets.udp_calls.limits_to, StackEffect.sizes_eq, sizes, Std.bind_ok, uncurry_apply_pair, payload_max_eq,
    udpLimits]

/-- A socket that does not ask for `Do` is held to the interface's own limits. -/
theorem limits_to_of_not_do {im : IpMemory} (stack : stackOn! lm im) {mode : fictionet_interface_datagrams.DfMode}
    (other : mode ≠ .Do) (remote : addresses.Address) :
    sockets.udp_calls.limits_to lm.mem im.mem stack mode remote = ok (udpLimits stack) := by
  rcases sizes : stack.sizes with ⟨size4, size6⟩
  cases mode <;> first
    | exact absurd rfl other
    | simp only [sockets.udp_calls.limits_to, StackEffect.sizes_eq, sizes, Std.bind_ok, uncurry_apply_pair, payload_max_eq,
        udpLimits]

theorem limits_to_le {im : IpMemory} {stack : stackOn! lm im} {mode : fictionet_interface_datagrams.DfMode}
    {remote : addresses.Address} {limits : Usize × Usize}
    (run : sockets.udp_calls.limits_to lm.mem im.mem stack mode remote = ok limits) :
    limits.1 ≤ (udpLimits stack).1 ∧ limits.2 ≤ (udpLimits stack).2 := by
  by_cases asks : mode = .Do
  · subst asks
    exact path_limits_le ((limits_to_do stack remote).symm.trans run)
  · obtain rfl := Library.ok_inj ((limits_to_of_not_do stack asks remote).symm.trans run)
    exact ⟨le_refl _, le_refl _⟩

theorem limits_to_returns {im : IpMemory} {stack : stackOn! lm im} (mode : fictionet_interface_datagrams.DfMode)
    {remote : addresses.Address} (path : ∃ mtu, Stack.path_mtu lm.mem im.mem stack remote = ok mtu) :
    ∃ limits, sockets.udp_calls.limits_to lm.mem im.mem stack mode remote = ok limits := by
  by_cases asks : mode = .Do
  · rw [asks, limits_to_do]
    exact path_limits_returns path _
  · exact ⟨_, limits_to_of_not_do stack asks remote⟩

section Ends

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- A send that `ends_of` takes under two limits, it takes the same way under larger ones. -/
theorem ends_of_mono {row : Socket M P} {to_ : sockets.udp.UdpTo} {size : Usize} {small large : Usize × Usize}
    {sources : U32 × U128} (le : small.1 ≤ large.1 ∧ small.2 ≤ large.2)
    {ends : addresses.Address × SourceCheck}
    (run : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size small sources = ok (.Ok ends)) :
    sockets.udp_calls.ends_of refM mutM refP mutP row to_ size large sources = ok (.Ok ends) := by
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
  | V4 r =>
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
  | V6 r =>
    simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at run ⊢
    split at run
    · cases Library.ok_inj run
    rename_i nonzero
    have ⟨nzAddr, nzLim⟩ : ¬ core.num.U128.from_be_bytes r ≤ 1#u128 ∧ s6 ≠ 0#usize := by simpa using nonzero
    have nonzero' : ¬ ((decide (core.num.U128.from_be_bytes r ≤ 1#u128) || decide (l6 = 0#usize)) = true) := by
      simp [nzAddr, show l6 ≠ 0#usize by scalar_tac]
    rw [ite_eq_right nonzero']
    split at run
    · cases Library.ok_inj run
    rename_i fits
    rw [ite_eq_right (by scalar_tac)]
    exact run

/-- The source and its check that native code finds for a datagram of `len` octets to `to_` from `row`
of `table`, whose entry has the DF mode `mode`, under the limits it finds for that remote. A send that
names no source has the one the host chooses now (`UdpSourced`). -/
abbrev udpSendEnds {UM UE U Q Rows Addr : Type} (udp : sockets.UdpMemory UM UE U Q Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U Q Rows Addr)
    {im : IpMemory} (stack : stackOn! lm im)
    (mode : fictionet_interface_datagrams.DfMode) (row : Socket U Q) (to_ : sockets.udp.UdpTo) (len : Usize) :
    Result (core.result.Result (addresses.Address × SourceCheck) sockets.udp.UdpSendError) := do
  let limits ← sockets.udp_calls.limits_to lm.mem im.mem stack mode to_.remote.address
  udpEndsFrom
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst stack row to_ len limits
    (table.udp.source4, table.udp.source6)

/-- A send taken under the limits native code finds is taken the same way under the interface's own. -/
theorem udpSendEnds_taken {UM UE U Q Rows Addr : Type} {udp : sockets.UdpMemory UM UE U Q Rows Addr}
    {table : sockets.udp.UdpSockets UM UE U Q Rows Addr}
    {im : IpMemory} {stack : stackOn! lm im}
    {mode : fictionet_interface_datagrams.DfMode} {row : Socket U Q} {to_ : sockets.udp.UdpTo} {len : Usize}
    {ends : addresses.Address × SourceCheck}
    (run : udpSendEnds udp table stack mode row to_ len = ok (.Ok ends)) :
    udpEndsFrom
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst stack row to_ len (udpLimits stack)
      (table.udp.source4, table.udp.source6) = ok (.Ok ends) := by
  obtain ⟨limits, found, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sourced, run⟩ := Library.bind_ok_inv run
  unfold udpEndsFrom
  rw [sourced, Std.bind_ok]
  exact ends_of_mono (limits_to_le found) run

end Ends

end StackGlue.Poll
