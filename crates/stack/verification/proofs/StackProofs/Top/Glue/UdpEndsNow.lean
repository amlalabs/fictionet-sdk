import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_ends_now
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.UdpMayGo

/-! # How a send of a datagram is judged now

`ends_now` finds the addresses and the source check of a datagram from a row, under the limits of
this moment, and refuses a datagram that may not go by its source or has no way (`udpMayGo`). `send_slice`,
`send_room` and `send_written` all ask it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerRfc (toAddress)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)

/-- What `ends_now` answers for a datagram of `len` octets to `to_` from row `slot`, under `mode`. -/
inductive UdpEndsNow (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) {im : IpMemory}
    (st : stackOn! lm im) (slot : Usize) (mode : fictionet_interface_datagrams.DfMode) (to_ : sockets.udp.UdpTo)
    (len : Usize) :
    core.result.Result (addresses.Address × SourceCheck) sockets.udp.UdpSendError → Prop
  /-- The layer has no row there. -/
  | noRow {limits : Usize × Usize}
      (found : sockets.udp_calls.limits_to lm.mem im.mem st mode to_.remote.address len = ok limits)
      (missing : (rowsOf udp).row table.udp.rows slot = ok none) :
      UdpEndsNow udp table st slot mode to_ len (.Err .InvalidHandle)
  /-- The addresses, the ports or the size are refused. -/
  | ends {row : Socket U P} {why : sockets.udp.UdpSendError}
      (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
      (refused : udpSendEnds udp table st mode row to_ len = ok (.Err why)) :
      UdpEndsNow udp table st slot mode to_ len (.Err why)
  /-- The source may not go, or there is no way from it to the remote. -/
  | source {row : Socket U P} {ends : addresses.Address × SourceCheck}
      (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
      (found : udpSendEnds udp table st mode row to_ len = ok (.Ok ends))
      (refused : udpMayGo st row.bootstrap to_.remote.address ends = ok false) :
      UdpEndsNow udp table st slot mode to_ len (.Err .Unaddressable)
  /-- The datagram may go. -/
  | taken {row : Socket U P} {ends : addresses.Address × SourceCheck}
      (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
      (found : udpSendEnds udp table st mode row to_ len = ok (.Ok ends))
      (goes : udpMayGo st row.bootstrap to_.remote.address ends = ok true) :
      UdpEndsNow udp table st slot mode to_ len (.Ok ends)

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {im : IpMemory} {st : stackOn! lm im} {slot : Usize} {mode : fictionet_interface_datagrams.DfMode} {to_ : sockets.udp.UdpTo} {len : Usize}
  {answer : core.result.Result (addresses.Address × SourceCheck) sockets.udp.UdpSendError}

/-- A datagram that the interface sends whole, of a socket that does not ask for `Do`, is judged under the interface's own sizes. -/
theorem UdpEndsNow.of_not_do {row : Socket U P} {ends : addresses.Address × SourceCheck}
    (other : mode ≠ .Do) (short : len ≤ familyPart to_.remote.address (udpLimits st))
    (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
    (found : udpEndsFrom
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst st row to_ len (udpLimits st)
        (table.udp.source4, table.udp.source6) =
        ok (.Ok ends))
    (named : ends.2 ≠ .Unspecified) (holds : udpStackHolds st ends.1 = true)
    (reaches : Stack.reaches lm.mem im.mem st ends.1 to_.remote.address = ok true) :
    UdpEndsNow udp table st slot mode to_ len (.Ok ends) :=
  .taken read (by rw [udpSendEnds, limits_to_of_not_do st other short, Std.bind_ok]; exact found)
    (udpMayGo_of_reaches named holds reaches)

/-- The entries are not read. -/
theorem ends_now_entries (entries : UE) :
    sockets.udp_calls.UdpSockets.ends_now udp lm.mem im.mem { table with entries := entries } st slot mode to_ len =
      sockets.udp_calls.UdpSockets.ends_now udp lm.mem im.mem table st slot mode to_ len := by
  unfold sockets.udp_calls.UdpSockets.ends_now
  cases mode <;> rfl

/-- The last part of `ends_now`: the source found is judged, and `next` goes on. -/
private theorem judged_eq {α : Type} (bootstrap : Bootstrap) (loc rem : addresses.Address) (check : SourceCheck)
    (next : Bool → Result α) :
    (do
      let b ←
        match check with
        | .Unchecked => ok false
        | .Held => ok false
        | .Unspecified => ok true
        | .Revoked => ok false
        | .Withdrawn => ok false
      let goes ←
        if b then bootstrap_send bootstrap loc rem
        else do
          let unheld ← sockets.udp_calls.unheld lm.mem im.mem st loc
          if unheld then ok false
          else do
            let went ← Stack.went lm.mem im.mem st rem
            if went then ok true else Stack.reaches lm.mem im.mem st loc rem
      next goes) = Std.bind (udpMayGo st bootstrap rem (loc, check)) next := by
  cases check <;> simp [udpMayGo, udpWay]

/-- `ends_now`, exactly. -/
theorem ends_now_iff : sockets.udp_calls.UdpSockets.ends_now udp lm.mem im.mem table st slot mode to_ len = ok answer ↔
    UdpEndsNow udp table st slot mode to_ len answer := by
  constructor
  · intro ran
    unfold sockets.udp_calls.UdpSockets.ends_now at ran
    obtain ⟨limits, limitsAt, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
    cases o with
    | none =>
      obtain rfl := Library.ok_inj ran
      exact .noRow limitsAt read
    | some row =>
      dsimp only at ran
      obtain ⟨_, sourced, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨r, run, ran⟩ := Library.bind_ok_inv ran
      have found : udpSendEnds udp table st mode row to_ len = ok r := by
        unfold udpSendEnds udpEndsFrom
        rw [limitsAt, Std.bind_ok, sourced, Std.bind_ok]
        exact run
      clear run
      cases r with
      | Err why =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at ran
        obtain rfl := Library.ok_inj ran
        exact .ends read found
      | Ok ends =>
        obtain ⟨loc, check⟩ := ends
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at ran
        obtain ⟨goes, judged, ran⟩ := Library.bind_ok_inv ((judged_eq ..).symm.trans ran)
        cases goes <;> obtain rfl := Library.ok_inj ran
        · exact .source read found judged
        · exact .taken read found judged
  · intro call
    unfold sockets.udp_calls.UdpSockets.ends_now
    cases call with
    | noRow found missing => simp only [found, missing, Std.bind_ok]
    | ends read refused =>
      obtain ⟨limits, limitsAt, ends⟩ := Library.bind_ok_inv refused
      obtain ⟨_, sourced, ends⟩ := Library.bind_ok_inv ends
      simp only [limitsAt, read, sourced, ends, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_tc_ok]
    | @source row ends read found judged | @taken row ends read found judged =>
      obtain ⟨loc, check⟩ := ends
      obtain ⟨limits, limitsAt, ends⟩ := Library.bind_ok_inv found
      obtain ⟨_, sourced, ends⟩ := Library.bind_ok_inv ends
      simp only [limitsAt, read, sourced, ends, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair]
      refine (judged_eq ..).trans ?_
      rw [judged, Std.bind_ok]
      rfl

end StackGlue.Poll
