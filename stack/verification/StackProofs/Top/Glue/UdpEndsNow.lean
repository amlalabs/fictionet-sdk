import FictionetStack.Groups.sockets_udp_calls_UdpSockets_ends_now
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.UdpStackHolds

/-! # How a send of a datagram is judged now

`ends_now` finds the addresses and the source check of a datagram from a row, under the limits of
this moment, and refuses a named source that the stack does not hold, and a wildcard one with no
source of its family. `send_slice`, `send_room` and `send_written` all ask it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)

/-- What `ends_now` answers for a datagram of `len` octets to `to_` from row `slot`, under `mode`. -/
inductive UdpEndsNow (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) {R MB : Usize}
    (st : Stack R MB) (slot : Usize) (mode : fictionet_interface_datagrams.DfMode) (to_ : sockets.udp.UdpTo)
    (len : Usize) :
    core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError → Prop
  /-- The layer has no row there. -/
  | noRow {limits : Usize × Usize}
      (found : sockets.udp_calls.UdpSockets.limits_to udp table st mode to_.remote.address = ok limits)
      (missing : (rowsOf udp).row table.udp.rows slot = ok none) :
      UdpEndsNow udp table st slot mode to_ len (.Err .InvalidHandle)
  /-- The addresses, the ports or the size are refused. -/
  | ends {row : Socket U P} {why : sockets.udp.UdpSendError}
      (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
      (refused : udpSendEnds udp table st mode row to_ len = ok (.Err why)) :
      UdpEndsNow udp table st slot mode to_ len (.Err why)
  /-- The source is named and not held by the stack, or a wildcard with no source of its family. -/
  | unheld {row : Socket U P} {ends : addresses.Address × addresses.Address × SourceCheck}
      (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
      (found : udpSendEnds udp table st mode row to_ len = ok (.Ok ends)) (named : ends.2.2 ≠ .Unspecified)
      (unheld : UdpSourceUnheld st ends.1) :
      UdpEndsNow udp table st slot mode to_ len (.Err .Unaddressable)
  /-- The datagram may go: its source is the host's, or the interface is to pick it. -/
  | taken {row : Socket U P} {ends : addresses.Address × addresses.Address × SourceCheck}
      (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
      (found : udpSendEnds udp table st mode row to_ len = ok (.Ok ends))
      (held : ends.2.2 = .Unspecified ∨ udpStackHolds st ends.1 = true) :
      UdpEndsNow udp table st slot mode to_ len (.Ok ends)

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {R MB : Usize} {st : Stack R MB} {slot : Usize} {mode : fictionet_interface_datagrams.DfMode} {to_ : sockets.udp.UdpTo} {len : Usize}
  {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}

/-- A socket that does not ask for `Do` is judged under the table's own sizes. -/
theorem UdpEndsNow.of_not_do {row : Socket U P} {ends : addresses.Address × addresses.Address × SourceCheck}
    (other : mode ≠ .Do) (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
    (found : udpEndsFrom
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst st row to_ len
      (table.payload4_max, table.payload6_max) = ok (.Ok ends))
    (held : ends.2.2 = .Unspecified ∨ udpStackHolds st ends.1 = true) :
    UdpEndsNow udp table st slot mode to_ len (.Ok ends) :=
  .taken read (udpSendEnds_of (entries := table.entries) (limits_to_of_not_do _ st other _) found) held

theorem UdpEndsNow.refusal {why : sockets.udp.UdpSendError}
    (now : UdpEndsNow udp table st slot mode to_ len (.Err why)) :
    why = .InvalidHandle ∨ why = .Unaddressable ∨ why = .TooLarge := by
  cases now with
  | noRow => exact .inl rfl
  | ends _ refused =>
    obtain ⟨⟨_, _⟩, _, ends⟩ := Library.bind_ok_inv refused
    obtain ⟨_, _, ends⟩ := udpEndsFrom_inv ends
    exact .inr (ends_of_err_inv ends)
  | unheld => exact .inr (.inl rfl)

/-- The entries are not read. -/
theorem ends_now_entries (entries : UE) :
    sockets.udp_calls.UdpSockets.ends_now udp { table with entries := entries } st slot mode to_ len =
      sockets.udp_calls.UdpSockets.ends_now udp table st slot mode to_ len := by
  unfold sockets.udp_calls.UdpSockets.ends_now
  cases mode <;> rfl

private theorem unheld_true {loc : addresses.Address} (unheld : UdpSourceUnheld st loc) :
    sockets.udp_calls.unheld st loc = ok true := by
  rcases unheld with ⟨nonzero, notHeld⟩ | ⟨zero, isV4, noSource⟩ | ⟨zero, isV6, noSource⟩
  · exact unheld_of_holds_source_false nonzero notHeld
  · exact unheld_of_no_ipv4_source zero isV4 noSource
  · exact unheld_of_no_ipv6_source zero isV6 noSource

/-- `ends_now`, exactly. -/
theorem ends_now_iff : sockets.udp_calls.UdpSockets.ends_now udp table st slot mode to_ len = ok answer ↔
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
      obtain ⟨to', sourced, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨r, run, ran⟩ := Library.bind_ok_inv ran
      have found := udpSendEnds_of (entries := table.entries) limitsAt (by unfold udpEndsFrom; rw [sourced, Std.bind_ok]; exact run)
      clear run
      cases r with
      | Err why =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at ran
        obtain rfl := Library.ok_inj ran
        exact .ends read found
      | Ok ends =>
        obtain ⟨loc, rem, check⟩ := ends
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at ran
        by_cases picked : check = .Unspecified
        · subst picked
          simp only [Std.bind_ok, ↓reduceIte] at ran
          obtain rfl := Library.ok_inj ran
          exact .taken read found (.inl rfl)
        · have named : ∃ u, sockets.udp_calls.unheld st loc = ok u ∧
              (if u = true then ok (.Err .Unaddressable) else ok (.Ok (loc, rem, check))) = ok answer := by
            cases check with
            | Unspecified => exact absurd rfl picked
            | _ =>
              simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ran
              exact Library.bind_ok_inv ran
          obtain ⟨u, isU, ran⟩ := named
          cases u with
          | true =>
            obtain rfl := Library.ok_inj ran
            exact .unheld read found picked (source_unheld_of_unheld isU)
          | false =>
            obtain rfl := Library.ok_inj ran
            exact .taken read found (.inr (udpStackHolds_of_unheld isU))
  · intro call
    unfold sockets.udp_calls.UdpSockets.ends_now
    cases call with
    | noRow found missing => simp only [found, missing, Std.bind_ok]
    | ends read refused =>
      obtain ⟨limits, limitsAt, ends⟩ := Library.bind_ok_inv refused
      obtain ⟨to', sourced, ends⟩ := Library.bind_ok_inv ends
      simp only [limitsAt, read, sourced, ends, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_tc_ok]
    | @unheld row ends read found named unheld =>
      obtain ⟨loc, rem, check⟩ := ends
      obtain ⟨limits, limitsAt, ends⟩ := Library.bind_ok_inv found
      obtain ⟨to', sourced, ends⟩ := Library.bind_ok_inv ends
      simp only [limitsAt, read, sourced, ends, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair]
      cases check with
      | Unspecified => exact absurd rfl named
      | _ => simp only [unheld_true unheld, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    | @taken row ends read found held =>
      obtain ⟨loc, rem, check⟩ := ends
      obtain ⟨limits, limitsAt, ends⟩ := Library.bind_ok_inv found
      obtain ⟨to', sourced, ends⟩ := Library.bind_ok_inv ends
      simp only [limitsAt, read, sourced, ends, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair]
      rcases held with picked | holds
      · obtain rfl : check = .Unspecified := picked
        simp only [Std.bind_ok, ↓reduceIte]
      · cases check <;>
          simp only [unheld_of_udpStackHolds holds, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

end StackGlue.Poll
