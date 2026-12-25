import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import StackProofs.Lemmas.StackMemory
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.PayloadMax4
import IpLayer.Inv.IpInv
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # Under DF Do, a UDP send the path is known not to take is refused by the call

`send_slice` and `send_room` answer `TooLarge` exactly when the length is over the remote family's
part of the limits `path_limits` finds. So does `send_written`, under the limits of its own moment,
while the queue still puts its reservation where it lies.
And that part is IP's own: with the table's limits left out, a request of `8 + len` octets to that
remote, from a source IP has and on a route it has, is one IP's `header_for` refuses with
`TooLarge` exactly when `len` is over the path's part. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The part of `limits` a send to `remote` is held to: the first for IPv4, the second for IPv6. -/
def familyPart (remote : addresses.Address) (limits : Usize × Usize) : Usize :=
  match remote with
  | .V4 _ => limits.1
  | .V6 _ => limits.2

/-- Whether `remote`'s family is enabled under `limits`: IPv4 always is; IPv6 is while its limit is
not zero (a link MTU under 1280 sets it to zero, RFC 8200 section 5). -/
def familyEnabled (remote : addresses.Address) (limits : Usize × Usize) : Prop :=
  match remote with
  | .V4 _ => True
  | .V6 _ => limits.2 ≠ 0#usize

/-- `remote` is not the unspecified address of its family: the check `ends_of` makes before the size. -/
def remoteGiven (remote : addresses.Address) : Prop :=
  match remote with
  | .V4 r => core.num.U32.from_be_bytes r ≠ 0#u32
  | .V6 r => core.num.U128.from_be_bytes r ≠ 0#u128

section Ends

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-- With both ports and the remote given, `ends_of` answers `TooLarge` exactly when the remote
family is enabled and the size is over its part of the limits. -/
theorem ends_of_too_large {row : Socket M P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    (port : row.port ≠ 0#u16) (remotePort : to_.remote.port ≠ 0#u16) (given : remoteGiven to_.remote.address)
    {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}
    (run : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits = ok answer) :
    answer = .Err .TooLarge ↔
      familyEnabled to_.remote.address limits ∧ size.val > (familyPart to_.remote.address limits).val := by
  obtain ⟨l4, l6⟩ := limits
  unfold sockets.udp_calls.ends_of at run
  have ports : ¬ ((row.port = 0#u16 || to_.remote.port = 0#u16) = true) := by simp [port, remotePort]
  rw [ite_eq_right ports] at run
  unfold remoteGiven at given
  unfold familyEnabled familyPart
  cases remote : to_.remote.address with
  | V4 r =>
    simp only [remote] at run given ⊢
    simp only [lift, Std.bind_ok] at run
    rw [ite_eq_right given] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · rename_i over
      cases Library.ok_inj run
      exact iff_of_true rfl ⟨trivial, over⟩
    · rename_i within
      refine iff_of_false ?_ (fun h => within h.2)
      rintro rfl
      repeat' (first
        | (simp only [ok.injEq, reduceCtorEq, core.result.Result.Err.injEq] at run)
        | (rw [Library.bind_eq_ok] at run; obtain ⟨_, _, run⟩ := run)
        | split at run)
  | V6 r =>
    simp only [remote] at run given ⊢
    simp only [lift, Std.bind_ok, uncurry_apply_pair] at run
    by_cases off : l6 = 0#usize
    · simp only [off, decide_true, Bool.or_true, ↓reduceIte] at run
      cases Library.ok_inj run
      exact iff_of_false (by intro h; cases h) (fun h => h.1 off)
    · have active : ¬ ((decide (core.num.U128.from_be_bytes r = 0#u128) || decide (l6 = 0#usize)) = true) := by
        simp [given, off]
      rw [ite_eq_right active] at run
      split at run
      · rename_i over
        cases Library.ok_inj run
        exact iff_of_true rfl ⟨off, over⟩
      · rename_i within
        refine iff_of_false ?_ (fun h => within h.2)
        rintro rfl
        repeat' (first
          | (simp only [ok.injEq, reduceCtorEq, core.result.Result.Err.injEq] at run)
          | (rw [Library.bind_eq_ok] at run; obtain ⟨_, _, run⟩ := run)
          | split at run)

end Ends

section Sockets

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- Under DF Do, what native code finds for a datagram is `TooLarge` exactly when the remote family is
enabled and the length is over its part of the limits `path_limits` finds. -/
private theorem sendEnds_too_large {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {row : Socket U P}
    (port : row.port ≠ 0#u16) {to_ : sockets.udp.UdpTo} (remotePort : to_.remote.port ≠ 0#u16)
    (given : remoteGiven to_.remote.address) {RS MS : Usize} {st : Stack RS MS} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st to_.remote.address (us.payload4_max, us.payload6_max) = ok limits)
    {len : Usize}
    {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}
    (run : udpSendEnds udp us st .Do row to_ len = ok answer) :
    answer = .Err .TooLarge ↔
      familyEnabled to_.remote.address limits ∧ len.val > (familyPart to_.remote.address limits).val := by
  obtain ⟨limits', lim, ends⟩ := Library.bind_ok_inv run
  rw [limits_to_do] at lim
  obtain rfl := Library.ok_inj (found.symm.trans lim)
  obtain ⟨asked, sourced, ends⟩ := udpEndsFrom_inv ends
  rw [← sourced.remote] at remotePort given ⊢
  exact ends_of_too_large port remotePort given ends

/-- So a refusal of `ends_now` is `TooLarge` exactly then. -/
private theorem endsNow_too_large {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {row : Socket U P}
    {slot : Usize} (rowAt : (rowsOf udp).row us.udp.rows slot = ok (some row))
    (port : row.port ≠ 0#u16) {to_ : sockets.udp.UdpTo} (remotePort : to_.remote.port ≠ 0#u16)
    (given : remoteGiven to_.remote.address) {RS MS : Usize} {st : Stack RS MS} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st to_.remote.address (us.payload4_max, us.payload6_max) = ok limits)
    {len : Usize} {why : sockets.udp.UdpSendError} (now : UdpEndsNow udp us st slot .Do to_ len (.Err why)) :
    why = .TooLarge ↔
      familyEnabled to_.remote.address limits ∧ len.val > (familyPart to_.remote.address limits).val := by
  cases now with
  | noRow _ missing => rw [rowAt] at missing; cases Library.ok_inj missing
  | ends read refused =>
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read))
    simpa only [core.result.Result.Err.injEq] using sendEnds_too_large port remotePort given found refused
  | source read taken =>
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read))
    refine iff_of_false (by simp) fun over => ?_
    cases (sendEnds_too_large port remotePort given found taken).2 over

/-- **Under DF Do, `send_slice` answers `TooLarge` exactly when the datagram is over the remote family's
part of the limits `path_limits` finds** from the table's own, for a handle that names a socket whose
entry asks for `Do`, whose row is there with a port, to a remote given with a port. -/
theorem udpSockets_send_slice_too_large {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {us : UdpSocks}
    {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp us h slot entry)
    (mode : entry.df_mode = .Do) {row : Socket U P} (rowAt : (rowsOf udp).row us.udp.rows slot = ok (some row))
    (port : row.port ≠ 0#u16) {to_ : sockets.udp.UdpTo} (remotePort : to_.remote.port ≠ 0#u16)
    (given : remoteGiven to_.remote.address) {RS MS : Usize} {st : Stack RS MS} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st to_.remote.address (us.payload4_max, us.payload6_max) = ok limits)
    {data : Slice U8} {answer : core.result.Result Unit sockets.udp.UdpSendError} {us' : UdpSocks}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp us st h data to_ = ok (answer, us')) :
    answer = .Err .TooLarge ↔
      familyEnabled to_.remote.address limits ∧ data.length > (familyPart to_.remote.address limits).val := by
  rw [← Slice.len_val]
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
  | refused sel now =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    rw [mode] at now
    simpa only [core.result.Result.Err.injEq] using endsNow_too_large rowAt port remotePort given found now
  | full sel read taken =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read))
    rw [mode] at taken
    refine iff_of_false (by simp) fun over => ?_
    cases (sendEnds_too_large port remotePort given found taken).2 over
  | queued sel taken _ _ rows =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans rows.read))
    rw [mode] at taken
    refine iff_of_false (by simp) fun over => ?_
    cases (sendEnds_too_large port remotePort given found taken).2 over

/-- **Under DF Do, `send_room` answers `TooLarge` exactly when the length is over the remote family's
part of the limits `path_limits` finds**, as `send_slice` does. -/
theorem udpSockets_send_room_too_large {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {us : UdpSocks}
    {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp us h slot entry)
    (mode : entry.df_mode = .Do) {row : Socket U P} (rowAt : (rowsOf udp).row us.udp.rows slot = ok (some row))
    (port : row.port ≠ 0#u16) {to_ : sockets.udp.UdpTo} (remotePort : to_.remote.port ≠ 0#u16)
    (given : remoteGiven to_.remote.address) {RS MS : Usize} {st : Stack RS MS} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st to_.remote.address (us.payload4_max, us.payload6_max) = ok limits)
    {len : Usize} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (ran : sockets.udp_calls.UdpSockets.send_room udp us st h len to_ = ok (answer, back)) :
    answer = .Err .TooLarge ↔
      familyEnabled to_.remote.address limits ∧ len.val > (familyPart to_.remote.address limits).val := by
  obtain ⟨written, fits⟩ : ∃ written : Slice U8, ∀ first, answer = .Ok first → written.length = first.length := by
    cases answer with
    | Ok first => exact ⟨first, fun _ is => by cases is; rfl⟩
    | Err _ => exact ⟨Slice.new U8, fun _ is => nomatch is⟩
  have call := udpSockets_send_room_call storage entriesLaw ran written fits
  generalize back (udpRoomReturned answer written) = after at call
  cases call with
  | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
  | noRow sel missing =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    rw [rowAt] at missing; cases Library.ok_inj missing
  | ends sel read refused =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read))
    rw [mode] at refused
    simpa only [core.result.Result.Err.injEq] using sendEnds_too_large port remotePort given found refused
  | source sel read taken | full sel read taken =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read))
    rw [mode] at taken
    refine iff_of_false (by simp) fun over => ?_
    cases (sendEnds_too_large port remotePort given found taken).2 over
  | room sel taken _ _ _ _ rows =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans rows.read))
    rw [mode] at taken
    refine iff_of_false (by simp) fun over => ?_
    cases (sendEnds_too_large port remotePort given found taken).2 over

/-- **Under DF Do, `send_written` answers `TooLarge` exactly when the remote family is enabled and
the reserved length is over its part of the limits `path_limits` finds now**, whatever they were at `send_room`, for a
reservation the queue still puts where it lies. -/
theorem udpSockets_send_written_too_large {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {us us' : UdpSocks}
    {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp us h slot entry)
    (mode : entry.df_mode = .Do) {row : Socket U P} (rowAt : (rowsOf udp).row us.udp.rows slot = ok (some row))
    (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
    (port : row.port ≠ 0#u16) (remotePort : entry.pending.to.remote.port ≠ 0#u16)
    (given : remoteGiven entry.pending.to.remote.address) {RS MS : Usize} {st : Stack RS MS} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st entry.pending.to.remote.address (us.payload4_max, us.payload6_max) =
      ok limits)
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (ran : sockets.udp_calls.UdpSockets.send_written udp us st h = ok (answer, us')) :
    answer = .Err .TooLarge ↔
      familyEnabled entry.pending.to.remote.address limits ∧
        entry.pending.len.val > (familyPart entry.pending.to.remote.address limits).val := by
  cases udpSockets_send_written_call storage entriesLaw ran with
  | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
  | noRoom sel none_ =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    exact absurd none_ reserved
  | noRow sel _ missing =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    rw [rowAt] at missing; cases Library.ok_inj missing
  | moved sel _ read placed' elsewhere =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read))
    exact absurd (Library.ok_inj (placed'.symm.trans placed)) elsewhere
  | refused sel _ _ _ now =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    rw [mode] at now
    simpa only [core.result.Result.Err.injEq] using endsNow_too_large rowAt port remotePort given found now
  | queued sel _ _ _ _ rows _ _ taken =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans rows.read))
    rw [mode] at taken
    refine iff_of_false (by simp) fun over => ?_
    cases (sendEnds_too_large port remotePort given found taken).2 over

/-- When IPv6 is disabled, what native code finds for a datagram to an IPv6 destination is `Unaddressable`. -/
private theorem sendEnds_v6_disabled {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {row : Socket U P}
    {to_ : sockets.udp.UdpTo} {r : Std.Array U8 16#usize} (v6 : to_.remote.address = .V6 r)
    (disabled : us.payload6_max = 0#usize) {RS MS : Usize} {st : Stack RS MS}
    {mode : fictionet_interface_datagrams.DfMode} {len : Usize}
    {answer : core.result.Result (addresses.Address × addresses.Address × SourceCheck) sockets.udp.UdpSendError}
    (run : udpSendEnds udp us st mode row to_ len = ok answer) : answer = .Err .Unaddressable := by
  obtain ⟨limits, lim, ends⟩ := Library.bind_ok_inv run
  have off : limits.2 = 0#usize := by
    have small : limits.2.val ≤ us.payload6_max.val := (limits_to_le lim).2
    rw [disabled] at small
    exact UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨asked, sourced, ends⟩ := udpEndsFrom_inv ends
  rw [← sourced.remote] at v6
  exact (Library.ok_inj ((ends_of_v6_disabled v6 off).symm.trans ends)).symm

/-- When IPv6 is disabled (`us.payload6_max = 0#usize`), `send_slice` to any IPv6 destination
answers `Err Unaddressable` regardless of DF mode or payload length (RFC 8200 section 5). -/
theorem udpSockets_send_slice_v6_disabled {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {us : UdpSocks}
    {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp us h slot entry)
    {row : Socket U P} (rowAt : (rowsOf udp).row us.udp.rows slot = ok (some row))
    {to_ : sockets.udp.UdpTo} {r : Std.Array U8 16#usize} (v6 : to_.remote.address = .V6 r)
    (disabled : us.payload6_max = 0#usize)
    {RS MS : Usize} {st : Stack RS MS} {data : Slice U8}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {us' : UdpSocks}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp us st h data to_ = ok (answer, us')) :
    answer = .Err .Unaddressable := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
  | refused sel now =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    cases now with
    | noRow _ missing => rw [rowAt] at missing; cases Library.ok_inj missing
    | ends _ refused => cases sendEnds_v6_disabled v6 disabled refused; rfl
    | source => rfl
  | full _ _ taken => cases sendEnds_v6_disabled v6 disabled taken
  | queued _ taken => cases sendEnds_v6_disabled v6 disabled taken

/-- When IPv6 is disabled (`us.payload6_max = 0#usize`), `send_room` to any IPv6 destination
answers `Err Unaddressable` regardless of DF mode or requested length (RFC 8200 section 5). -/
theorem udpSockets_send_room_v6_disabled {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {us : UdpSocks}
    {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp us h slot entry)
    {row : Socket U P} (rowAt : (rowsOf udp).row us.udp.rows slot = ok (some row))
    {to_ : sockets.udp.UdpTo} {r : Std.Array U8 16#usize} (v6 : to_.remote.address = .V6 r)
    (disabled : us.payload6_max = 0#usize)
    {RS MS : Usize} {st : Stack RS MS} {len : Usize}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (ran : sockets.udp_calls.UdpSockets.send_room udp us st h len to_ = ok (answer, back)) :
    answer = .Err .Unaddressable := by
  obtain ⟨written, fits⟩ : ∃ written : Slice U8, ∀ first, answer = .Ok first → written.length = first.length := by
    cases answer with
    | Ok first => exact ⟨first, fun _ is => by cases is; rfl⟩
    | Err _ => exact ⟨Slice.new U8, fun _ is => nomatch is⟩
  have call := udpSockets_send_room_call storage entriesLaw ran written fits
  generalize back (udpRoomReturned answer written) = after at call
  cases call with
  | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
  | noRow sel missing =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    rw [rowAt] at missing; cases Library.ok_inj missing
  | ends _ _ refused => cases sendEnds_v6_disabled v6 disabled refused; rfl
  | source => rfl
  | full _ _ taken => cases sendEnds_v6_disabled v6 disabled taken
  | room _ taken => cases sendEnds_v6_disabled v6 disabled taken

end Sockets

section Ip

open fictionet_layer_ip

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP has a source and a route for `send`. For IPv4: `header_for` gives a header (`.Now`) to the same
request at some payload `probe`; that is one of its arms `held` or `unspecified` with `Route4.routed`
toward a next hop, or `anyIp` with `HeaderAnyIp4Run.routed` toward a next hop. For IPv6: `route6_for`,
the step `hop6_for` takes before the size, finds a next hop. -/
inductive IpRouted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) : Prop
  | v4 {d s : Std.Array U8 4#usize} {probe : U32}
      {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (header : Host.header_for mem host { send with payload := probe } = ok (.Now hd))
  | v6 {d : Std.Array U8 16#usize} {hop : addresses.Address}
      (destination : send.destination = .V6 d)
      (route : Host.route6_for mem host send (core.num.U128.from_be_bytes d) = ok (.Ok (some hop)))

/-- `payload_max` is the least of the size and the length limit, less the UDP header. -/
private theorem payload_max_val_of_pos {size most r : Usize} (_positive : 0 < size.val)
    (run : sockets.udp.payload_max size most = ok r) : r.val = min size.val most.val - 8 :=
  StackGlue.Poll.payload_max_val run

/-- The octets IP's IPv4 header gives a request: 20, as a `U32`. -/
private theorem header4_length :
    ∃ hb : U32, fictionet_interface_datagrams.length v4.HEADER = ok hb ∧ hb.val = 20 := by
  have headerSize : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have maxCast : (UScalar.cast .Usize core.num.U32.MAX).val = core.num.U32.MAX.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .Usize core.num.U32.MAX (by
      cases System.Platform.numBits_eq <;> simp_all)
  unfold fictionet_interface_datagrams.length
  simp only [lift, Std.bind_ok]
  split
  · rename_i over
    have : v4.HEADER.val > (UScalar.cast .Usize core.num.U32.MAX).val := over
    rw [maxCast, headerSize] at this
    exact absurd this (by decide)
  · refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq, headerSize]
    rfl

/-- Under `Do`, IP's IPv4 header for a payload within the destination's path limit is never `TooLarge`. -/
private theorem header4_not_too_large (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : fictionet_interface_datagrams.IpSend U32 Unit}
    (mode : send.df_mode = .Do) {source destination pm most : U32} {address : Option addresses.Address}
    (limit : Host.payload_max4 mem host destination = ok pm) (small : pm.val ≤ 65515)
    (within : ¬ send.payload > pm)
    (header : Host.header4 mem host send source destination address = ok (.Never (.TooLarge most))) : False := by
  cases address with
  | none =>
    have refused := IpEffect.header4_refused mem (send := send) (source := source) limit
      ((IpEffect.header_to_effect send _ _ _ _).mpr .noRoute)
    cases Library.ok_inj (refused.symm.trans header)
  | some a =>
    obtain ⟨hb, length, hbVal⟩ := header4_length
    have fits : send.payload.val ≤ pm.val := Nat.le_of_not_lt within
    obtain ⟨bytes, sum, _⟩ := Library.ok_of_spec (UScalar.add_spec (x := hb) (y := send.payload) (by scalar_tac))
    have made := (IpEffect.header_to_effect _ _ _ _ _).mpr
      (IpEffect.HeaderToRun.now (nextHop := a) within length sum)
    have ready : IpEffect.Ready4 mem host send source destination :=
      Or.inl (by rw [IpEffect.send_df4_eq, mode])
    cases Library.ok_inj ((IpEffect.header4_now mem limit made ready).symm.trans header)

/-- Under `Do`, IP's `header_for` answers `TooLarge` to an IPv4 request only over the destination's
path limit. -/
private theorem header_for_too_large4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : fictionet_interface_datagrams.IpSend U32 Unit}
    {d : Std.Array U8 4#usize} (destination : send.destination = .V4 d) (mode : send.df_mode = .Do) {pm : U32}
    (limit : Host.payload_max4 mem host (core.num.U32.from_be_bytes d) = ok pm) (small : pm.val ≤ 65515)
    {most : U32} (run : Host.header_for mem host send = ok (.Never (.TooLarge most))) : send.payload > pm := by
  by_contra within
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | held destination' _ _ _ _ _ route | unspecified destination' _ _ _ _ _ route =>
    rw [destination, addresses.Address.V4.injEq] at destination'
    subst destination'
    cases route with
    | routed _ _ _ _ _ header => exact header4_not_too_large mem mode limit small within header
  | anyIp destination' _ _ _ _ _ _ header =>
    rw [destination, addresses.Address.V4.injEq] at destination'
    subst destination'
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
    | routed _ _ _ _ _ header => exact header4_not_too_large mem mode limit small within header
  | v6 destination' _ _ => cases destination'.symm.trans destination
  | v6Refused destination' found =>
    cases destination'.symm.trans destination

/-- IP's IPv4 header for a request whose probe got a header refuses a payload over the path limit. -/
private theorem header4_oversize (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : fictionet_interface_datagrams.IpSend U32 Unit}
    {source destination probe most : U32} {address : Option addresses.Address}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (header : Host.header4 mem host { send with payload := probe } source destination address = ok (.Now hd))
    (limit : Host.payload_max4 mem host destination = ok most) (over : send.payload > most) :
    Host.header4 mem host send source destination address = ok (.Never (.TooLarge most)) := by
  cases address with
  | none =>
    have refused := IpEffect.header4_refused mem (send := { send with payload := probe }) (source := source) limit
      ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute)
    cases Library.ok_inj (refused.symm.trans header)
  | some a =>
    exact IpEffect.header4_refused mem limit ((IpEffect.header_to_effect _ _ _ _ _).mpr (.tooLarge over))

/-- IP's `header_for` gives a header to an IPv4 request at the payload `probe`: at a payload over the
destination's path limit it answers `TooLarge`. -/
private theorem header_for_oversize4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {send : fictionet_interface_datagrams.IpSend U32 Unit}
    {s d : Std.Array U8 4#usize} (source : send.source = .V4 s) (destination : send.destination = .V4 d)
    {probe : U32} {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (header : Host.header_for mem host { send with payload := probe } = ok (.Now hd)) {most : U32}
    (limit : Host.payload_max4 mem host (core.num.U32.from_be_bytes d) = ok most) (over : send.payload > most) :
    Host.header_for mem host send = ok (.Never (.TooLarge most)) := by
  refine (IpEffect.header_for_effect mem _ _ _).mpr ?_
  cases (IpEffect.header_for_effect mem _ _ _).mp header with
  | unspecified destination' source' ttl sourceTop zero initialization route =>
    rw [destination, addresses.Address.V4.injEq] at destination'
    rw [source, addresses.Address.V4.injEq] at source'
    subst destination' source'
    cases route with
    | routed destinationTop notZero notLoopback found made header4 =>
      exact .unspecified destination source ttl sourceTop zero initialization
        (.routed destinationTop notZero notLoopback found made (header4_oversize mem header4 limit over))
  | held destination' source' ttl sourceTop assigned holds route =>
    rw [destination, addresses.Address.V4.injEq] at destination'
    rw [source, addresses.Address.V4.injEq] at source'
    subst destination' source'
    cases route with
    | routed destinationTop notZero notLoopback found made header4 =>
      exact .held destination source ttl sourceTop assigned holds
        (.routed destinationTop notZero notLoopback found made (header4_oversize mem header4 limit over))
  | anyIp destination' source' ttl sourceTop assigned holds ours run =>
    rw [destination, addresses.Address.V4.injEq] at destination'
    rw [source, addresses.Address.V4.injEq] at source'
    subst destination' source'
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp run with
    | routed destinationTop notZero notLoopback found made header4 notBroadcast =>
      exact .anyIp destination source ttl sourceTop assigned holds ours
        ((IpEffect.header_any_ip4_effect mem _ _ _ _ _).mpr (.routed destinationTop notZero notLoopback found made
          (header4_oversize mem header4 limit over) notBroadcast))
  | v6 destination' _ _ => cases destination'.symm.trans destination
  | v6Refused destination' _ => cases destination'.symm.trans destination

/-- A selected IPv4 cache bucket with an estimate is one of the cache's rows. -/
private theorem pathSlot4_mem {entries : Slice PathMtu4} {count : Nat} {dst : U32}
    (learned : (IpLayerPmtu.pathSlot4 entries count dst).mtu ≠ 0#u16) :
    IpLayerPmtu.pathSlot4 entries count dst ∈ entries.val := by
  unfold IpLayerPmtu.pathSlot4 at learned ⊢
  rw [List.getD_eq_getElem?_getD] at learned ⊢
  cases picked : (entries.val.take count)[dst.val % count]? with
  | none => rw [picked] at learned; exact absurd rfl learned
  | some e =>
    rw [Option.getD_some]
    exact List.mem_of_mem_take (List.mem_of_getElem? picked)

/-- A selected IPv6 cache slot with an estimate is one of the rows. -/
private theorem slot6_mem {t : List Pmtu6} {i : Nat} (learned : (IpLayerPmtu.slot t i).mtu.val ≠ 0) :
    IpLayerPmtu.slot t i ∈ t := by
  unfold IpLayerPmtu.slot at learned ⊢
  rw [List.getD_eq_getElem?_getD] at learned ⊢
  cases picked : t[i]? with
  | none => rw [picked] at learned; simp [IpLayerPmtu.none6] at learned
  | some e =>
    rw [Option.getD_some]
    exact List.mem_of_getElem? picked

/-- In a state IP's invariant holds of, its IPv4 path limit is between 48 and 65,515 octets: a learned
MTU is at least 68 and the link MTU between 576 and 65,535. -/
private theorem payload_max4_bounds {R MB : Usize} {st : Stack R MB} {c e4 e6 g4 g6 q}
    (inv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 st.ip q) {dst pm : U32}
    (run : Host.payload_max4 (StackEffect.stackMem R MB) st.ip.host dst = ok pm) :
    48 ≤ pm.val ∧ pm.val ≤ 65515 := by
  obtain ⟨entries, view, -, rows, -⟩ := inv.pmtu4
  obtain ⟨r, run', value⟩ := IpLayerPmtu.payload_max4_native _ st.ip.host entries view dst
  obtain rfl := Library.ok_inj (run.symm.trans run')
  have link := inv.pmax.payload4
  have cfg := inv.cfgEq
  have low : 576 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  have high := inv.cfgOk.mtu_le
  rw [value]
  split
  · rename_i held
    have bound := rows _ (pathSlot4_mem held.1) held.1
    rw [cfg] at bound
    omega
  · omega

/-- In a state IP's invariant holds of, its IPv6 path limit is between 536 and 65,535 octets and at most
its link limit: a learned MTU and the link's IPv6 MTU are at least the least of the link MTU and 1280. -/
private theorem payload_max6_bounds {R MB : Usize} {st : Stack R MB} {c e4 e6 g4 g6 q}
    (inv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 st.ip q) {dst : U128} {pm : U32}
    (run : Host.payload_max6 (StackEffect.stackMem R MB) st.ip.host dst = ok pm) :
    536 ≤ pm.val ∧ pm.val ≤ 65535 ∧ pm.val ≤ st.ip.host.payload_max.2.val := by
  obtain ⟨entries, view, count, -, table⟩ := inv.pmtu
  obtain ⟨r, run', value⟩ := IpLayerPmtu.payload_max6_native _ st.ip.host entries view dst
  obtain rfl := Library.ok_inj (run.symm.trans run')
  have link := inv.pmax.payload6
  have floor := inv.pmax.mtu6_floor
  have low : 576 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  rw [value]
  split
  · rename_i held
    rw [count] at table
    unfold IpLayerPmtu.TableOk at table
    have bound := (table _ (slot6_mem held.1) held.1).1
    omega
  · omega

/-- The IPv4 part of `path_limits` with no table limit is the path limit less the UDP header. -/
private theorem path_part4 {R MB : Usize} {st : Stack R MB} {d : Std.Array U8 4#usize} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st (.V4 d) (core.num.Usize.MAX, core.num.Usize.MAX) = ok limits)
    {pm : U32} (limit : Host.payload_max4 (StackEffect.stackMem R MB) st.ip.host (core.num.U32.from_be_bytes d) = ok pm)
    (low : 8 ≤ pm.val) (high : pm.val ≤ 65515) : limits.1.val + 8 = pm.val := by
  rw [path_limits_eq] at found
  obtain ⟨mtu, path, found⟩ := Library.bind_ok_inv found
  dsimp only at found
  obtain ⟨most, pmax, found⟩ := Library.bind_ok_inv found
  obtain rfl := Library.ok_inj found
  unfold Stack.path_mtu at path
  simp only [lift, Std.bind_ok] at path
  erw [limit, Std.bind_ok] at path
  have headerSize : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have header32 : (UScalar.cast .U32 v4.HEADER).val = 20 := by rw [UScalar.cast_val_eq, headerSize]; rfl
  obtain ⟨sum, sumRun, sumVal⟩ :=
    Library.ok_of_spec (UScalar.add_spec (x := pm) (y := UScalar.cast .U32 v4.HEADER) (by scalar_tac))
  obtain rfl := Library.ok_inj (sumRun.symm.trans path)
  have mtuCast : (UScalar.cast .Usize sum).val = sum.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .Usize sum (by cases System.Platform.numBits_eq <;> simp_all)
  have ip : (core.num.Usize.saturating_sub (UScalar.cast .Usize sum) v4.HEADER).val = pm.val := by
    rw [Library.usize_saturating_sub_val, mtuCast, sumVal, header32, headerSize]
    omega
  have value := payload_max_val_of_pos (by rw [ip]; omega) pmax
  have lengthMax : LENGTH4_MAX.val = 65515 := by unfold LENGTH4_MAX; rfl
  rw [ip, lengthMax] at value
  dsimp only
  split <;> scalar_tac

/-- The IPv6 part of `path_limits` with no table limit is the path limit less the UDP header. -/
private theorem path_part6 {R MB : Usize} {st : Stack R MB} {d : Std.Array U8 16#usize} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st (.V6 d) (core.num.Usize.MAX, core.num.Usize.MAX) = ok limits)
    {pm : U32} (limit : Host.payload_max6 (StackEffect.stackMem R MB) st.ip.host (core.num.U128.from_be_bytes d) = ok pm)
    (low : 8 ≤ pm.val) (high : pm.val ≤ 65535) : limits.2.val + 8 = pm.val := by
  rw [path_limits_eq] at found
  obtain ⟨mtu, path, found⟩ := Library.bind_ok_inv found
  dsimp only at found
  obtain ⟨most, pmax, found⟩ := Library.bind_ok_inv found
  obtain rfl := Library.ok_inj found
  unfold Stack.path_mtu at path
  simp only [lift, Std.bind_ok] at path
  erw [limit, Std.bind_ok] at path
  have headerSize : v6.HEADER.val = 40 := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  have header32 : (UScalar.cast .U32 v6.HEADER).val = 40 := by rw [UScalar.cast_val_eq, headerSize]; rfl
  obtain ⟨sum, sumRun, sumVal⟩ :=
    Library.ok_of_spec (UScalar.add_spec (x := pm) (y := UScalar.cast .U32 v6.HEADER) (by scalar_tac))
  obtain rfl := Library.ok_inj (sumRun.symm.trans path)
  have mtuCast : (UScalar.cast .Usize sum).val = sum.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .Usize sum (by cases System.Platform.numBits_eq <;> simp_all)
  have ip : (core.num.Usize.saturating_sub (UScalar.cast .Usize sum) v6.HEADER).val = pm.val := by
    rw [Library.usize_saturating_sub_val, mtuCast, sumVal, header32, headerSize]
    omega
  have value := payload_max_val_of_pos (by rw [ip]; omega) pmax
  have lengthMax : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl
  rw [ip, lengthMax] at value
  dsimp only
  split <;> scalar_tac

/-- **The check and IP agree.** In a state IP's invariant holds of, for a request under DF Do of `8 + len`
octets to `remote`, from a source IP has and on a route it has (`IpRouted`), IP's `header_for` answers
`TooLarge` exactly when `len` is over the remote family's part of `path_limits` with no table limit: the
path's own limit. -/
theorem ip_header_for_too_large_iff {R MB : Usize} {st : Stack R MB} {c e4 e6 g4 g6 q}
    (inv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 st.ip q)
    {remote : addresses.Address} {limits : Usize × Usize}
    (found : sockets.udp_calls.path_limits st remote (core.num.Usize.MAX, core.num.Usize.MAX) = ok limits)
    {send : fictionet_interface_datagrams.IpSend U32 Unit} (destination : send.destination = remote)
    (mode : send.df_mode = .Do) {len : Usize} (size : send.payload.val = 8 + len.val)
    (routed : IpRouted (StackEffect.stackMem R MB) st.ip.host send)
    {r : layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal}
    (run : Host.header_for (StackEffect.stackMem R MB) st.ip.host send = ok r) :
    (∃ most, r = .Never (.TooLarge most)) ↔ len.val > (familyPart remote limits).val := by
  cases routed with
  | @v4 d s probe hd dst source header =>
    rw [dst] at destination
    subst destination
    obtain ⟨entries, view, -⟩ := inv.pmtu4
    obtain ⟨pm, limit, -⟩ := IpLayerPmtu.payload_max4_native _ st.ip.host entries view (core.num.U32.from_be_bytes d)
    obtain ⟨low, high⟩ := payload_max4_bounds inv limit
    have part := path_part4 found limit (by omega) high
    dsimp only [familyPart]
    constructor
    · rintro ⟨most, rfl⟩
      have over : pm.val < send.payload.val := header_for_too_large4 _ dst mode limit high run
      omega
    · intro big
      have over : send.payload > pm := by show pm.val < send.payload.val; omega
      exact ⟨pm, Library.ok_inj (run.symm.trans (header_for_oversize4 _ source dst header limit over))⟩
  | @v6 d hop dst route =>
    rw [dst] at destination
    subst destination
    obtain ⟨entries, view, -⟩ := inv.pmtu
    obtain ⟨pm, limit, -⟩ := IpLayerPmtu.payload_max6_native _ st.ip.host entries view (core.num.U128.from_be_bytes d)
    obtain ⟨low, high, linked⟩ := payload_max6_bounds inv limit
    have part := path_part6 found limit (by omega) high
    dsimp only [familyPart]
    cases (IpEffect.header_for_effect _ _ _ _).mp run with
    | mixed destination' _ => cases destination'.symm.trans dst
    | zeroTtl destination' _ _ => cases destination'.symm.trans dst
    | unspecifiedRefused destination' _ _ _ _ _ => cases destination'.symm.trans dst
    | unspecified destination' _ _ _ _ _ _ => cases destination'.symm.trans dst
    | held destination' _ _ _ _ _ _ => cases destination'.symm.trans dst
    | anyIp destination' _ _ _ _ _ _ _ => cases destination'.symm.trans dst
    | unowned destination' _ _ _ _ _ _ => cases destination'.symm.trans dst
    | v6 destination' found' header =>
      rw [dst, addresses.Address.V6.injEq] at destination'
      subst destination'
      cases (IpEffect.hop6_for_effect _ _ _ _ _).mp found' with
      | noHop route' _ => cases Library.ok_inj (route.symm.trans route')
      | fits route' limit' within =>
        obtain rfl := Library.ok_inj (limit.symm.trans limit')
        have within' : send.payload.val ≤ pm.val := Nat.le_of_not_lt within
        cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
        | tooLarge over =>
          have : st.ip.host.payload_max.2.val < send.payload.val := over
          exfalso
          omega
        | now _ _ _ =>
          refine iff_of_false (by rintro ⟨_, e⟩; cases e) ?_
          omega
    | v6Refused destination' found' =>
      rw [dst, addresses.Address.V6.injEq] at destination'
      subst destination'
      cases (IpEffect.hop6_for_effect _ _ _ _ _).mp found' with
      | refused route' => cases Library.ok_inj (route.symm.trans route')
      | tooLarge route' limit' over =>
        obtain rfl := Library.ok_inj (limit.symm.trans limit')
        have : pm.val < send.payload.val := over
        exact iff_of_true ⟨_, rfl⟩ (by omega)

end Ip

end StackGlue.Poll
