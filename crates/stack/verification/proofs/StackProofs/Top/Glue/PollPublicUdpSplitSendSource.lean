import StackProofs.Top.Glue.UdpEndsRefused
import StackProofs.Top.Glue.PollPublicUdpSplitSendState
import UdpLayer.Lemmas.Sim.Readings

/-! # The source a reservation is for

`send_room` finds the addresses and the source check, and `send_written` queues them
as they were found. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- The check a row keeps for the family of `to_`. -/
def udpKeptCheck (row : Socket U P) : addresses.Address → SourceCheck
  | .V4 _ => row.checked4
  | .V6 _ => row.checked6

/-- Where the source `loc` and its check come from. `sources` are the interface's own sources that UDP
has read. -/
inductive UdpRoomSource (udp : sockets.UdpMemory UM UE U P Rows Addr) (sources : U32 × U128)
    (row : Socket U P) (to_ : sockets.udp.UdpTo) (loc : addresses.Address) (check : SourceCheck) : Prop
  /-- The call names it. -/
  | inCall (asked : to_.local = some loc)
      (checked : Socket.source_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row loc sources.1 sources.2 = ok check)
  /-- The socket is bound to it. -/
  | bound (asked : to_.local = none) (at_ : row.address = some loc) (checked : check = udpKeptCheck row loc)
  /-- The socket is bound to every address and the send has none: the unspecified address
  stands for it. -/
  | wildcard (asked : to_.local = none) (at_ : row.address = none) (zero : loc = udpZeroLike to_.remote.address)
      (checked : check = udpKeptCheck row loc)

/-- `udpSplitEnds_source`, once the source is known. -/
private theorem ends_of_source {udp : sockets.UdpMemory UM UE U P Rows Addr} {limits : Usize × Usize}
    {sources : U32 × U128} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize}
    {loc : addresses.Address} {check : SourceCheck}
    (found : sockets.udp_calls.ends_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      row to_ len limits sources = ok (.Ok (loc, check))) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ udpSameFamily loc to_.remote.address ∧
      len ≤ (match (generalizing := false) to_.remote.address with | .V4 _ => limits.1 | .V6 _ => limits.2) ∧
      UdpRoomSource udp sources row to_ loc check := by
  obtain ⟨limit4, limit6⟩ := limits
  obtain ⟨_, _⟩ := sources
  unfold sockets.udp_calls.ends_of at found
  split at found
  · cases Library.ok_inj found
  rename_i ports
  have ports' : row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 := by simpa using ports
  refine ⟨ports'.1, ports'.2, ?_⟩
  cases remote : to_.remote.address with
  | V4 r | V6 r =>
    simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at found
    split at found
    · cases Library.ok_inj found
    change (if len > _ then _ else _) = _ at found
    split at found
    · cases Library.ok_inj found
    rename_i small
    cases asked : to_.local with
    | none =>
      rw [asked] at found
      cases at_ : row.address with
      | none =>
        rw [at_] at found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj found))
        exact ⟨trivial, by simpa using small, .wildcard asked at_ (by rw [remote]; rfl) rfl⟩
      | some a =>
        rw [at_] at found
        cases a <;> first
          | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj found))
             exact ⟨trivial, by simpa using small, .bound asked at_ rfl⟩)
          | cases Library.ok_inj found
    | some a =>
      rw [asked] at found
      cases a <;> first
        | (obtain ⟨sc, source, found⟩ := Library.bind_ok_inv found
           obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj found))
           exact ⟨trivial, by simpa using small, .inCall asked source⟩)
        | cases Library.ok_inj found

/-- Every datagram `send_room` and `send_slice` take is from a bound port to a port that
is not zero, within what the Length field of its family allows, and its source is one of three: the source of
the send with the source `sourced` answers, the host's own when none was named. -/
theorem udpSplitEnds_source {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {im : _root_.Ip.Calls.IpMemory}
    {st : stackOn! lm im} {row : Socket U P}
    {to_ : sockets.udp.UdpTo} {len : Usize} {loc : addresses.Address} {check : SourceCheck}
    (found : udpSplitEnds udp table st row to_ len = ok (.Ok (loc, check))) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ udpSameFamily loc to_.remote.address ∧
      len ≤ (match (generalizing := false) to_.remote.address with | .V4 _ => udpMost.1 | .V6 _ => udpMost.2) ∧
      ∃ given, UdpSourced st row.address row.bootstrap to_ given ∧
        UdpRoomSource udp (table.udp.source4, table.udp.source6) row given loc check := by
  obtain ⟨given, sourced, ends⟩ := udpEndsFrom_inv found
  obtain ⟨port, remotePort, family, size, source⟩ := ends_of_source ends
  rw [sourced.remote] at remotePort family size
  exact ⟨port, remotePort, family, size, given, sourced, source⟩

/-- And it is no longer than the Length fields can say. -/
theorem udpSplitEnds_allowed {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {im : IpMemory}
    {st : stackOn! lm im} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize}
    {ends : addresses.Address × SourceCheck} (found : udpSplitEnds udp table st row to_ len = ok (.Ok ends)) :
    UdpLayerRfc.LengthAllowed to_.remote.address len := by
  obtain ⟨_, _, _, size, _⟩ := udpSplitEnds_source found
  have most := udpMost_val
  unfold UdpLayerRfc.LengthAllowed
  cases is : to_.remote.address <;> rw [is] at size <;>
    simp [UdpLayerRfc.toAddress, Udp.Host.Address.isV4, Udp.Host.lengthLimit, Udp.headerLen] <;> scalar_tac

/-- A datagram that may go has at most 65,535 octets. -/
theorem udpEnds_short {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {im : IpMemory}
    {st : stackOn! lm im} {row : Socket U P} {mode : fictionet_interface_datagrams.DfMode} {to_ : sockets.udp.UdpTo}
    {len : Usize} {ends : addresses.Address × SourceCheck}
    (found : udpSendEnds udp table st mode row to_ len = ok (.Ok ends)) : len.val ≤ 65535 := by
  have small := (udpSplitEnds_allowed (udpSendEnds_taken found)).small
  simp only [Udp.maxLength] at small
  omega

/-- So its length isn't the mark for no reservation. -/
theorem udpEnds_counted {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {im : IpMemory}
    {st : stackOn! lm im} {row : Socket U P} {mode : fictionet_interface_datagrams.DfMode} {to_ : sockets.udp.UdpTo}
    {len : Usize} {ends : addresses.Address × SourceCheck}
    (found : udpSendEnds udp table st mode row to_ len = ok (.Ok ends)) : len ≠ core.num.Usize.MAX := by
  rintro rfl
  have short := udpEnds_short found
  rw [show (core.num.Usize.MAX).val = Usize.max from rfl] at short
  scalar_tac

/-- And its options and its data are counted exactly. -/
theorem udpWhole_val {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {im : IpMemory}
    {st : stackOn! lm im} {row : Socket U P} {entry : sockets.UdpEntry} {to_ : sockets.udp.UdpTo} {len : Usize}
    {ends : addresses.Address × SourceCheck}
    (found : udpSendEnds udp table st entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends)) :
    (udpWhole entry len).val = len.val + entry.ip_options.count.len.val := by
  have short := udpEnds_short found
  have sum := Library.usize_sat_add_val len (UScalar.cast .Usize entry.ip_options.count.len)
  rw [U8.cast_Usize_val_eq] at sum
  unfold udpWhole at short ⊢
  scalar_tac

/-- And it goes to a remote that a datagram may go to. -/
theorem udpSplitEnds_remote {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {im : IpMemory}
    {st : stackOn! lm im} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize}
    {ends : addresses.Address × SourceCheck} (found : udpSplitEnds udp table st row to_ len = ok (.Ok ends)) :
    remoteGiven to_.remote.address := by
  obtain ⟨_, sourced, ends⟩ := udpEndsFrom_inv found
  exact sourced.remote ▸ ends_of_remote ends

end StackGlue.Poll
