import StackProofs.Top.Glue.PollPublicUdpSplitSendState
import UdpLayer.Lemmas.Sim.Readings

/-! # The source a reservation is for

`send_room` finds the addresses and the source check, and `send_written` queues them
as they were found. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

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

def udpSameFamily : addresses.Address → addresses.Address → Prop
  | .V4 _, .V4 _ | .V6 _, .V6 _ => True
  | _, _ => False

/-- Where the source `loc` and its check come from. -/
inductive UdpRoomSource (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P)
    (to_ : sockets.udp.UdpTo) (loc : addresses.Address) (check : SourceCheck) : Prop
  /-- The call names it. -/
  | inCall (asked : to_.local = some loc)
      (checked : Socket.source_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row loc = ok check)
  /-- The socket is bound to it. -/
  | bound (asked : to_.local = none) (at_ : row.address = some loc) (checked : check = udpKeptCheck row loc)
  /-- The socket is bound to every address and the send has none: the unspecified address
  stands for it. -/
  | wildcard (asked : to_.local = none) (at_ : row.address = none) (zero : loc = udpZeroLike to_.remote.address)
      (checked : check = udpKeptCheck row loc)

/-- `Socket.source_of` answers for every row and address. -/
theorem udpSource_of_ok {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (row : Socket M P)
    (loc : addresses.Address) : ∃ check, Socket.source_of refM mutM refP mutP row loc = ok check := by
  obtain ⟨b1, h1⟩ : ∃ b, unspecified loc = ok b := by
    cases loc <;> simp [unspecified, lift]
  have h2 : ∀ a, ∃ b, bound_to (some a) loc = ok b := fun a => ⟨_, UdpLayerSim.bound_to_some_eq a loc⟩
  have tail : ∀ b : Bool, ∃ check, (if b then (match (generalizing := false) loc with | .V4 _ => ok row.checked4 | .V6 _ => ok row.checked6)
      else ok SourceCheck.Unchecked) = ok check := by
    intro b; cases b <;> cases loc <;> exact ⟨_, rfl⟩
  have bound : ∃ check, (do
      let bound ← (match (generalizing := false) row.address with | none => unspecified loc | some _ => bound_to row.address loc)
      if bound then (match (generalizing := false) loc with | .V4 _ => ok row.checked4 | .V6 _ => ok row.checked6)
        else ok SourceCheck.Unchecked) = ok check := by
    cases row.address with
    | none => dsimp only; rw [h1, Std.bind_ok]; exact tail b1
    | some a => obtain ⟨b, hb⟩ := h2 a; dsimp only; rw [hb, Std.bind_ok]; exact tail b
  unfold Socket.source_of
  cases row.bootstrap with
  | Off => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; exact bound
  | Acquiring =>
    cases loc with
    | V6 a => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; exact bound
    | V4 a =>
      by_cases zero : core.num.U32.from_be_bytes a = 0#u32
      · simp only [lift, Std.bind_ok, ↓reduceIte, zero]; exact ⟨_, rfl⟩
      · simp only [lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, zero]; exact bound

/-- `udpSplitEnds_source`, once the source is known. -/
private theorem ends_of_source {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {row : Socket U P}
    {to_ : sockets.udp.UdpTo} {len : Usize} {loc rem : addresses.Address} {check : SourceCheck}
    (found : sockets.udp_calls.ends_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      row to_ len (table.payload4_max, table.payload6_max) = ok (.Ok (loc, rem, check))) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ rem = to_.remote.address ∧ udpSameFamily loc rem ∧
      len ≤ (match (generalizing := false) rem with | .V4 _ => table.payload4_max | .V6 _ => table.payload6_max) ∧
      UdpRoomSource udp row to_ loc check := by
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
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj found))
        exact ⟨rfl, trivial, by simpa using small, .wildcard asked at_ (by rw [remote]; rfl) rfl⟩
      | some a =>
        rw [at_] at found
        cases a <;> first
          | (obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj found))
             exact ⟨rfl, trivial, by simpa using small, .bound asked at_ rfl⟩)
          | cases Library.ok_inj found
    | some a =>
      rw [asked] at found
      cases a <;> first
        | (obtain ⟨sc, source, found⟩ := Library.bind_ok_inv found
           obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj found))
           exact ⟨rfl, trivial, by simpa using small, .inCall asked source⟩)
        | cases Library.ok_inj found

/-- Every datagram `send_room` and `send_slice` take is from a bound port to a port that
is not zero, within the size for its family, and its source is one of three: the source of
the send as `sourced` gives it back, which has the host's own when none was named. -/
theorem udpSplitEnds_source {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {RS MS : Usize}
    {st : fictionet_stack.Stack RS MS} {row : Socket U P}
    {to_ : sockets.udp.UdpTo} {len : Usize} {loc rem : addresses.Address} {check : SourceCheck}
    (found : udpSplitEnds udp table st row to_ len = ok (.Ok (loc, rem, check))) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ rem = to_.remote.address ∧ udpSameFamily loc rem ∧
      len ≤ (match (generalizing := false) rem with | .V4 _ => table.payload4_max | .V6 _ => table.payload6_max) ∧
      ∃ given, UdpSourced st row.address to_ given ∧ UdpRoomSource udp row given loc check := by
  obtain ⟨given, sourced, ends⟩ := udpEndsFrom_inv found
  obtain ⟨port, remotePort, remote, family, size, source⟩ := ends_of_source ends
  rw [sourced.remote] at remotePort remote
  exact ⟨port, remotePort, remote, family, size, given, sourced, source⟩

/-- `udpSplitEnds_again`, once the source is known. -/
private theorem ends_of_again {udp : sockets.UdpMemory UM UE U P Rows Addr} {table now : UdpSocks}
    {row later : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize} {loc rem : addresses.Address}
    {check : SourceCheck} (found : sockets.udp_calls.ends_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      row to_ len (table.payload4_max, table.payload6_max) = ok (.Ok (loc, rem, check)))
    (port : later.port = row.port) (address : later.address = row.address) :
    (∃ check', sockets.udp_calls.ends_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      later to_ len (now.payload4_max, now.payload6_max) = ok (.Ok (loc, rem, check')) ∧
      (later.checked4 = row.checked4 → later.checked6 = row.checked6 → later.bootstrap = row.bootstrap →
        check' = check)) ∨
      sockets.udp_calls.ends_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      later to_ len (now.payload4_max, now.payload6_max) = ok (.Err .TooLarge) ∨
      (∃ r, to_.remote.address = .V6 r ∧ now.payload6_max = 0#usize ∧
        sockets.udp_calls.ends_of (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      later to_ len (now.payload4_max, now.payload6_max) = ok (.Err .Unaddressable)) := by
  obtain ⟨p1, p2, rfl, family, _, source⟩ := ends_of_source found
  have ports : ¬ ((decide (later.port = 0#u16) || decide (to_.remote.port = 0#u16)) = true) := by
    rw [port]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; exact ⟨p1, p2⟩
  have nonzero := found
  unfold sockets.udp_calls.ends_of at nonzero ⊢
  rw [ite_eq_right (by rw [← port]; exact ports)] at nonzero
  rw [ite_eq_right ports]
  cases remote : to_.remote.address with
  | V4 r =>
    simp only [remote, lift, Std.bind_ok] at nonzero ⊢
    split at nonzero
    · cases Library.ok_inj nonzero
    rename_i notZero
    rw [ite_eq_right notZero]
    by_cases big : len > now.payload4_max
    · right; left
      change (if len > _ then _ else _) = _
      rw [ite_eq_left big]
    left
    rw [remote] at family
    cases source with
    | inCall asked checked =>
      obtain ⟨sc, hsc⟩ := udpSource_of_ok (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst later loc
      refine ⟨sc, ?_, fun c4 c6 boot => ?_⟩
      · change (if len > _ then _ else _) = _
        rw [ite_eq_right big, asked]
        cases loc with
        | V6 _ => exact family.elim
        | V4 _ => dsimp only; rw [hsc, Std.bind_ok]
      · unfold Socket.source_of at hsc checked
        rw [c4, c6, boot, address, checked] at hsc
        exact (Library.ok_inj hsc).symm
    | bound asked at_ checked =>
      refine ⟨udpKeptCheck later loc, ?_, fun c4 c6 _ => ?_⟩
      · change (if len > _ then _ else _) = _
        rw [ite_eq_right big, asked, address, at_]
        cases loc with
        | V6 _ => exact family.elim
        | V4 _ => rfl
      · rw [checked]; cases loc <;> assumption
    | wildcard asked at_ zero checked =>
      refine ⟨udpKeptCheck later loc, ?_, fun c4 c6 _ => ?_⟩
      · change (if len > _ then _ else _) = _
        rw [ite_eq_right big, asked, address, at_, zero, remote]; rfl
      · rw [checked]; cases loc <;> assumption
  | V6 r =>
    simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at nonzero ⊢
    split at nonzero
    · cases Library.ok_inj nonzero
    rename_i notZero
    have notZeroAddr : core.num.U128.from_be_bytes r ≠ 0#u128 := (by simpa using notZero : _ ∧ _).1
    by_cases off : now.payload6_max = 0#usize
    · right; right
      refine ⟨r, rfl, off, ?_⟩
      simp [off]
    have notZeroNow : ¬ ((decide (core.num.U128.from_be_bytes r = 0#u128) || decide (now.payload6_max = 0#usize)) = true) := by
      simp [notZeroAddr, off]
    rw [ite_eq_right notZeroNow]
    by_cases big : len > now.payload6_max
    · right; left
      rw [ite_eq_left big]
    left
    rw [remote] at family
    cases source with
    | inCall asked checked =>
      obtain ⟨sc, hsc⟩ := udpSource_of_ok (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst later loc
      refine ⟨sc, ?_, fun c4 c6 boot => ?_⟩
      · rw [ite_eq_right big, asked]
        cases loc with
        | V4 _ => exact family.elim
        | V6 _ => dsimp only; rw [hsc, Std.bind_ok]
      · unfold Socket.source_of at hsc checked
        rw [c4, c6, boot, address, checked] at hsc
        exact (Library.ok_inj hsc).symm
    | bound asked at_ checked =>
      refine ⟨udpKeptCheck later loc, ?_, fun c4 c6 _ => ?_⟩
      · rw [ite_eq_right big, asked, address, at_]
        cases loc with
        | V4 _ => exact family.elim
        | V6 _ => rfl
      · rw [checked]; cases loc <;> assumption
    | wildcard asked at_ zero checked =>
      refine ⟨udpKeptCheck later loc, ?_, fun c4 c6 _ => ?_⟩
      · rw [ite_eq_right big, asked, address, at_, zero, remote]; rfl
      · rw [checked]; cases loc <;> assumption

/-- What native code finds for the same request later, at a row with the same port and
address, while the host answers the same source for it: the same addresses, with the check
the row gives then, `TooLarge` when the sizes shrank, or `Unaddressable` when IPv6 is
disabled (`payload6_max = 0`). The check is the same one while the row's checks and its
bootstrap permission are. A datagram is queued with the check found when it is committed. -/
theorem udpSplitEnds_again {udp : sockets.UdpMemory UM UE U P Rows Addr} {table now : UdpSocks} {RS MS : Usize}
    {st stNow : fictionet_stack.Stack RS MS}
    {row later : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize} {loc rem : addresses.Address}
    {check : SourceCheck} (found : udpSplitEnds udp table st row to_ len = ok (.Ok (loc, rem, check)))
    (port : later.port = row.port) (address : later.address = row.address)
    (answers : sockets.udp_calls.sourced stNow row.address to_ = sockets.udp_calls.sourced st row.address to_) :
    (∃ check', udpSplitEnds udp now stNow later to_ len = ok (.Ok (loc, rem, check')) ∧
      (later.checked4 = row.checked4 → later.checked6 = row.checked6 → later.bootstrap = row.bootstrap →
        check' = check)) ∨
      udpSplitEnds udp now stNow later to_ len = ok (.Err .TooLarge) ∨
      (∃ r, to_.remote.address = .V6 r ∧ now.payload6_max = 0#usize ∧
        udpSplitEnds udp now stNow later to_ len = ok (.Err .Unaddressable)) := by
  obtain ⟨given, sourced, ends⟩ := Library.bind_ok_inv found
  have remote := (sourced_spec sourced).remote
  have again := ends_of_again (now := now) ends port address
  rw [remote] at again
  unfold udpSplitEnds udpEndsFrom
  simp only [address, answers, sourced, Std.bind_ok]
  exact again

end StackGlue.Poll
