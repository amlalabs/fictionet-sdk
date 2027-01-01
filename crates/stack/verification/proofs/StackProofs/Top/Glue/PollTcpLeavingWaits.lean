import StackProofs.Top.Glue.PollTcpLeavingKept
import StackProofs.Top.Glue.PollTcpLeft

/-! # The memory of a row that its socket left, in TIME-WAIT

`TcpWaitsFrom`: such a row after a step has no memory, or a socket had left it before and it was in TIME-WAIT then. So is it
after a poll that ends with its sweep, after `remove_tcp` and `release_tcp`, and after a step that lets no socket go. This is
where a row takes its memory at an open. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (PlaceRests slotSome_of_read)
open TcpProtoSpec.HostCalls (rowPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O} {at_ : Usize}
  {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

def TcpWaitsFrom (tcp : sockets.TcpMemory TM TE B G C O) (one two : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  ∀ i, sockets.tcp.TcpSockets.leaving tcp two i = ok true →
    PlaceRests tcp.fictionet_layer_tcpmemoryMemoryInst two.host i →
      ¬ (rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst two.host.rows i.val).HasMemory ∨
        sockets.tcp.TcpSockets.leaving tcp one i = ok true ∧ PlaceRests tcp.fictionet_layer_tcpmemoryMemoryInst one.host i

theorem TcpWaitsFrom.refl (table : sockets.tcp.TcpSockets TM TE B G C O) : TcpWaitsFrom tcp table table :=
  fun _ leaves rests => .inr ⟨leaves, rests⟩

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem TcpLeavingStays.waits (stays : TcpLeavingStays tcp one two)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count two.host.rows = ok n) :
    TcpWaitsFrom tcp one two := by
  rintro i leaves ⟨row, read, orphaned, waits⟩
  have left := stays.leaves i leaves
  obtain ⟨old, held, stands, -⟩ := stays.rows i row left (slotSome_of_read laws counted read)
  exact .inr ⟨left, old, held.choose_spec.2.2, stands.orphaned ▸ orphaned, stands.state ▸ waits⟩

theorem TcpLeft.waits (left : TcpLeft tcp at_ one two) (gives : tcp.AT_OPEN = ok true)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count two.host.rows = ok n) :
    TcpWaitsFrom tcp one two := by
  rintro i leaves ⟨row, read, rests⟩
  have slot := slotSome_of_read laws counted read
  by_cases own : i = at_
  · subst own
    exact .inl (left.bare gives leaves row slot ⟨row, read, rests⟩)
  · obtain ⟨was, old, held, same⟩ := left.others i row own leaves slot
    rw [same] at rests
    exact .inr ⟨was, old, held.choose_spec.2.2, rests⟩

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)

variable (memory : TcpMemoryLaws tcp) (gives : tcp.AT_OPEN = ok true)
include tcpEntries memory gives

/-- A poll that ends with its sweep. -/
theorem TcpTablePolled.waits {reads : U64} (moved : TcpTablePolled tcp udp reads one after)
    (untouched : after.tcp.touched = false) (kept : TcpLeavingKept tcp one)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.tcp.host.rows = ok n) :
    TcpWaitsFrom tcp one after.tcp := by
  have still {mid : sockets.tcp.TcpSockets TM TE B G C O} (phases : TcpSocketsPolled tcp reads one mid)
      (off : mid.touched = false) := (phases.leaving_stays tcpEntries laws (phases.untouched laws off).2).waits laws
  cases moved with
  | polled phases => exact still phases untouched counted
  | swept phases sweep same_ =>
    rw [same_] at counted ⊢
    cases finish_egress_poll_ended tcpEntries sweep with
    | untouched off same => rw [same] at counted ⊢; exact still phases off counted
    | unasked off _ entries =>
      exact fun i leaves => ((phases.leaving_kept tcpEntries laws kept).gone off i (leaving_of_meta tcpEntries entries leaves)).elim
    | settled _ _ _ _ settle =>
      exact fun i leaves rests => .inl (settle_pending_bare laws tcpEntries memory gives settle leaves counted rests)

end StackGlue.Poll
