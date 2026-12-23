import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateEntry
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeStorage

/-! # No send makes a late entry

A send marks its entry `.Held` only when the native check answers that at the call that
queues it, `send_written` too: it judges the datagram anew. An entry is late only once the
host lost the address after that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A row's own two checks are true of the host `u` keeps: `.Held` only where the native
check answers it now, for the address the row is bound to or for zero. -/
def UdpRowHeldTrue (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) (row : Socket U P) : Prop :=
  ∀ local_, (row.address = some local_ ∨ row.address = none ∧ unspecified local_ = ok true) →
    udpKeptCheck row local_ = .Held → udpCheckNow mem u local_ = ok .Held

/-- Native code finds the check `.Held` for a datagram only when the native check answers it
at that moment. -/
theorem udpSockets_send_held {before : UdpSocks} {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize}
    {loc rem : addresses.Address} (true_ : UdpRowHeldTrue (memOf udp) before.udp row)
    (found : udpSplitEnds udp before st row to_ len = ok (.Ok (loc, rem, .Held))) :
    udpCheckNow (memOf udp) before.udp loc = ok .Held ∧ same_family loc rem = ok true := by
  obtain ⟨_, _, _, family, _, given, _, source⟩ := udpSplitEnds_source found
  refine ⟨?_, by cases loc <;> cases rem <;> first | rfl | exact family.elim⟩
  cases source with
  | bound _ at_ checked => exact true_ loc (.inl at_) checked.symm
  | wildcard _ at_ zero checked =>
    refine true_ loc (.inr ⟨at_, ?_⟩) checked.symm
    rw [zero]; cases given.remote.address <;> simp [udpZeroLike, unspecified, lift] <;> decide
  | inCall _ checked =>
    have done_ : ∀ bound, (row.address = none → unspecified loc = ok bound) →
        (∀ x, row.address = some x → bound_to (some x) loc = ok bound) →
        (bound = true → udpKeptCheck row loc = .Held) → bound = true →
        udpCheckNow (memOf udp) before.udp loc = ok .Held := by
      intro bound none_ some_ kept yes
      subst yes
      refine true_ loc ?_ (kept rfl)
      cases address : row.address with
      | none => exact .inr ⟨rfl, none_ address⟩
      | some x =>
        have reads := some_ x address
        rw [UdpLayerSim.bound_to_some_eq] at reads
        exact .inl (congrArg some (by simpa using Library.ok_inj reads))
    unfold Socket.source_of at checked
    have last : ∀ {bound : Bool} {r : Result SourceCheck}, (bound = true → r = ok (udpKeptCheck row loc)) →
        (bound = false → r = ok .Unchecked) → r = ok .Held →
        bound = true ∧ udpKeptCheck row loc = .Held := by
      intro bound r yes no is_
      cases bound with
      | false => cases Library.ok_inj ((no rfl).symm.trans is_)
      | true => exact ⟨rfl, Library.ok_inj ((yes rfl).symm.trans is_)⟩
    obtain ⟨b, _, checked⟩ := Library.bind_ok_inv checked
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at checked
      obtain ⟨bound, reads, checked⟩ := Library.bind_ok_inv checked
      obtain ⟨yes, kept⟩ := last (bound := bound) (fun h => by rw [h]; cases loc <;> rfl) (fun h => by rw [h]; rfl) checked
      exact done_ bound (fun h => by rw [h] at reads; exact reads) (fun x h => by rw [h] at reads; exact reads)
        (fun _ => kept) yes
    | true =>
      simp only [↓reduceIte] at checked
      obtain ⟨b1, _, checked⟩ := Library.bind_ok_inv checked
      cases b1 with
      | true => simp only [↓reduceIte] at checked; cases Library.ok_inj checked
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at checked
        obtain ⟨bound, reads, checked⟩ := Library.bind_ok_inv checked
        obtain ⟨yes, kept⟩ := last (bound := bound) (fun h => by rw [h]; cases loc <;> rfl) (fun h => by rw [h]; rfl) checked
        exact done_ bound (fun h => by rw [h] at reads; exact reads) (fun x h => by rw [h] at reads; exact reads)
          (fun _ => kept) yes

end StackGlue.Poll
