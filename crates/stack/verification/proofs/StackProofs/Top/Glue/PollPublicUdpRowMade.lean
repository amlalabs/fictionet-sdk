import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # When `add` makes a row

It makes one at most, when no row is free, and the new socket has it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
variable (layer : UdpStorageLaws (udpMemOf udp))
  (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)
include layer memory

private theorem found_made {before after : UdpSocks} {capacity rows : Usize} {sizes : QueueSizes} {found : Option Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (size : SizesFit sizes) (ran : UdpRowFound udp before sizes found after)
    (counted : (udpRowsOf udp).count after.udp.rows = ok rows) :
    rows.val = capacity.val ∨ rows.val = capacity.val + 1 ∧ (∀ at_, found = some at_ → at_ = capacity) ∧
      ∀ i held, ¬ UdpRowSuits udp before .NONE i held := by
  -- New queues for a row leave the number of rows.
  have fitted {host next : Udp UM U P Rows Addr} {at_ : Usize} {did : Bool} (gives : udp.AT_OPEN = ok true)
      (fits : UdpRowFitted udp host at_ sizes did next) : (udpRowsOf udp).count next.rows = (udpRowsOf udp).count host.rows :=
    ((fits.refit layer.rows memory size).1.reused gives size).count
  cases ran with
  | kept => exact .inl (congrArg _ (Library.ok_inj (counted.symm.trans table.rowCount)))
  | free gives _ fits => exact .inl (congrArg _ (Library.ok_inj (counted.symm.trans ((fitted gives fits).trans table.rowCount))))
  | full _ _ grew =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory table.rowCount
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    obtain ⟨_, again, same_⟩ := grown.count table.rowCount
    exact .inl (Library.ok_inj (counted.symm.trans again) ▸ same_)
  | made gives place looked grew fits =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory table.rowCount
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    obtain ⟨_, again, one⟩ := grown.count table.rowCount
    refine .inr ⟨Library.ok_inj (counted.symm.trans ((fitted gives fits).trans again)) ▸ one, fun at_ is => ?_,
      udpSockets_free_row_picked layer table looked⟩
    split at is <;> cases is
    exact Library.ok_inj (place.symm.trans table.rowCount)

include entriesLaw

/-- **`add` makes one row at most**, only when none was free, and it is the new socket's. -/
theorem UdpTableAdd.made {before after : UdpSocks} {capacity rows : Usize} {buffers : sockets.layout.UdpBuffers}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} (add : UdpTableAdd udp before buffers answer after)
    (table : UdpSocketOccupiedTable udp before capacity) (counted : (udpRowsOf udp).count after.udp.rows = ok rows) :
    rows.val = capacity.val ∨ rows.val = capacity.val + 1 ∧ (∀ h, answer = .Ok h → h.row.val = capacity.val) ∧
      ∃ swept, sockets.udp.UdpSockets.sweep_leaving udp before = ok swept ∧ ∀ i held, ¬ UdpRowSuits udp swept .NONE i held := by
  obtain ⟨_, ran, -, -, occupied, -⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory table
  cases add with
  | misfit => exact .inl (congrArg _ (Library.ok_inj (counted.symm.trans table.rowCount)))
  | full _ fit sweep _ found =>
    cases Library.ok_inj (sweep.symm.trans ran)
    exact (found_made layer memory occupied fit.2 found counted).imp_right fun ⟨one, _, none_⟩ => ⟨one, nofun, _, sweep, none_⟩
  | named _ fit sweep found _ _ _ named =>
    cases Library.ok_inj (sweep.symm.trans ran)
    cases named with
    | named row =>
      refine (found_made layer memory occupied fit.2 found counted).imp_right fun ⟨one, place, none_⟩ => ⟨one, ?_, _, sweep, none_⟩
      rintro _ ⟨⟩
      rw [← place _ rfl, row, U32.cast_Usize_val_eq]

end StackGlue.Poll
