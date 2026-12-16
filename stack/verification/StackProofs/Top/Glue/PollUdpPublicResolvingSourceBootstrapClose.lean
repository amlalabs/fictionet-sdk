import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapOrdinals
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseTransmit

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private theorem closeRowBootstrapFields (row : Socket U P) :
    (udpRowAfterClose row).bootstrap = .Off ∧ (udpRowAfterClose row).port = 0#u16 ∧
    (udpRowAfterClose row).checked4 = .Unchecked ∧ (udpRowAfterClose row).checked6 = .Unchecked := by
  unfold udpRowAfterClose
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- An accepted native close turns off its holder, but keeps every stored
bootstrap datagram, byte and queue position, including on a Leaving row. -/
theorem UdpCloseOutcome.bootstrap_table
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {handle : sockets.UdpHandle}
    {slot n : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    {tracked : List BootstrapUdpTracked} (closed : UdpCloseOutcome udp before after handle slot entries entry row)
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp tracked) :
    BootstrapUdpTable (udpMemOf udp) n after.udp tracked := by
  have readSame (i : Usize) (different : i ≠ slot) :
      (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i := by
    rw [closed.rows, ite_eq_right different]
  have selected (new : Socket U P) (read : (udpRowsOf udp).row after.udp.rows slot = ok (some new)) :
      new.bootstrap = .Off ∧ new.port = 0#u16 ∧ new.checked4 = .Unchecked ∧ new.checked6 = .Unchecked := by
    rw [closed.rows, ite_eq_left rfl] at read
    cases row with
    | none => cases Library.ok_inj read
    | some old =>
      have eq : udpRowAfterClose old = new := Option.some.inj (Library.ok_inj read)
      exact eq ▸ closeRowBootstrapFields old
  have holderRead (i : Usize) (row : Socket U P) (read : (udpRowsOf udp).row after.udp.rows i = ok (some row))
      (holder : row.bootstrap = .Acquiring) : (udpRowsOf udp).row before.udp.rows i = ok (some row) := by
    by_cases here : i = slot
    · subst i
      cases (selected row read).1.symm.trans holder
    · exact (readSame i here).symm.trans read
  refine ⟨closed.rowCount.trans table.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.ordered⟩
  · intro i new read
    obtain ⟨old, oldRead, sameTx, _⟩ := closed.transmit_before read
    rw [sameTx]
    exact table.views i old oldRead
  · intro i new read
    by_cases here : i = slot
    · subst i
      have fields := selected new read
      exact ⟨.inl fields.2.2.1, .inl fields.2.2.2⟩
    · exact table.checks i new ((readSame i here).symm.trans read)
  · intro i new es met pay read view m member
    obtain ⟨old, oldRead, sameTx, _⟩ := closed.transmit_before read
    rw [sameTx] at view
    exact table.families i old es met pay oldRead view m member
  · exact fun i row read h => table.holder i row (holderRead i row read h) h
  · intro i j owner other read h readOther apart
    have prior := holderRead i owner read h
    by_cases there : j = slot
    · subst j
      rw [(selected other readOther).2.1]
      exact Ne.symm (table.holder i owner prior h).1
    · exact table.alone i j owner other prior h ((readSame j there).symm.trans readOther) apart
  · intro uses
    rw [closed.fields]
    exact table.mode (uses.imp id fun ⟨i, row, read, h⟩ => ⟨i, row, holderRead i row read h, h⟩)
  · intro t member
    obtain ⟨old, read⟩ := table.present t member
    obtain ⟨next, nextRead, _, _⟩ := closed.transmit_after read
    exact ⟨next, nextRead⟩
  · intro t member new es met pay read view
    obtain ⟨old, oldRead, sameTx, _⟩ := closed.transmit_before read
    rw [sameTx] at view
    exact table.tracked t member old es met pay oldRead view
  · intro i new es met pay k m read view at_ boot
    obtain ⟨old, oldRead, sameTx, _⟩ := closed.transmit_before read
    rw [sameTx] at view
    exact table.complete i old es met pay k m oldRead view at_ boot

theorem bootstrapUdp_close_keeps_ordinals
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {n : Usize}
    {tracked : List BootstrapUdpTracked} {positions : List (Option BootstrapUdpOrdinal)}
    (occupied : UdpSocketOccupiedTable udp before n) (minted : handle.tag ≠ 0#u64)
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp tracked)
    (aligned : BootstrapUdpOrdinalAligned positions tracked)
    (run : sockets.udp_calls.UdpSockets.close udp before handle = ok (.Ok (), after)) :
    UdpSocketOccupiedTable udp after n ∧ BootstrapUdpTable (udpMemOf udp) n after.udp tracked ∧
    BootstrapUdpOrdinalAligned positions tracked ∧
    ∃ slot entries entry row, UdpCloseOutcome udp before after handle slot entries entry row := by
  obtain ⟨occupied', ⟨slot, entries, entry, row, closed⟩⟩ := udpSockets_close_outcome rows entriesLaw occupied minted run
  exact ⟨occupied', closed.bootstrap_table table, aligned, slot, entries, entry, row, closed⟩

#print axioms UdpCloseOutcome.bootstrap_table
#print axioms bootstrapUdp_close_keeps_ordinals

end StackGlue.Poll
