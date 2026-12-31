import StackProofs.Top.Glue.PollPublicReachedSettingsSteps
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptionsReach

/-! # The stored TCP timeouts fit a `Duration` after any sequence of calls

After any sequence of public calls on a new socket set, `options` answers for
every handle. Nothing is asked of the handles, the times, the interface or the
device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entriesLaw

/-- A write of one entry that leaves its settings, or makes it new, and one more empty entry keep the
stored timeouts fitting. -/
theorem tcpTableSettingsFit_frame : TcpSettingsFrame tcp (TcpTableSettingsFit tcp) where
  same fit kept := TcpTableSettingsFit.same_entries fit kept
  forgot rooms fit := by
    intro final read i entry found
    obtain ⟨_, _, was, now, _, same⟩ := rooms.read entriesLaw
    cases Library.ok_inj (now.symm.trans read)
    obtain ⟨_, at_, rfl⟩ := same i entry found
    exact (fit was at_ :)
  written {before entries back slot next} fit lent left := by
    obtain ⟨actual, restore, readBefore, native, readBack⟩ := entriesLaw before.entries
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
    cases next with
    | some new =>
      refine fit.written entriesLaw lent rfl ?_
      rcases left new rfl with ⟨fresh, _⟩ | ⟨old, at_, same, _⟩
      · rw [fresh]; exact tcpSettingsFit_new
      · rw [same]; exact fit readBefore at_
    | none =>
      have same : (actual.set_opt slot none).val = actual.val := by
        rw [Slice.set_opt_val_eq]
        generalize actual.val = l
        generalize slot.val = k
        induction l generalizing k with
        | nil => cases k <;> rfl
        | cons hd tl ih => cases k <;> simp [List.set_opt, ih]
      intro finish read i entry found
      obtain rfl := Library.ok_inj (read.symm.trans (readBack _ (by simp [Slice.length])))
      rw [same] at found
      exact fit readBefore found
  grown fit grown := by
    intro final read i entry found
    rcases grown.entry entriesLaw read found with ⟨_, was, at_⟩ | rfl
    · exact fit was at_
    · rw [sockets.TcpEntry.EMPTY]; exact tcpSettingsFit_new

theorem tcpTableSettingsFit_set : TcpSettingsSet tcp (TcpTableSettingsFit tcp) := by
  intro _ _ _ _ _ ran fit _
  exact TcpTableSettingsFit.set_options entriesLaw fit ran

/-- One public call keeps the stored timeouts fitting. -/
theorem SocketSetStep.keeps_settings_fit
    (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : StackEffect.StorageSliceVec.TcpMemoryLaws tcp)
    {before after : Socks} (step : SocketSetStep tcp udp before after)
    (fit : TcpTableSettingsFit tcp before.tcp) : TcpTableSettingsFit tcp after.tcp := by
  intro _
  exact (tcpTableSettingsFit_frame entriesLaw).step (tcpTableSettingsFit_set entriesLaw) laws memory step fit

#print axioms SocketSetStep.keeps_settings_fit
end StackGlue.Poll
