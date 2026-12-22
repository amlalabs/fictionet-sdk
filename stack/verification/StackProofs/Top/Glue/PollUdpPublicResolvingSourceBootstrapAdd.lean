import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapOrdinals
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddCompatibility
import FictionetStack.Groups.sockets_SocketSet_add_udp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private theorem bootstrapUdpTable_of_reclaim {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} {slot n : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    {oldRow : Option (Socket U P)} {tracked : List BootstrapUdpTracked}
    (readOld : (udpRowsOf udp).row before.udp.rows slot = ok oldRow)
    (reclaimed : UdpReclaimBranch udp before after slot entries entry oldRow)
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp tracked) :
    BootstrapUdpTable (udpMemOf udp) n after.udp tracked := by
  cases reclaimed with
  | kept _ same => simpa [same] using table
  | freed _ _ fields _ count rows =>
    let update := fun (i : Usize) (row : Socket U P) => if i = slot then { row with deferred := false } else row
    have oldToNew (i : Usize) (old : Socket U P)
        (read : (udpRowsOf udp).row before.udp.rows i = ok (some old)) :
        (udpRowsOf udp).row after.udp.rows i = ok (some (update i old)) := by
      rw [rows]
      by_cases here : i = slot
      · subst i
        obtain rfl := Library.ok_inj (readOld.symm.trans read)
        simp [update]
      · simp [update, here, read]
    have newToOld (i : Usize) (new : Socket U P)
        (read : (udpRowsOf udp).row after.udp.rows i = ok (some new)) :
        ∃ old, (udpRowsOf udp).row before.udp.rows i = ok (some old) ∧ new = update i old := by
      rw [rows] at read
      by_cases here : i = slot
      · subst i
        rw [ite_eq_left rfl] at read
        cases oldRow with
        | none => cases Library.ok_inj read
        | some old =>
          have eq : { old with deferred := false } = new := Option.some.inj (Library.ok_inj read)
          exact ⟨old, readOld, by simpa [update] using eq.symm⟩
      · exact ⟨new, by simpa [here] using read, by simp [update, here]⟩
    have tx i old : (update i old).tx = old.tx := by unfold update; split <;> rfl
    have mode i old : (update i old).bootstrap = old.bootstrap := by unfold update; split <;> rfl
    have port i old : (update i old).port = old.port := by unfold update; split <;> rfl
    refine ⟨count.trans table.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.ordered⟩
    · intro i new read
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      rw [tx]
      exact table.views i old prior
    · intro i new read
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      unfold update
      split <;> exact table.checks i old prior
    · intro i new es met pay read view m member
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      rw [tx] at view
      exact table.families i old es met pay prior view m member
    · intro i new read holding
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      rw [mode] at holding
      have props := table.holder i old prior holding
      unfold update
      split <;> exact props
    · intro i j new other read holding otherRead distinct
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      obtain ⟨oldOther, otherPrior, rfl⟩ := newToOld j other otherRead
      rw [mode] at holding
      rw [port, port]
      exact table.alone i j old oldOther prior holding otherPrior distinct
    · intro active
      rw [fields]
      refine table.mode (active.imp id ?_)
      rintro ⟨i, new, read, holding⟩
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      exact ⟨i, old, prior, (mode i old).symm.trans holding⟩
    · intro t member
      obtain ⟨old, read⟩ := table.present t member
      exact ⟨update t.occ.slot old, oldToNew _ old read⟩
    · intro t member new es met pay read view
      obtain ⟨old, prior, rfl⟩ := newToOld t.occ.slot new read
      rw [tx] at view
      exact table.tracked t member old es met pay prior view
    · intro i new es met pay k m read view at_ boot
      obtain ⟨old, prior, rfl⟩ := newToOld i new read
      rw [tx] at view
      exact table.complete i old es met pay k m prior view at_ boot

private theorem bootstrapUdpTable_reclaim {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {slot n : Usize} {tracked : List BootstrapUdpTracked}
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp tracked)
    (run : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) :
    BootstrapUdpTable (udpMemOf udp) n after.udp tracked := by
  obtain ⟨entries, _, entriesRead, _, _⟩ := entriesLaw before.entries
  cases picked : entries[slot]? with
  | none =>
    have noLeaving : sockets.udp.UdpSockets.leaving udp before slot = ok false := by
      unfold sockets.udp.UdpSockets.leaving
      rw [slice_getElem?_eq_val] at picked
      simp [entriesRead, core.slice.Slice.get, picked]
    unfold sockets.udp.UdpSockets.free_if_settled at run
    simp only [noLeaving, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    obtain rfl := Library.ok_inj run
    exact table
  | some entry =>
    obtain ⟨_, read, branch⟩ := udpSockets_reclaim_exact rows entriesLaw entriesRead picked run
    exact bootstrapUdpTable_of_reclaim read branch table

theorem UdpAddScan.bootstrap_table {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {capacity at_ : Usize} {tracked : List BootstrapUdpTracked}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before at_ answer after)
    (table : BootstrapUdpTable (udpMemOf udp) capacity before.udp tracked) :
    BootstrapUdpTable (udpMemOf udp) capacity after.udp tracked := by
  induction scan with
  | end_ => exact table
  | passed _ _ reclaim _ fields _ ih =>
    have mid := bootstrapUdpTable_reclaim rows entriesLaw table reclaim
    apply ih
    rw [fields]
    exact mid
  | unrepresentable _ _ reclaim _ mint _ ih =>
    have mid := bootstrapUdpTable_reclaim rows entriesLaw table reclaim
    apply ih
    rw [mint.fields]
    exact mid
  | returned _ reclaim _ mint =>
    have mid := bootstrapUdpTable_reclaim rows entriesLaw table reclaim
    rw [mint.fields]
    exact mid

theorem bootstrapUdp_add_keeps_ordinals
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {capacity : Usize}
    {tracked : List BootstrapUdpTracked} {positions : List (Option BootstrapUdpOrdinal)}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (occupied : UdpSocketOccupiedTable udp before.udp capacity)
    (table : BootstrapUdpTable (udpMemOf udp) capacity before.udp.udp tracked)
    (aligned : BootstrapUdpOrdinalAligned positions tracked)
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    UdpAddScan udp capacity before.udp 0#usize answer after.udp ∧
    UdpSocketOccupiedTable udp after.udp capacity ∧
    BootstrapUdpTable (udpMemOf udp) capacity after.udp.udp tracked ∧ BootstrapUdpOrdinalAligned positions tracked := by
  unfold sockets.SocketSet.add_udp at run
  obtain ⟨⟨_, _⟩, add, done⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj done
  obtain ⟨scan, occupied'⟩ := udpSockets_add_native_exact rows entriesLaw occupied add
  exact ⟨scan, occupied', scan.bootstrap_table rows entriesLaw table, aligned⟩

#print axioms UdpAddScan.bootstrap_table
#print axioms bootstrapUdp_add_keeps_ordinals

end StackGlue.Poll
