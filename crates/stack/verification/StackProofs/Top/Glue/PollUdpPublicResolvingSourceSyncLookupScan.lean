import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex

/-! # What one native `queue_failed_v6` takes

Read as `PublicSourceScan`. The state gives which entry the native head was; the state
itself does not move here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Scan

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state says nothing of the report slot. -/
theorem PublicSourceDraining.slot {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ facts₀ n u l h q tagged entries lookups)
    (err : Option fictionet_interface_datagrams.SendRefusal) :
    PublicSourceDraining mem c₀ facts₀ n { u with send_error := err } l h q tagged entries lookups :=
  ⟨st.base, st.body, st.checks⟩

/-- Native `refuse` of the nonempty row `i`, the first whose lookup had failed. -/
theorem PublicSourceDraining.head_drop {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsSn mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n i : Usize} {u popped : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {sock : Socket U P}
    (st : PublicSourceDraining mem c₀ facts₀ n u l h q tagged entries lookups) (inside : i.val < n.val)
    (read : (uRowsSn mem).row u.rows i = ok (some sock)) (live : sock.tx.len ≠ 0#usize)
    (failed : sock.wait_v6 = .Failed) (before : NoFailedLookupBelow mem u.rows i.val)
    (refuse : Udp.refuse mem u i = ok popped) :
    ∃ d : PublicSourceDrop, d.slot = i ∧ popped = { u with rows := popped.rows } ∧
      PublicSourceHeadDrop mem n u.rows popped.rows entries lookups d := by
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo i sock inside read).tx
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
  | cons m es =>
    obtain ⟨tx', taken⟩ := refuse_takes_head laws read queue.view refuse
    refine ⟨⟨i, m, publicSourceOccAt entries i 0, (publicSourceOccAt entries i 0).bind fun _ => (lookups i).hop?⟩,
      rfl, taken.frame, inside, rfl, ?_, before,
      ⟨sock, tx', es, met, pay, read, taken.rowAt, queue.view, taken.view, failed, fun e he slot pos => ?_⟩,
      taken.rowOther, taken.count⟩
    · cases occ : publicSourceOccAt entries i 0 with
      | none => rfl
      | some _ =>
        have top : publicSourceAt entries i 0 = true := by rw [← publicSourceOccAt_isSome, occ]; rfl
        have head := st.body.heads i sock inside read live
        rw [top, failed] at head
        obtain ⟨hop, was⟩ := ColdWildcardLookup.native_failed head.symm
        exact ⟨hop, by dsimp only [Option.bind_some]; rw [was]; rfl, was⟩
    · obtain ⟨x, get, entry⟩ := queue.tracked e he slot
      rw [pos] at get
      obtain rfl := Option.some.inj get
      exact entry

/-- `queue_failed_v6` with the slot empty. -/
theorem PublicSourceDraining.scan_failed {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsSn mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ facts₀ n u l h q tagged entries lookups)
    (free : u.send_error = none) (run : Udp.queue_failed_v6 mem u = ok u') :
    ∃ first entries' lookups', PublicSourceScan mem n u u' entries lookups first entries' lookups' := by
  have count : (uRowsSn mem).count u.rows = ok n := st.body.count
  have readback := queue_failed_resolution_readback mem u u' n count run
  have below := queue_failed_first mem free run
  cases readback.1 with
  | unchanged => exact ⟨[], _, _, .nothing free (readback.2 free) rfl⟩
  | @queued i sock popped inside read failed live refuse =>
    obtain ⟨d, rfl, frame, drop⟩ := st.head_drop laws inside read live failed (below (by simp)) refuse
    refine ⟨[d], _, _, .took d free drop ?_⟩
    conv_lhs => rw [frame]

end Scan

end StackGlue.Poll
