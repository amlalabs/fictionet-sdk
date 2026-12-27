import StackProofs.Top.Glue.PollUdpRetainedBundleState

/-! # The retained table over rows that differ in the deferral mark alone -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsDf (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `next` differs from `s` in its rows alone, and each row reads as before or with another deferral
mark: the table stays a retained one. -/
theorem RetainedUdpNormalBody.with_deferrals {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s next : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (fields : next = { s with rows := next.rows })
    (count : (uRowsDf mem).count next.rows = (uRowsDf mem).count s.rows)
    (row : ∀ i, (uRowsDf mem).row next.rows i = (uRowsDf mem).row s.rows i ∨
      ∃ old mark, (uRowsDf mem).row s.rows i = ok (some old) ∧
        (uRowsDf mem).row next.rows i = ok (some { old with deferred := mark })) :
    RetainedUdpNormalBody mem c next q ups n tagged := by
  have onward : ∀ {i old}, (uRowsDf mem).row s.rows i = ok (some old) →
      ∃ mark, (uRowsDf mem).row next.rows i = ok (some { old with deferred := mark }) := by
    intro i old read
    rcases row i with kept | ⟨old', mark, read', now⟩
    · exact ⟨old.deferred, kept.trans read⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
      exact ⟨mark, now⟩
  have back : ∀ {i new}, (uRowsDf mem).row next.rows i = ok (some new) →
      ∃ old mark, (uRowsDf mem).row s.rows i = ok (some old) ∧ new = { old with deferred := mark } := by
    intro i new read
    rcases row i with kept | ⟨old, mark, read', now⟩
    · exact ⟨new, new.deferred, kept.symm.trans read, rfl⟩
    · exact ⟨old, mark, read', Option.some.inj (Library.ok_inj (read.symm.trans now))⟩
  have none_ : ∀ {i}, (uRowsDf mem).row next.rows i = ok none → (uRowsDf mem).row s.rows i = ok none := by
    intro i read
    rcases row i with kept | ⟨_, _, _, now⟩
    · exact kept.symm.trans read
    · cases Library.ok_inj (read.symm.trans now)
  rw [fields]
  exact
    { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral
      count := count.trans b.count
      slots := by
        rw [← b.slots]
        refine udpSlotCount_replace (uRowsDf mem) b.count (count.trans b.count) fun i _ => ?_
        exact ⟨fun ⟨_, read⟩ => let ⟨old, _, found, _⟩ := back read; ⟨old, found⟩,
          fun ⟨_, read⟩ => let ⟨_, found⟩ := onward read; ⟨_, found⟩⟩
      ports := fun p => by
        rw [b.ports p]
        constructor
        · rintro ⟨i, old, bound, rfl⟩
          obtain ⟨mark, read⟩ := onward bound.row
          exact ⟨i, _, ⟨bound.lt, read, bound.bound⟩, rfl⟩
        · rintro ⟨i, new, bound, rfl⟩
          obtain ⟨old, _, read, rfl⟩ := back bound.row
          exact ⟨i, old, ⟨bound.lt, read, bound.bound⟩, rfl⟩
      nodup := b.nodup
      apart := fun i j _ _ hi hj readA readB portA portB distinct => by
        obtain ⟨a, _, priorA, rfl⟩ := back readA
        obtain ⟨b', _, priorB, rfl⟩ := back readB
        exact b.apart i j a b' hi hj priorA priorB portA portB distinct
      heldPorts := b.heldPorts, errs := b.errs, sentBound := b.sentBound, perm := b.perm, far := b.far
      boot := boot_congr b.boot rfl
        (fun _ _ _ read => by
          obtain ⟨_, found⟩ := onward read
          exact ⟨_, found, ⟨rfl, rfl, rfl, rfl⟩⟩)
        (fun _ _ _ read => by
          obtain ⟨old, _, found, rfl⟩ := back read
          exact ⟨old, found, ⟨rfl, rfl, rfl, rfl⟩⟩)
      agrees := b.agrees, queueMap := b.queueMap
      heads := fun i _ hi read busy => by
        obtain ⟨old, _, found, rfl⟩ := back read
        exact b.heads i old hi found busy
      emptyRow := fun i hi read => b.emptyRow i hi (none_ read)
      fifo := fun i _ hi read => by
        obtain ⟨old, _, found, rfl⟩ := back read
        have at_ := b.fifo i old hi found
        obtain ⟨es, met, pay, rx⟩ := at_.rx
        exact ⟨at_.handle, ⟨es, met, pay, rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩, at_.tx⟩
      tailsReady := b.tailsReady
      tagPresent := fun e inside => by
        obtain ⟨hi, _, read⟩ := b.tagPresent e inside
        obtain ⟨_, found⟩ := onward read
        exact ⟨hi, _, found⟩
      emptyReady := fun i _ hi read empty => by
        obtain ⟨old, _, found, rfl⟩ := back read
        exact b.emptyReady i old hi found empty }

#print axioms RetainedUdpNormalBody.with_deferrals

end StackGlue.Poll
