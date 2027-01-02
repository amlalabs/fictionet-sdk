import IpLayer.Lemmas.PrepareMoves
import IpLayer.Top.LaterClock
import IpLayer.Top.PutOff
import IpLayer.Top.ReasmKept
import IpLayer.Top.Routed.Clocks
import IpLayer.Top.Routed.Prepares
import IpLayer.Top.Routed.SixBehind
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Lemmas.Driven.IpMemory

/-! # The messages IP owes while a poll writes

`IpOwesFirst rest ip`: `ip` owes the messages `rest`, none of them IPv6, and behind them only IPv6 ones, and it
waits for nothing. An IPv6 reassembly that ends may put a message behind; no IPv4 one is held, so no other message
comes. `prepare` keeps this, and offers the first message there is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop IpLayerWire FictionetSpec.Ip Machines
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {rest : List StackBoundary.Frame} {before after : StackIp im}

/-- Every reassembly that is held is of IPv6. -/
def GathersSix (ip : StackIp im) : Prop :=
  ∀ i < ip.reasm.count.val, ¬ IpLayerMoves.SlotOf (ipMem im) ip.reasm.slots i .V4

/-- That no slot came into use keeps this. -/
theorem GathersSix.fewer (six : GathersSix before) (count : after.reasm.count = before.reasm.count)
    (four : ∀ i, IpLayerMoves.SlotOf (ipMem im) after.reasm.slots i .V4 → IpLayerMoves.SlotOf (ipMem im) before.reasm.slots i .V4) :
    GathersSix after := fun i inside here => six i (count ▸ inside) (four i here)

/-- IP owes `rest`, and behind them only IPv6 messages to one station each. -/
def OwesThenSix (ip : StackIp im) (rest : List StackBoundary.Frame) : Prop :=
  ∃ owed, Owes (ipMem im) ip.host.icmp owed ∧ SixBehind rest owed

structure IpOwesFirst (rest : List StackBoundary.Frame) (ip : StackIp im) : Prop where
  quiet : ip.host.reports.len = 0#usize
  owes : OwesThenSix ip rest
  gathers : GathersSix ip
  waits : NoWait ip
  clock : ip.host.now.val < U64.max

/-- IP told that it may send owes the same and still waits for nothing. -/
theorem IpOwesFirst.unblocked (owes : IpOwesFirst rest before)
    (ran : (ipTakes im).LayerInst.unblocked before = ok after) : IpOwesFirst rest after := by
  have waits := unblocked_no_wait (mem := ipMem im) ran
  rw [unblocked_shape (mem := ipMem im) ran] at waits ⊢
  exact ⟨owes.quiet, owes.owes, owes.gathers, waits, owes.clock⟩

section Rules

variable {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {now : U64}

private theorem GathersSix.none_of4 (six : GathersSix before) (at_ : RoutedAt (ipMem im) c₀ h before st) : NoneOf4 st.q := by
  intro s d protocol id r held
  obtain ⟨_, table⟩ := at_.inv.reasm
  obtain ⟨_, _, rows⟩ := table.wf.memSlices
  obtain ⟨i, inside, long, active, is⟩ := (table.matchSlices _ _ rows.slots_ref rows.memory_ref).2.2 _ _ held
  refine six i inside ⟨_, ⟨_, rows.slots_ref, List.getElem?_eq_getElem long⟩, ?_, ?_⟩
  · intro free
    rw [free] at active
    cases active
  have key := is.keyEq
  unfold IpLayerReassemble.keyOf at key
  split at key
  · assumption
  · cases key

/-- What the rules do between two packets keeps the messages first. -/
private theorem IpOwesFirst.between {st' : IpEvolvedState} {es : List IpNativeRoutedEv} {i i' : _} {t : Nat}
    (first : IpOwesFirst rest before) (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6)
    (at_ : RoutedAt (ipMem im) c₀ h before st) (there : RoutedAt (ipMem im) c₀ h after st')
    (run : ReasonedRun c₀ st i es st' i') (between : ∀ e ∈ es, Between t e) : OwesThenSix after rest := by
  obtain ⟨_, owes, six⟩ := first.owes
  cases owes.unique at_.inv.owed
  exact ⟨_, there.inv.owed, six.run four (first.gathers.none_of4 at_) run between⟩

/-- The end of the reassemblies whose time is over keeps this. -/
theorem IpOwesFirst.expire (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6) (first : IpOwesFirst rest before)
    (at_ : RoutedAt (ipMem im) c₀ h before st)
    (ran : Ip.expire (ipMem im) before now = ok after) : IpOwesFirst rest after := by
  obtain ⟨_, _, _, run, ended⟩ := expire_routed at_ now (core.cmp.impls.OrdU64.max_val _ _)
  cases Library.ok_inj (run.symm.trans ran)
  have ⟨count, slots⟩ := expire_slots4 StackDriven.ipMem_laws ran
  exact ⟨by rw [ended.host]; exact first.quiet, first.between four at_ ended.at_ ended.run ended.between,
    first.gathers.fewer count slots, expire_no_wait StackDriven.ipMem_laws ran first.waits, ended.at_.inv.nowBelowMax⟩

/-- The clock that goes on, with the messages dropped that no longer fit their paths, keeps this. -/
theorem IpOwesFirst.clocks {ticked settled} (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6)
    (first : IpOwesFirst rest before) (at_ : RoutedAt (ipMem im) c₀ h before st) (forward : before.host.now.val ≤ now.val)
    (small : now.val < U64.max) (ticks : Host.set_now (ipMem im) before.host now = ok ticked)
    (drops : Host.settle_owed (ipMem im) ticked now = ok settled) : IpOwesFirst rest { before with host := settled } := by
  obtain ⟨_, _, ready, -⟩ := at_.clocks forward small ticks drops
  have reports := reports_of_groupsRead ((IpEffect.set_now_fit ticks).trans (IpEffect.settle_owed_fit drops)).settled.groupsRead
  exact ⟨(congrArg _ reports).trans first.quiet, first.between four at_ ready.at_ ready.run ready.between, first.gathers,
    first.waits, ready.at_.inv.nowBelowMax⟩

/-- IP's `prepare` keeps this. -/
theorem IpOwesFirst.prepare {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6) (first : IpOwesFirst rest before)
    (at_ : RoutedAt (ipMem im) c₀ h before st)
    (ran : (ipTakes im).LayerInst.prepare before now = ok (offer, after)) : IpOwesFirst rest after := by
  obtain ⟨_, _, _, _, run, ready⟩ := at_.prepares (core.cmp.impls.OrdU64.max_val _ _)
  cases Library.ok_inj (run.symm.trans ran)
  have ⟨count, slots⟩ := prepare_slots4 StackDriven.ipMem_laws ran
  exact ⟨by rw [prepare_reports StackDriven.ipMem_laws ran]; exact first.quiet,
    first.between four at_ ready.at_ ready.run ready.between, first.gathers.fewer count slots,
    prepare_no_wait StackDriven.ipMem_laws ran first.waits, ready.at_.inv.nowBelowMax⟩

end Rules

end StackGlue.Poll
