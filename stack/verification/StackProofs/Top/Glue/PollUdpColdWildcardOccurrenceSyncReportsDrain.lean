import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsPull
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsIndex
import StackProofs.Top.Glue.PollUdpColdWildcardManySync

/-! # Each head drop of a drain and the pull that reports it

Native code fills its one report slot when it drops a head, and the next pull
answers it. So the state that pull reads is the one the drop left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- Pull number `earlier + k` from `u` answers the report of drop number `k`, and
the state it reads holds exactly the rows left by the drops up to that one. The
drops start from `rows`. -/
def ColdWildcardDropsPulled (mem : memory.Memory UM U P Rows Addr) (now : U64) (limits : Usize × Usize)
    (rows : Rows) (tracked : List ColdWildcardTracked) (u : UdpState) (earlier : Nat)
    (drops : List ColdWildcardManyDrop) : Prop :=
  ∀ k d, drops[k]? = some d → ∃ answers at_ mid left,
    UdpReportPulls mem now u at_ answers ∧ answers.length = earlier + k ∧
    ColdWildcardDrops mem limits.1 limits.2 rows tracked (drops.take (k + 1)) at_.rows left ∧
    at_.send_error ≠ none ∧ (UdpTakes mem).pull at_ now = ok (.Up d.report, mid)

/-- The entries that fill the slot of `u`, and then those dropped while it drains.
The first pull from `u` answers what the slot holds. -/
theorem ColdWildcardDropsPulled.refill {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {limits : Usize × Usize} {rows : Rows} {tracked tracked₁ : List ColdWildcardTracked}
    {u final : UdpState} {drops later : List ColdWildcardManyDrop}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (gone : ColdWildcardDrops mem limits.1 limits.2 rows tracked drops u.rows tracked₁)
    (fills : coldWildcardOwed u refusal = coldWildcardDropReports drops)
    (reports : UdpSendErrorDrainReports mem now u final
      ((coldWildcardOwed u refusal ++ coldWildcardDropReports later).map Prod.fst))
    (rest : ColdWildcardDropsPulled mem now limits u.rows tracked₁ u
      (coldWildcardOwed u refusal).length later) :
    ColdWildcardDropsPulled mem now limits rows tracked u 0 (drops ++ later) := by
  have count : (coldWildcardOwed u refusal).length = drops.length := by
    rw [fills, coldWildcardDropReports, List.length_map]
  intro k d here
  by_cases early : k < drops.length
  · have slot := coldWildcardOwed_length u refusal
    have taken : u.send_error ≠ none := fun free => by
      rw [free, count] at slot; simp at slot; simp [slot] at early
    rw [ite_eq_right taken, count] at slot
    obtain rfl : k = 0 := by omega
    rw [List.getElem?_append_left early] at here
    have answer : ((coldWildcardOwed u refusal ++ coldWildcardDropReports later).map Prod.fst)[0]? =
        some d.report := by
      rw [fills, List.getElem?_map, List.getElem?_append_left (by rw [← fills, count]; exact early),
        coldWildcardDropReports, List.getElem?_map, here]
      rfl
    obtain ⟨before, after, at_, mid, why, had, _, none_, pulls, owed, _, _, pulled, _⟩ := reports.pulled answer
    obtain rfl := List.length_eq_zero_iff.mp none_
    cases pulls
    refine ⟨[], u, mid, tracked₁, .nil u, rfl, ?_, taken, pulled⟩
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact gone
  · have le := Nat.le_of_not_lt early
    rw [List.getElem?_append_right le] at here
    obtain ⟨answers, at_, mid, left, pulls, number, chain, owed, pulled⟩ := rest _ _ here
    refine ⟨answers, at_, mid, left, pulls, by omega, ?_, owed, pulled⟩
    rw [List.take_append, List.take_of_length_le (by omega),
      show k + 1 - drops.length = k - drops.length + 1 by omega]
    exact gone.append chain

/-- The whole native drain from the state before the source check, with each drop
tied to the pull that reports it. -/
theorem ColdWildcardManyPendingSync.drain_in_order
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged tracked refusal
      raw4 raw6 targetAddrs)
    (drain : UdpSendErrorDrain mem now u final) :
    ∃ drops l' h' q' tagged' tracked' refusal',
      UdpSendErrorDrainReports mem now u final
        ((coldWildcardOwed u refusal ++ coldWildcardDropReports drops).map Prod.fst) ∧
      ColdWildcardDrops mem u.size4_max u.size6_max u.rows tracked drops final.rows tracked' ∧
      ColdWildcardDropsPulled mem now (u.size4_max, u.size6_max) u.rows tracked u
        (coldWildcardOwed u refusal).length drops ∧
      ColdWildcardManyPendingSync mem c₀ facts₀ n final l' h' q' tagged' tracked' refusal'
        raw4 raw6 targetAddrs := by
  induction drain generalizing l h q tagged tracked refusal with
  | @done u free =>
    refine ⟨[], l, h, q, tagged, tracked, refusal, ?_, .nil _ _, fun _ _ here => by simp at here, ps⟩
    rw [show coldWildcardOwed u refusal = [] by simp [coldWildcardOwed, free]]
    exact .done free
  | @step u mid final why had owed once rest ih =>
    obtain ⟨p, pull⟩ := pull_once_to_pull mem once
    obtain ⟨report, es, q₁, tagged₁, tracked₁, refusal₁, drops, rfl, hOwed, owed₁, gone, frame,
      ps₁, _, _, _⟩ := ps.pull_report_step hRows hSendFacts phases owed pull
    obtain ⟨later, l', h', q', tagged', tracked', refusal', reports, gone', pulled, ps'⟩ :=
      ih (gone.phases phases) ps₁
    have z4 : mid.size4_max = u.size4_max := by rw [frame]
    have z6 : mid.size6_max = u.size6_max := by rw [frame]
    rw [z4, z6] at gone' pulled
    have next := ColdWildcardDropsPulled.refill (limits := (u.size4_max, u.size6_max)) gone owed₁ reports pulled
    refine ⟨drops ++ later, l', h', q', tagged', tracked', refusal', ?_, gone.append gone', ?_, ps'⟩
    · rw [coldWildcardDropReports_append, show coldWildcardDropReports drops = _ from owed₁.symm,
        List.map_append]
      by_cases atUnfit : u.send_error_at = UNFIT
      · have slot : coldWildcardOwed u refusal = [(.Sent (.Refused .DoesNotFit), refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, owed, atUnfit]
        obtain rfl := (Prod.mk.inj (List.cons.inj (hOwed.symm.trans slot)).1).1
        rw [slot]
        exact .unfit owed atUnfit once pull reports
      · have slot : coldWildcardOwed u refusal =
            [(.IpResult (some u.send_error_at) (.Refused why), refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, owed, atUnfit]
        obtain rfl := (Prod.mk.inj (List.cons.inj (hOwed.symm.trans slot)).1).1
        rw [slot]
        exact .ipRefusal owed atUnfit once pull reports
    · intro k d here
      obtain ⟨answers, at_, after, left, pulls, number, chain, taken, answered⟩ := next k d here
      refine ⟨report :: answers, at_, after, left, .cons (by rw [owed]; simp) pull pulls, ?_, chain, taken, answered⟩
      rw [hOwed, List.length_cons, List.length_singleton]; omega

end ColdWildcardDrain

#print axioms ColdWildcardManyPendingSync.drain_in_order

end StackGlue.Poll
