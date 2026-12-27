import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked

/-! # `Udp.pull` on the chosen head, with any number of queued cold wildcards -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPullHeads

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state after a write that changes deferral marks and the sender selection alone. -/
theorem ColdWildcardManyTableState.with_deferrals {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsMh mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked none wcLog)
    (frame : UdpPullFrame u u') (count : (uRowsMh mem).count u'.rows = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) :
    ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged (tracked.map (·.settled)) none wcLog := by
  have body := st.body.settled.with_deferrals (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws count rows
  rw [frame]
  exact ⟨st.run, st.kept, body, st.slotSound⟩

/-- The native verdict on a wildcard at the head of its row: it goes to `prepare`, or its
source is not held, whether it fits or not. -/
theorem ColdWildcardEntryMatch.head_verdict {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {i : Usize} {m : Meta} {occ : ColdWildcardOccurrence} {check : SourceCheck}
    {pay : List U8} (entry : ColdWildcardEntryMatch occ check pay m)
    (hCheck : check = .Unchecked ∨ check = .Held)
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses)
    (first : Udp.first mem s i = ok (some m)) :
    ∃ b, udpHeadSendable mem s m = ok b ∧ (b = false → ∃ fits, Verdict mem s i m false fits) := by
  have copied := (first_copy_ok mem _ _ _).mpr first
  have named := coldWildcard_not_bootstrap_unspecified (mem := mem) s.bootstrap entry hCheck
  have family : coldWildcardFamilyMatches occ.family m.remote := entry.remoteEq ▸ occ.remoteOk
  have sourceOk : source_ok m.local m.remote s.source4 s.source6 =
      ok (coldWildcardFallbackOk occ.family s.source4 s.source6) := by
    rw [entry.localEq]; exact coldWildcard_source_ok family _ _
  obtain ⟨b, sendable, sendableIff⟩ := sendable_spec mem s m
  refine ⟨b, by simp [udpHeadSendable, named, sendable], ?_⟩
  rintro rfl
  obtain ⟨fit, fits, _⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
  refine ⟨_, .specified copied named ?_ fits⟩
  cases fit with
  | true =>
    have noFallback : coldWildcardFallbackOk occ.family s.source4 s.source6 = false := by
      by_contra yes
      exact Bool.false_ne_true (sendableIff.mpr ⟨Or.inr (by rw [sourceOk, Bool.not_eq_false _ |>.mp yes]), fits⟩)
    unfold Udp.held_source
    rw [entry.localEq, entry.remoteEq, coldWildcard_same_family occ.remoteOk, bind_ok,
      UdpEffect.check_eq config.addresses, coldWildcard_checkOf_eq, noFallback, bind_ok,
      ← entry.remoteEq, fits]
    simp
  | false => exact held_source_false_of_unfit mem s m _ config.addresses fits

end ColdWildcardManyPullHeads

#print axioms ColdWildcardManyTableState.with_deferrals
#print axioms ColdWildcardEntryMatch.head_verdict
end StackGlue.Poll
