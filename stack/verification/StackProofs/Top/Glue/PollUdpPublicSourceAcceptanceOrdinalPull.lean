import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOwed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllFate
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllTotals

/-! # The acceptance number of a datagram that left in a run of pulls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- What is queued of an entry after `gone` left the front of each row. -/
def PublicSourceEntry.afterPulls (gone : Usize → Nat) (e : PublicSourceEntry) : Option PublicSourceEntry :=
  if e.pos < gone e.slot then none else some (e.at_ (e.pos - gone e.slot))

/-- The ledger entry when every report has been handed up. -/
def PublicUdpOrdinalEntry.afterPulls (gone : Usize → Nat) (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with
    queued := entry.queued.bind fun
      | .source source => (source.afterPulls gone).map .source
      | other => some other
    reportOwed := none }

@[simp] theorem PublicUdpOrdinalEntry.afterPulls_source (gone : Usize → Nat) (entry : PublicUdpOrdinalEntry) :
    (entry.afterPulls gone).sourceEntry = entry.sourceEntry.bind (PublicSourceEntry.afterPulls gone) := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => rfl
    | some position =>
      cases position with
      | ordinary | bootstrap => rfl
      | source source =>
        simp only [PublicUdpOrdinalEntry.afterPulls, PublicUdpOrdinalEntry.sourceEntry, Option.bind_some,
          PublicUdpOrdinalPosition.sourceEntry]
        cases source.afterPulls gone <;> rfl

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}
local notation "rowsOf" => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst

/-- After pulls that leave no report owed, the ledger's source entries are at the places of
the history those pulls left. No number and no accepted datagram changes. -/
theorem PublicSourcePullTotals.source_after_pulls (totals : PublicSourcePullTotals mem history u answers lefts final out)
    (paid : final.refusal = none) {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged) :
    let next := ledger.map (PublicUdpOrdinalEntry.afterPulls (publicSourceLeftCount lefts))
    PublicUdpOrdinalSourceAlignment next (final.entries.map fun e => (e.occ, e.pos)) (final.refusal.map Prod.fst) ∧
    next.length = ledger.length ∧
    (∀ id : Nat, next[id]? = ledger[id]?.map (PublicUdpOrdinalEntry.afterPulls (publicSourceLeftCount lefts))) ∧
    (next.map fun entry => (entry.accepted, entry.acceptedPos)) =
      ledger.map fun entry => (entry.accepted, entry.acceptedPos) := by
  have sources : (ledger.map (PublicUdpOrdinalEntry.afterPulls (publicSourceLeftCount lefts))).filterMap
      PublicUdpOrdinalEntry.sourceEntry = publicSourceAfterDrops (publicSourceLeftCount lefts) history.entries := by
    simp only [List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.afterPulls_source,
      ← List.filterMap_filterMap, aligned.sources]
    rfl
  refine ⟨⟨?_, ?_⟩, List.length_map _, fun _ => List.getElem?_map, ?_⟩
  · rw [sources]
    exact totals.entries.symm
  · have empty : (ledger.map (PublicUdpOrdinalEntry.afterPulls (publicSourceLeftCount lefts))).filterMap
        PublicUdpOrdinalEntry.reportOwed = [] := by
      rw [List.filterMap_map]
      exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
    rw [empty, paid]
    rfl
  · rw [List.map_map]
    rfl

/-- The `k`-th datagram that left a row in a run of pulls was the one at index `k` there. -/
theorem PublicSourcePullTotals.left_original_position
    (totals : PublicSourcePullTotals mem history u answers lefts final out) {slot : Usize} {k : Nat}
    {d : PublicSourcePullLeft} (at_ : (publicSourceLeftAt lefts slot)[k]? = some d) :
    d.slot = slot ∧ d.occ = publicSourceOccAt history.entries slot k :=
  ⟨of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? at_)).2, totals.order slot k d at_⟩

/-- Its queued entry, read from the row before the pulls. The report names where it was to go. -/
theorem PublicSourcePullTotals.took_at (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {slot : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {k : Nat}
    {d : PublicSourcePullLeft} (row : (rowsOf mem).row u.rows slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (left : (publicSourceLeftAt lefts slot)[k]? = some d) : ∃ m, es[k]? = some m ∧ d.destination = m.remote := by
  obtain ⟨m, ⟨_, _, _, _, _, _, _, row', view', read⟩, goes⟩ := totals.took slot k d left
  obtain rfl := Option.some.inj (Library.ok_inj (row.symm.trans row'))
  obtain ⟨rfl, _, _⟩ := view_det view view'
  exact ⟨m, read, goes⟩

/-- Each datagram that left was on one of the `n` rows, and that row held a socket. -/
theorem PublicSourcePullTotals.original_left_row
    (totals : PublicSourcePullTotals mem history u answers lefts final out) (initial : history.OnState mem c₀ facts₀ n u)
    {d : PublicSourcePullLeft} (member : d ∈ lefts) :
    d.slot.val < n.val ∧ ∃ sock, (rowsOf mem).row u.rows d.slot = ok (some sock) := by
  obtain ⟨_, _, _, state⟩ := initial
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp
    (show d ∈ publicSourceLeftAt lefts d.slot from List.mem_filter.mpr ⟨member, by simp⟩)
  obtain ⟨_, ⟨_, sock, _, _, _, count, inside, row, _, _⟩, _⟩ := totals.took d.slot k d at_
  obtain rfl := Library.ok_inj (count.symm.trans state.body.count)
  exact ⟨inside, sock, row⟩

/-- The source datagram at an acceptance number left, or is still queued behind those that left.
Its check is then its old one, or what the host's sources and addresses give. -/
theorem PublicSourcePullTotals.source_ordinal_fate
    (totals : PublicSourcePullTotals mem history u answers lefts final out) (initial : history.OnState mem c₀ facts₀ n u)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {id : Nat} {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (atId : ledger[id]? = some entry) (tracked : entry.sourceEntry = some e) :
    PublicSourcePullFate history final lefts e ∧
    ((e.pos < publicSourceLeftCount lefts e.slot ∧ ∃ d, (publicSourceLeftAt lefts e.slot)[e.pos]? = some d ∧
        d.occ = some e.occ) ∨
      (publicSourceLeftCount lefts e.slot ≤ e.pos ∧ ∃ a, UdpEffect.ReadsAs mem.AddressListInst u.addresses a ∧
        ∃ e' ∈ final.entries, (e.at_ (e.pos - publicSourceLeftCount lefts e.slot)).Checked u.source4 u.source6 a e')) := by
  have queued : e ∈ history.entries := by
    rw [← aligned.sources]
    exact List.mem_filterMap.mpr ⟨entry, List.mem_iff_getElem?.mpr ⟨id, atId⟩, tracked⟩
  refine ⟨totals.fate initial queued, ?_⟩
  by_cases went : e.pos < publicSourceLeftCount lefts e.slot
  · obtain ⟨_, _, _, state⟩ := initial
    have turn := List.getElem?_eq_getElem (show e.pos < (publicSourceLeftAt lefts e.slot).length from went)
    exact .inl ⟨went, _, turn, (totals.order _ _ _ turn).trans (publicSourceOccAt_of_mem state.body.ordered queued)⟩
  · have le := Nat.le_of_not_lt went
    obtain ⟨a, reads, checked⟩ := totals.checks
    refine .inr ⟨le, a, reads, checked.mem (mem_publicSourceAfterDrops.mpr ?_)⟩
    rw [PublicSourceEntry.at_pos, PublicSourceEntry.at_slot, PublicSourceEntry.at_at, Nat.sub_add_cancel le, e.at_self]
    exact queued

/-- The report owed when the pulls begin comes first, and its acceptance number is unique. The
datagrams that left are reported after it, in order. -/
theorem PublicSourcePullTotals.first_source_ordinal_report
    (totals : PublicSourcePullTotals mem history u answers lefts final out) (initial : history.OnState mem c₀ facts₀ n u)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why)) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (someOwed : PublicSourceOccurrence ×
        fictionet_interface_datagrams.SendRefusal), ledger[j]? = some other → other.reportOwed = some someOwed → id = j) ∧
      udpPullReports answers ++ udpSlotReports out =
        .IpResult (some occ.slot) (.Refused why) :: lefts.map (·.report) := by
  obtain ⟨id, entry, atId, owns, unique⟩ := aligned.owed_id owed
  obtain ⟨_, _, _, state⟩ := initial
  have report := state.body.report
  rw [owed] at report
  refine ⟨id, entry, atId, owns, unique, totals.reports.trans ?_⟩
  simp [udpSlotReports, report.1, report.2.1]

/-- A tracked datagram that left has one acceptance number, the one queued at its row and index. -/
theorem PublicSourcePullTotals.left_source_ordinal
    (totals : PublicSourcePullTotals mem history u answers lefts final out) (initial : history.OnState mem c₀ facts₀ n u)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k : Nat} {d : PublicSourcePullLeft} {occ : PublicSourceOccurrence}
    (at_ : (publicSourceLeftAt lefts slot)[k]? = some d) (source : d.occ = some occ) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (e : PublicSourceEntry),
      ledger[id]? = some entry ∧ entry.sourceEntry = some e ∧ e.occ = occ ∧ e.slot = slot ∧ e.pos = k ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (e' : PublicSourceEntry), ledger[j]? = some other →
        other.sourceEntry = some e' → e'.slot = slot → e'.pos = k → id = j := by
  obtain ⟨e, queued, rfl, rfl, sameOcc⟩ := publicSourceOccAt_some ((totals.order slot k d at_).symm.trans source)
  obtain ⟨_, _, _, state⟩ := initial
  obtain ⟨id, entry, read, tracked, unique⟩ := aligned.queued_source_id state.body.ordered queued
  exact ⟨id, entry, e, read, tracked, sameOcc, rfl, rfl, unique⟩

#print axioms PublicSourcePullTotals.source_after_pulls
#print axioms PublicSourcePullTotals.original_left_row
#print axioms PublicSourcePullTotals.source_ordinal_fate
#print axioms PublicSourcePullTotals.first_source_ordinal_report
#print axioms PublicSourcePullTotals.left_source_ordinal

end StackGlue.Poll
