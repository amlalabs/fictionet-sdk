import TcpLayer.Inv.PathRetry.Def

/-! # Frame of the path retry invariant

A step that leaves the flight table, SND.UNA, the sent FIN and the MSS as
they were, and logs no segment and no path confirmation, keeps
`RowPathRetry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut FlightDataHistory flightDataHeaderLen)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Entries that are not segments of ours leave every last transmission as it was. -/
theorem lastTxOf_append_unsent (a : Agreed) (tr es : List (Entry Message)) (y : UInt32)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) :
    lastTxOf a (tr ++ es) y = lastTxOf a tr y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, lastTxOf_snoc,
      ih (fun e' he' => unsent e' (List.mem_append_left _ he'))]
    have last := unsent e (List.mem_append_right _ (List.mem_singleton_self _))
    cases e with
    | sent z m => exact (last z m rfl).elim
    | _ => rfl

/-- Entries outside the protocol log leave the protocol log as it was. -/
theorem proj_append_silent (tr es : List (Entry Message)) (silent : ∀ e ∈ es, e.event? = none) :
    proj (tr ++ es) = proj tr := by
  unfold proj
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr silent, List.append_nil]

/-- An entry outside the protocol log is not a segment of ours. -/
theorem unsent_of_silent {es : List (Entry Message)} (silent : ∀ e ∈ es, e.event? = none) :
    ∀ e ∈ es, ∀ z m, e ≠ .sent z m := by
  intro e member z m same
  have none := silent e member
  rw [same] at none
  cases none

/-- Later entries that are not segments of ours keep a reduction's backing. -/
theorem CutBacks.append {agreed : Agreed} {tr es : List (Entry Message)} {j limit : Nat}
    {y : UInt32} (backed : CutBacks agreed tr j limit y) (within : j ≤ tr.length)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) :
    CutBacks agreed (tr ++ es) j limit y := by
  refine ⟨by rw [List.take_append_of_le_length within]; exact backed.cut, ?_⟩
  intro k z m after _ entry stream
  by_cases old : k < tr.length
  · rw [List.getElem?_append_left old] at entry
    rw [List.take_append_of_le_length old.le] at stream
    exact backed.unsent k z m after old entry stream
  · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at entry
    exact (unsent _ (List.mem_of_getElem? entry) z m rfl).elim

/-- The index of the arming reduction is inside the log. -/
theorem ArmedAt.index_lt {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {agreed : Agreed}
    {tr : List (Entry Message)} {j limit : Nat} (armed : ArmedAt law row agreed tr j limit) :
    j < tr.length := by
  obtain ⟨t, entry⟩ := armed.reduced
  exact (List.getElem?_eq_some_iff.mp entry).1

/-- The frame of `ArmedAt`: the same table, MSS and sent FIN, SND.UNA not
lower, and later entries that are neither segments of ours nor path
confirmations. -/
theorem ArmedAt.frame {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)} {j limit : Nat}
    (armed : ArmedAt law before agreed tr j limit)
    (tracked : after.flight = before.flight)
    (una : before.send.una.val ≤ after.send.una.val)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (fin : ∀ at_ : U64, after.send.fin = .Sent at_ → before.send.fin = .Sent at_)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    ArmedAt law after agreed (tr ++ es) j limit := by
  have inside := armed.index_lt
  obtain ⟨t, entry⟩ := armed.reduced
  refine ⟨⟨t, by rw [List.getElem?_append_left inside]; exact entry⟩, ?_, ?_, ?_, ?_⟩
  · intro k t' n after _ confirmed
    by_cases old : k < tr.length
    · rw [List.getElem?_append_left old] at confirmed
      exact armed.unconfirmed k t' n after old confirmed
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at confirmed
      exact unconfirmed _ (List.mem_of_getElem? confirmed) t' n rfl
  · rw [mss]
    exact armed.budget
  · intro pos low selectable
    rw [tracked, mss] at selectable
    exact (armed.data pos (una.trans low) selectable).append inside.le unsent
  · intro pending at_ sent low
    rw [tracked] at pending
    exact (armed.fin pending at_ (fin at_ sent) (una.trans low)).append inside.le unsent

/-- The frame of the packet history: the same table and send positions, and
later entries outside the protocol log. -/
theorem flightAtWireCut_frame {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)}
    (history : FlightAtWireCut law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (silent : ∀ e ∈ es, e.event? = none) :
    FlightAtWireCut law after agreed (tr ++ es) := by
  have unsent := unsent_of_silent silent
  refine ⟨?_, ?_, ?_⟩
  · intro pos low high
    rw [proj_append_silent tr es silent]
    rw [una] at low
    rw [max] at high
    exact history.outstanding pos low high
  · intro i pos indexed fromUna
    rw [tracked] at indexed ⊢
    rw [una] at fromUna
    intro group low high
    rw [lastTxOf_append_unsent agreed tr es _ unsent]
    exact history.dataLast i pos indexed fromUna low high
  · intro at_ sent low stored
    rw [fin] at sent
    rw [una] at low
    rw [tracked] at stored ⊢
    rw [lastTxOf_append_unsent agreed tr es _ unsent]
    exact history.finLast at_ sent low stored

/-- The frame of `RowPathRetry`. A step proof that changes none of the table,
SND.UNA, SND.MAX, the sent FIN and the MSS, and logs nothing of the protocol,
uses this and states nothing else about the retry. -/
theorem RowPathRetry.frame {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowPathRetry law after agreed (tr ++ es) := by
  refine ⟨flightAtWireCut_frame retry.history tracked una max fin silent,
    by rw [tracked]; exact retry.marked, ?_, by rw [tracked, max]; exact retry.pending,
    retry.once.kept tracked una (fun _ => by rw [show after.send.fin = before.send.fin from fin])
      (.of_unsent (unsent_of_silent silent)), by rw [tracked, una]; exact retry.cursor⟩
  intro active
  rw [tracked] at active
  obtain ⟨j, limit, armed⟩ := retry.armed active
  refine ⟨j, limit, armed.frame tracked (by rw [una]) mss ?_ (unsent_of_silent silent) ?_⟩
  · intro at_ sent
    exact fin ▸ sent
  · intro e member t n same
    have none := silent e member
    rw [same] at none
    cases none

/-- The row frame with the log unchanged. -/
theorem RowPathRetry.of_row {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (mss : after.agreed.send_mss = before.agreed.send_mss) :
    RowPathRetry law after agreed tr := by
  have framed := retry.frame (es := []) tracked una max fin mss (by simp)
  simpa using framed

end TcpLayerPathRetry
