import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.ResolutionWaiting
import UdpLayer.Effect.Unsendable
import RfcFormUdp.ResolutionForm
import UdpLayer.Lemmas.Rfc.Ended

/-! # UDP resolution evidence on socket heads

The native failed marker forgets the token. The corresponding pending
packet in the reading keeps it until the report slot takes the result. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

/-- The native wait field and the resolution recorded for the same
pending packet. A failed packet keeps its token in the reading. -/
inductive HeadResolution : WaitV6 → Udp.Host.SendResolution → Prop where
  | ready : HeadResolution .None .ready
  | waiting (token : U128) : HeadResolution (.Resolving token) (.waiting token.val)
  | failed (token : Nat) : HeadResolution .Failed (.failed token)

theorem HeadResolution.record_failure {M P : Type} {sock : Socket M P}
    {status : Udp.Host.SendResolution} (matched : HeadResolution sock.wait_v6 status) (token : U128) :
    HeadResolution (markResolutionFailed token sock).wait_v6 (status.recordFailure token.val) := by
  cases marked : sock.wait_v6 with
  | None =>
    rw [marked] at matched
    cases matched
    simpa [markResolutionFailed, marked, Udp.Host.SendResolution.recordFailure] using HeadResolution.ready
  | Resolving waiting =>
    rw [marked] at matched
    cases matched
    by_cases isMatch : waiting = token
    · simpa [markResolutionFailed, marked, Udp.Host.SendResolution.recordFailure, isMatch] using
        HeadResolution.failed token.val
    · have distinct : waiting.val ≠ token.val := fun equal => isMatch (UScalar.eq_of_val_eq equal)
      simpa [markResolutionFailed, marked, Udp.Host.SendResolution.recordFailure, isMatch, distinct] using
        HeadResolution.waiting waiting
  | Failed =>
    rw [marked] at matched
    cases matched with
    | failed earlier =>
      simpa [markResolutionFailed, marked, Udp.Host.SendResolution.recordFailure] using
        HeadResolution.failed earlier

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The reading identifies the head of each nonempty socket by its row.
This keeps resolution evidence distinct for equal datagrams in different
rows. -/
def ResolutionHeads (table : R) (count : Usize) (heads : Usize → Option Udp.Host.PendingSend) : Prop :=
  ∀ i sock, i.val < count.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some sock) →
    sock.tx.len ≠ 0#usize →
    ∃ packet, heads i = some packet ∧ HeadResolution sock.wait_v6 packet.resolution

/-- The native waiting call records the token for the selected datagram
in both views. An empty or absent selected socket records no new waiter. -/
theorem ResolutionHeads.waiting
    {s : Udp X M P R AD} {count : Usize} {heads : Usize → Option Udp.Host.PendingSend}
    (tracked : ResolutionHeads mem s.rows count heads) (token : U128)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (readCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count) :
    ∃ next nextHeads,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token = ok next ∧
      ResolutionHeads mem next.rows count nextHeads ∧
      ((nextHeads = heads ∧ ∀ sock,
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) →
        sock.tx.len = 0#usize) ∨ ∃ packet,
        heads s.chosen = some packet ∧ nextHeads =
          fun i => if i = s.chosen then some { packet with resolution := .waiting token.val } else heads i) := by
  obtain ⟨next, run, ⟨unchanged, absent⟩ | ⟨sock, selected, _, _, read⟩⟩ :=
    waiting_for_v6_effect mem rows s token
  · refine ⟨next, heads, run, by rw [unchanged]; exact tracked, Or.inl ⟨rfl, ?_⟩⟩
    intro sock chosen
    rw [absent] at chosen
    cases Library.ok_inj chosen
  · by_cases empty : sock.tx.len = 0#usize
    · refine ⟨next, heads, run, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · intro i row within slot nonempty
        rw [read i] at slot
        by_cases chosen : i = s.chosen
        · rw [ite_eq_left chosen, ite_eq_left empty] at slot
          obtain rfl := Option.some.inj (Library.ok_inj slot)
          exact False.elim (nonempty empty)
        · rw [ite_eq_right chosen] at slot
          exact tracked i row within slot nonempty
      · intro row chosen
        obtain rfl := Option.some.inj (Library.ok_inj (selected.symm.trans chosen))
        exact empty
    · have within : s.chosen.val < count.val := by
        by_contra outside
        rw [rows.past s.rows count s.chosen readCount (Nat.le_of_not_gt outside)] at selected
        cases Library.ok_inj selected
      obtain ⟨packet, head, _⟩ := tracked s.chosen sock within selected empty
      refine ⟨next, _, run, ?_, Or.inr ⟨packet, head, rfl⟩⟩
      intro i row inside slot nonempty
      rw [read i] at slot
      by_cases chosen : i = s.chosen
      · rw [ite_eq_left chosen, ite_eq_right empty] at slot
        obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
        exact ⟨_, by dsimp only; rw [ite_eq_left chosen], HeadResolution.waiting token⟩
      · rw [ite_eq_right chosen] at slot
        obtain ⟨other, headRead, resolution⟩ := tracked i row inside slot nonempty
        exact ⟨other, by dsimp only; rw [ite_eq_right chosen]; exact headRead, resolution⟩

/-- When the chosen socket has a datagram, its native write realizes
the RFC waiting step on that occurrence. -/
theorem ResolutionHeads.waiting_step
    {s : Udp X M P R AD} {count : Usize} {heads : Usize → Option Udp.Host.PendingSend}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (tracked : ResolutionHeads mem s.rows count heads)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count)
    {sock : Socket M P}
    (selected : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (nonempty : sock.tx.len ≠ 0#usize)
    {before : Udp.Host.RunWithResolution} (agrees : before.agrees)
    {packet : Udp.Host.PendingSend} (chosen : heads s.chosen = some packet)
    (ipv6 : packet.request.destination.isV4 = false)
    {earlier later : List Udp.Host.PendingSend} (position : before.pending = earlier ++ packet :: later)
    (facts : Udp.Host.Facts) (token : U128) :
    let marked := { packet with resolution := .waiting token.val }
    let after := { before with pending := earlier ++ marked :: later }
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token = ok next ∧
      ResolutionHeads mem next.rows count
        (fun i => if i = s.chosen then some marked else heads i) ∧
      Udp.Host.ResolutionEvent.step (Message := Msg) facts before (.notice (.waiting token.val)) after := by
  intro marked after
  obtain ⟨next, _, run, nextTracked, ⟨_, empty⟩ | ⟨actual, head, rfl⟩⟩ :=
    tracked.waiting mem token rows counted
  · exact False.elim (nonempty (empty sock selected))
  · have actualEq : actual = packet := Option.some.inj (head.symm.trans chosen)
    subst actual
    have step : Udp.Host.ResolutionStep before.pending (.waiting token.val) after.pending := by
      rw [position]
      exact .waiting (.wait earlier later packet ipv6)
    exact ⟨next, run, nextTracked, agrees, step.keeps_taken.trans agrees, rfl, step⟩

/-- Marking matching native waiters records the same report debts on the
associated socket heads. Earlier debts retain their original token. -/
theorem ResolutionHeads.record_failure
    {table marked : R} {count : Usize} {heads : Usize → Option Udp.Host.PendingSend}
    (tracked : ResolutionHeads mem table count heads) (token : U128)
    (rows : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (read : ∀ i, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row marked i =
        (do
          let slot ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i
          ok (slot.map (markResolutionFailed token)))) :
    ResolutionHeads mem marked count
      (fun i => (heads i).map fun packet =>
        { packet with resolution := packet.resolution.recordFailure token.val }) := by
  intro i sock within slot nonempty
  obtain ⟨old, _, access⟩ := rows.agree table i
  rw [read i within, access.row, Std.bind_ok] at slot
  cases old with
  | none => cases Library.ok_inj slot
  | some original =>
    obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
    obtain ⟨packet, head, status⟩ := tracked i original within access.row nonempty
    exact ⟨_, by dsimp only; rw [head]; rfl, status.record_failure token⟩

/-- The first phase of the native failure callback realizes the RFC
notification on the tracked socket heads. The report scan follows this
step and can take an owed result when the slot is free. -/
theorem ResolutionHeads.failed_step
    {s : Udp X M P R AD} {count : Usize} {heads : Usize → Option Udp.Host.PendingSend}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (tracked : ResolutionHeads mem s.rows count heads)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count)
    {before : Udp.Host.RunWithResolution} (agrees : before.agrees)
    (occurrences : ∀ i packet, heads i = some packet → packet ∈ before.pending)
    (facts : Udp.Host.Facts) (now : U64) (token : U128) :
    let pending := Udp.Host.recordResolutionFailure token.val before.pending
    let after := { before with pending }
    let markedHeads := fun i => (heads i).map fun packet =>
      { packet with resolution := packet.resolution.recordFailure token.val }
    ∃ marked,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
        Udp.queue_failed_v6 mem { s with rows := marked } ∧
      ResolutionHeads mem marked count markedHeads ∧
      (∀ i packet, markedHeads i = some packet → packet ∈ pending) ∧
      Udp.Host.ResolutionEvent.step (Message := Msg) facts before (.notice (.failed token.val)) after := by
  intro pending after markedHeads
  obtain ⟨marked, read, _, run⟩ := failed_resolution_effect mem rows s now token count counted
  refine ⟨marked, run, tracked.record_failure mem token rows.law read, ?_, ?_⟩
  · intro i packet occurrence
    dsimp only [markedHeads] at occurrence
    cases original : heads i with
    | none => simp [original] at occurrence
    | some found =>
      have markedPacket := Option.some.inj (by simpa only [original, Option.map_some] using occurrence)
      rw [← markedPacket]
      exact List.mem_map.mpr ⟨found, occurrences i found original, rfl⟩
  · have step := Udp.Host.ResolutionStep.failed before.pending token.val
    have markedAgrees : after.agrees := step.keeps_taken.trans agrees
    exact ⟨agrees, markedAgrees, rfl, step⟩

theorem HeadResolution.failed_token {status : Udp.Host.SendResolution}
    (relation : HeadResolution .Failed status) : ∃ token, status = .failed token := by
  cases relation with
  | failed token => exact ⟨token, rfl⟩

/-- When the physical scan fills the result slot, the dropped datagram
has an outstanding failure recorded for that same row. -/
theorem queued_resolution_has_debt
    {s s' : Udp X M P R AD} {count : Usize} {heads : Usize → Option Udp.Host.PendingSend}
    (tracked : ResolutionHeads mem s.rows count heads)
    (readCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    s' = s ∨ ∃ i packet token, heads i = some packet ∧
      packet.resolution = .failed token ∧ s'.send_error_at = i ∧
      s'.send_error = some .AddressUnreachable6 := by
  cases queue_failed_resolution_effect mem s s' count readCount run with
  | unchanged => exact Or.inl rfl
  | @queued i sock popped within slot failed nonempty _ =>
    obtain ⟨packet, head, relation⟩ := tracked i sock within slot nonempty
    rw [failed] at relation
    obtain ⟨token, debt⟩ := relation.failed_token
    exact Or.inr ⟨i, packet, token, head, debt, rfl, rfl⟩

/-- A report materialized by the callback consumes either an older debt
or a datagram that was waiting on this notice. The result names the same
socket row as the abstract packet. -/
theorem failed_resolution_reports_recorded_debt
    {s s' : Udp X M P R AD} {count : Usize} {heads : Usize → Option Udp.Host.PendingSend}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (tracked : ResolutionHeads mem s.rows count heads)
    (readCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count)
    (now : U64) (token : U128)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      mem s now token = ok s') :
    ∃ marked,
      ResolutionHeads mem marked.rows count
        (fun i => (heads i).map fun packet =>
          { packet with resolution := packet.resolution.recordFailure token.val }) ∧
      (s' = marked ∨ ∃ i packet origin, heads i = some packet ∧
        (packet.resolution = .failed origin ∨
          (packet.resolution = .waiting origin ∧ origin = token.val)) ∧
        s'.send_error_at = i ∧ s'.send_error = some .AddressUnreachable6) := by
  obtain ⟨after, read, countEq, effect⟩ := failed_resolution_effect mem rows s now token count readCount
  have marked := tracked.record_failure mem token rows.law read
  rw [effect] at run
  refine ⟨{ s with rows := after }, marked, ?_⟩
  rcases queued_resolution_has_debt mem marked countEq run with unchanged | debt
  · exact Or.inl unchanged
  · obtain ⟨i, packet, origin, head, status, handle, error⟩ := debt
    cases old : heads i with
    | none => rw [old] at head; cases head
    | some original =>
      rw [old] at head
      obtain rfl := (Option.some.inj head).symm
      exact Or.inr ⟨i, original, origin, old,
        Udp.Host.SendResolution.recordFailure_eq_failed.mp status, handle, error⟩

end UdpLayerSim
