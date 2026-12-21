import StackProofs.Top.Glue.PollUdpColdWildcardManyOrdinaryWaitResolutionNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolutionDrain

/-! # The pulls after a failed IPv6 lookup, with any number of queued cold wildcards

From a state that owes a report, the pulls hand it up and then drop the first
packet of every failed row in row order. The ordinary run, the pull history, the
wildcard log, the queued packets and the wildcard indices are named exactly. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The queued packets without the first packet of each row in `failed`. -/
def udpHeadsRemoved (failed : List Usize) (tagged : List (Usize × Udp.Host.PendingSend)) :
    List (Usize × Udp.Host.PendingSend) :=
  failed.foldl (fun left i => left.eraseP fun e => decide (e.1 = i)) tagged

/-- The wildcard after the first entry of each row in `failed` left. -/
def ColdWildcardTracked.behindHeads (failed : List Usize) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  if t.occ.slot ∈ failed then { t with pos := t.pos - 1 } else t

/-- Each row of `failed` puts its packet's refusal in the report slot, and one
pull hands it up. -/
def udpFailedRowsEvents (failed : List Usize) : ColdWildcardEgressEvents where
  ordinary := failed.flatMap fun _ => [coldWildcardRefillEvent, coldWildcardDeliverEvent .addressUnreachable6]
  pulls := failed.map fun i => .up (.record (udpRefusalReport i .AddressUnreachable6))
  wildcards := []

/-- The pull that hands up the refusal `owed` for row `slot`. A wildcard's refusal
goes to the wildcard log, since the ordinary run never held that send. -/
def coldWildcardOwedReportEvents (slot : Usize) :
    Option fictionet_interface_datagrams.SendRefusal →
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) → ColdWildcardEgressEvents
  | none, _ => .empty
  | some why, none =>
    ⟨[coldWildcardDeliverEvent (ipSendRefusalOf why)], [.up (.record (udpRefusalReport slot why))], []⟩
  | some why, some (occ, _) => ⟨[], [], [.drainUnsentRefusal occ why (udpRefusalReport occ.slot why)]⟩

theorem pendingAtRow_eraseP (i j : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) :
    pendingAtRow i (tagged.eraseP fun e => decide (e.1 = j)) =
      if i = j then (pendingAtRow i tagged).tail else pendingAtRow i tagged := by
  induction tagged with
  | nil => simp [pendingAtRow]
  | cons e rest ih =>
    unfold pendingAtRow at ih ⊢
    by_cases here : e.1 = j
    · by_cases sameRow : i = j
      · subst sameRow; simp [here]
      · simp [here, sameRow, Ne.symm sameRow]
    · by_cases sameRow : i = j
      · subst sameRow; simp only [List.eraseP_cons, here, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filterMap_cons] at ih ⊢; exact ih
      · simp only [List.eraseP_cons, here, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filterMap_cons, sameRow] at ih ⊢
        split <;> simp [ih]

/-- Each row of `failed` lost its first packet, and the other rows lost none. -/
theorem pendingAtRow_headsRemoved (i : Usize) {failed : List Usize} (nodup : failed.Nodup)
    (tagged : List (Usize × Udp.Host.PendingSend)) :
    pendingAtRow i (udpHeadsRemoved failed tagged) =
      if i ∈ failed then (pendingAtRow i tagged).tail else pendingAtRow i tagged := by
  induction failed generalizing tagged with
  | nil => simp [udpHeadsRemoved]
  | cons j rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    change pendingAtRow i (udpHeadsRemoved rest (tagged.eraseP fun e => decide (e.1 = j))) = _
    rw [ih nodup, pendingAtRow_eraseP]
    by_cases sameRow : i = j
    · subst sameRow; simp [fresh]
    · simp [sameRow]

theorem udpHeadsRemoved_map (f : Usize × Udp.Host.PendingSend → Usize × Udp.Host.PendingSend)
    (keeps : ∀ e, (f e).1 = e.1) (failed : List Usize) (tagged : List (Usize × Udp.Host.PendingSend)) :
    udpHeadsRemoved failed (tagged.map f) = (udpHeadsRemoved failed tagged).map f := by
  induction failed generalizing tagged with
  | nil => rfl
  | cons j rest ih =>
    change udpHeadsRemoved rest ((tagged.map f).eraseP fun e => decide (e.1 = j)) =
      (udpHeadsRemoved rest (tagged.eraseP fun e => decide (e.1 = j))).map f
    rw [← ih, List.eraseP_map]
    congr 2
    exact congrArg (List.eraseP · tagged) (funext fun e => by simp [keeps e])

/-- Removing the first packet of row `i` splits the queue at that packet. -/
theorem udpHeadsRemoved_cons {i : Usize} {earlier later : List (Usize × Udp.Host.PendingSend)}
    {packet : Udp.Host.PendingSend} (first : pendingAtRow i earlier = []) (rest : List Usize) :
    udpHeadsRemoved (i :: rest) (earlier ++ (i, packet) :: later) = udpHeadsRemoved rest (earlier ++ later) := by
  change udpHeadsRemoved rest ((earlier ++ (i, packet) :: later).eraseP fun e => decide (e.1 = i)) = _
  have absent : ∀ e ∈ earlier, ¬ decide (e.1 = i) = true := fun e he sameRow => by
    have := (List.filterMap_eq_nil_iff.mp first) e he
    rw [ite_eq_left (of_decide_eq_true sameRow)] at this; cases this
  rw [List.eraseP_append_right _ absent]
  simp

theorem ColdWildcardTracked.behindHeads_cons {i : Usize} {rest : List Usize} (fresh : i ∉ rest)
    (t : ColdWildcardTracked) :
    (if t.occ.slot = i then { t with pos := t.pos - 1 } else t).behindHeads rest = t.behindHeads (i :: rest) := by
  unfold ColdWildcardTracked.behindHeads
  by_cases here : t.occ.slot = i
  · simp [here, fresh]
  · simp [here]

theorem ColdWildcardTracked.behindHeads_nil (tracked : List ColdWildcardTracked) :
    tracked.map (·.behindHeads []) = tracked := by
  simp [ColdWildcardTracked.behindHeads]

section ColdWildcardFailedDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem ColdWildcardManyOwingState.drain_failed {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u out : UdpState}
    {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {why : fictionet_interface_datagrams.SendRefusal} {failed : List Usize}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (owed : u.send_error = some why)
    (rows : UdpRowsWhere mem u.rows n (· = .Failed) failed)
    (drain : UdpSendErrorDrain mem now u out) :
    let added := (coldWildcardOwedReportEvents u.send_error_at (some why) refusal).append (udpFailedRowsEvents failed)
    ∃ q', q'.live = q.live ∧
      ColdWildcardManyTableState mem c₀ facts₀ n out (l ++ added.ordinary) (h ++ added.pulls) q'
        (udpHeadsRemoved failed tagged) (tracked.map (·.behindHeads failed)) none (wcLog ++ added.wildcards) := by
  intro added
  suffices whole : ∃ found, UdpRowsWhere mem u.rows n (· = .Failed) found ∧ ∃ q', q'.live = q.live ∧
      ColdWildcardManyTableState mem c₀ facts₀ n out
        (l ++ ((coldWildcardOwedReportEvents u.send_error_at (some why) refusal).append (udpFailedRowsEvents found)).ordinary)
        (h ++ ((coldWildcardOwedReportEvents u.send_error_at (some why) refusal).append (udpFailedRowsEvents found)).pulls)
        q' (udpHeadsRemoved found tagged) (tracked.map (·.behindHeads found)) none
        (wcLog ++ ((coldWildcardOwedReportEvents u.send_error_at (some why) refusal).append
          (udpFailedRowsEvents found)).wildcards) by
    obtain ⟨found, rows', rest⟩ := whole
    obtain rfl := rows.unique rows'
    exact rest
  clear added rows failed
  induction drain generalizing l h q tagged tracked refusal wcLog why with
  | done free => rw [free] at owed; cases owed
  | @step u mid out _ _ _ once rest ih =>
    obtain ⟨p, pull⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, once⟩
    obtain ⟨rfl, _, l₁, h₁, q₁, log₁, taken, refill⟩ := st.body.pull_send_error
      (udpRowsOkOfLawful storage.rows) wcLog st.run st.kept
      (st.notUnfit.resolve_left (by rw [owed]; simp)) owed pull
    -- The report handed up.
    obtain ⟨rfl, rfl, rfl, live⟩ :
        l₁ = l ++ (coldWildcardOwedReportEvents u.send_error_at (some why) refusal).ordinary ∧
        h₁ = h ++ (coldWildcardOwedReportEvents u.send_error_at (some why) refusal).pulls ∧
        log₁ = wcLog ++ (coldWildcardOwedReportEvents u.send_error_at (some why) refusal).wildcards ∧
        q₁.live = q.live := by
      cases taken with
      | wildcard => simp [coldWildcardOwedReportEvents]
      | ordinary => simp [coldWildcardOwedReportEvents, coldWildcardDelivered, pulled]
    cases refill with
    | empty noneFailed frame state =>
      cases rest with
      | step owed' => rw [frame] at owed'; cases owed'
      | done free =>
        refine ⟨[], .empty fun i sock inside read => noneFailed i sock inside read, q₁, live, ?_⟩
        rw [ColdWildcardTracked.behindHeads_nil]
        simpa [ColdWildcardEgressEvents.append, udpFailedRowsEvents, udpHeadsRemoved] using state
    | lookupFailed d packet token earlier later inside first gone ordinary _ _ split head _ _ frame state =>
      have owed' : mid.send_error = some .AddressUnreachable6 := by rw [frame]
      have slot : mid.send_error_at = d.slot := by rw [frame]
      obtain ⟨found, tail, q', live', final⟩ := ih state.toOwing (wcLog := _) owed'
      obtain ⟨sock, tx', es, met, pay, read, at_, cause, before, _, _⟩ := gone.head
      have failed : sock.wait_v6 = .Failed := by
        cases cause with
        | unfit _ _ report => rw [‹d.report = .IpResult _ _›] at report; cases report
        | unresolved failed => exact failed
      have nonempty : sock.tx.len ≠ 0#usize := fun h0 => by
        have := before.len; rw [h0] at this; simp at this
      have fresh : d.slot ∉ found := fun h => by
        obtain ⟨_, sk, read', _, waits⟩ := (tail.mem_iff _).mp h
        obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans read'))
        cases waits
      refine ⟨d.slot :: found, tail.cons inside read nonempty failed
        (fun j sk below => first j sk below) at_ (by simp) gone.other, q', live'.trans live, ?_⟩
      rw [split, udpHeadsRemoved_cons head, ← List.map_congr_left fun t _ =>
        ColdWildcardTracked.behindHeads_cons fresh t, ← Function.comp_def, ← List.map_map]
      simpa [ColdWildcardEgressEvents.append, udpFailedRowsEvents, coldWildcardOwedReportEvents, slot,
        ipSendRefusalOf, Function.comp_def] using final

end ColdWildcardFailedDrain

#print axioms pendingAtRow_headsRemoved
#print axioms ColdWildcardManyOwingState.drain_failed

end StackGlue.Poll
