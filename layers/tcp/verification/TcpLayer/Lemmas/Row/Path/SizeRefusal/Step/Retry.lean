import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Retry
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Row.Path

/-! # The path retry of the row after a lowering size refusal

`RowPathRetry.after_size_reduction` reads the MSS budget and the sent FIN of
the row in the case a retry is armed only. A size refusal may refuse the
first SYN of an active OPEN, where the row's timestamp option need not be
the agreement's; no retry is armed there (a retry is armed after the SYN is
acknowledged, `FlightWf.retry_after_syn`). These are the same lemmas with
those two facts asked for an armed retry only, and the facts an armed
retry gives (`size_armed_facts`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerPathRetry

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowPathRetry.after_size_reduction` with the FIN bound and the MSS budget
asked for an armed retry only. -/
theorem RowPathRetry.after_size_cut {law : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {agreed : Agreed} {tr : List (Entry Message)}
    {t limit textBound : Nat}
    (retry : RowPathRetry law before agreed tr)
    (wf : FlightWf law before.flight before.send.iss.val before.send.una.val
      before.send.max.val textBound)
    (finBelowMax : before.flight.retry_end ≠ 0#u64 → ∀ at_ : U64,
      before.incarnation.send.fin = .Sent at_ → at_.val < before.send.max.val)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (lowered : after.agreed.send_mss.val < before.agreed.send_mss.val)
    (budget : before.flight.retry_end ≠ 0#u64 →
      after.agreed.send_mss.val + flightDataHeaderLen agreed = limit) :
    RowPathRetry law after agreed (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) := by
  have unsentNew : ∀ e ∈ [Entry.wire (Message := Message) (Event.pathMtuReduced t limit)],
      ∀ z m, e ≠ Entry.sent z m := by
    intro e member z m same
    subst same
    simp at member
  have history := retry.history
  have newHistory : FlightAtWireCut law after agreed
      (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pos low high
      rw [una] at low
      rw [max] at high
      have projected : proj (tr ++ [Entry.wire (Message := Message)
          (Event.pathMtuReduced t limit)]) = proj tr ++ [Event.pathMtuReduced t limit] := by
        unfold proj
        rw [List.filterMap_append]
        rfl
      rw [projected, ZeroWindow.sndState_append]
      exact history.outstanding pos low high
    · intro i pos indexed fromUna
      rw [tracked] at indexed ⊢
      rw [una] at fromUna
      show (flightGroupAt law before.flight i).1 ≤ pos →
        pos < (flightGroupAt law before.flight i).2.1 →
        ∃ packet, lastTxOf agreed _ (UInt32.ofNat pos) = some packet ∧
          (flightGroupAt law before.flight i).2.2 + flightDataHeaderLen agreed ≤
            packet.bytes.length
      intro low high
      rw [lastTxOf_append_unsent agreed tr _ _ unsentNew]
      exact history.dataLast i pos indexed fromUna low high
    · intro at_ sent low kept
      rw [fin] at sent
      rw [una] at low
      rw [tracked] at kept ⊢
      rw [lastTxOf_append_unsent agreed tr _ _ unsentNew]
      exact history.finLast at_ sent low kept
  refine ⟨newHistory, by rw [tracked]; exact retry.marked, ?_,
    by rw [tracked, max]; exact retry.pending⟩
  intro active
  rw [tracked] at active
  obtain ⟨j0, limit0, armed0⟩ := retry.armed active
  have newBudget := budget active
  have smaller : limit < limit0 := by
    have old := armed0.budget
    omega
  refine ⟨tr.length, limit, ⟨t, by simp⟩, ?_, newBudget, ?_, ?_⟩
  · intro k t' n after inside
    simp only [List.length_append, List.length_cons, List.length_nil] at inside
    omega
  · intro pos low selectable
    rw [tracked] at selectable
    rw [una] at low
    obtain ⟨i, present, start, stop, why⟩ := selectable
    have beforeMax : pos < before.send.max.val := by
      obtain ⟨_, _, _, _, maxBound, _⟩ := wf.groups_wf i present
      exact Nat.lt_of_lt_of_le stop maxBound
    rcases why with large | rest
    · obtain ⟨packet, last, length⟩ := history.dataLast i pos present low start stop
      exact cutBacks_at_size_reduction
        ⟨history.outstanding pos low beforeMax, packet, last, by omega⟩
    · have backed := armed0.data pos low ⟨i, present, start, stop, Or.inr rest⟩
      obtain ⟨s, last, large⟩ := backed.last armed0.reduced
      exact cutBacks_at_size_reduction
        ⟨history.outstanding pos low beforeMax, s, last, by omega⟩
  · intro pending at_ sent low
    rw [tracked] at pending
    rw [fin] at sent
    rw [una] at low
    have backed := armed0.fin pending at_ sent low
    obtain ⟨s, last, large⟩ := backed.last armed0.reduced
    exact cutBacks_at_size_reduction
      ⟨history.outstanding at_.val low (finBelowMax active at_ sent), s, last, by omega⟩

/-- The record form of `RowPathRetry.after_size_cut`. -/
theorem RowRetry.after_size_cut {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc next : Inc Msg}
    {t limit textBound : Nat} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (wf : FlightWf lwE row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (finBelowMax : row.flight.retry_end ≠ 0#u64 → ∀ at_ : U64,
      row.incarnation.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (tracked : after.flight = row.flight)
    (una : after.send.una = row.send.una) (max : after.send.max = row.send.max)
    (fin : after.incarnation.send.fin = row.incarnation.send.fin)
    (state : HasFourTuple after.state → HasFourTuple row.state)
    (lowered : after.agreed.send_mss.val < row.agreed.send_mss.val)
    (budget : row.flight.retry_end ≠ 0#u64 →
      after.agreed.send_mss.val + flightDataHeaderLen inc.agreed = limit)
    (agreed : next.agreed = inc.agreed)
    (log : entries next.log = entries inc.log ++ [Entry.wire (Event.pathMtuReduced t limit)] ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE after (init ++ [next]) := by
  refine RowRetry.snoc fun four => ?_
  have reduced := RowPathRetry.after_size_cut (t := t) (retry.last (state four)) wf
    finBelowMax tracked una max fin lowered budget
  have whole := reduced.frame (after := after) rfl rfl rfl rfl rfl silent
  rw [agreed, log]
  exact whole

variable {cookieKey : Option TcpCookieKey}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The facts an armed retry gives: the row's options are those the log
agreed, and a sent FIN lies below SND.MAX. -/
theorem size_armed_facts {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hslot : SlotSome mem s at_ row)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (armed : row.flight.retry_end ≠ 0#u64) :
    rowOptions row = (if inc.agreed.tsOk then 12 else 0) ∧
      ∀ at' : U64, row.send.fin = .Sent at' → at'.val < row.send.max.val := by
  have synced : row.send.iss.val < row.send.una.val :=
    (hRows.slot_wf at_ row hslot).flight.bounds.retry_after_syn
      (fun zero => armed (UScalar.eq_of_val_eq zero))
  have wf := (hRows.slot_wf at_ row hslot).connected four
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans wf.una_le_next wf.next_le_max
  have opening := (hRows.syn_una_iss_sync at_ row hslot four).1
  have notSynSent : row.state ≠ .SynSent := by
    intro state
    have same := opening (Or.inl state)
    rw [same] at synced
    exact Nat.lt_irrefl _ synced
  obtain ⟨_, _, _, tsRead, _, _⟩ := matched.agreed_sync four notSynSent
  refine ⟨?_, ?_⟩
  · rw [tsRead]
    unfold rowOptions
    cases row.agreed.stamps <;> rfl
  · intro at' finSent
    by_cases acknowledged : at'.val < row.send.una.val
    · omega
    · cases finAcked : ourFinAcked inc.agreed inc.proto
      · have member : inc ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
        obtain ⟨_, -, -, trace⟩ :=
          (hR.1 (slotRecordId at_ row) matched.in_names).2.2.2.2.2.2.2.2 inc member
        obtain ⟨_, maxRead, _⟩ := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position_of_log
          matched four finAcked at' finSent trace wf.iss_le_una unaMax wf.fin_sent
          (hRows.send_max_le_buf at_ row hslot four)
        omega
      · have stateRead := (matched.state_sync four).2.2.2
        rw [finAcked] at stateRead
        have state : row.state = .FinWait2 := by
          cases state : row.state <;> rw [state] at stateRead live <;>
            first | exact (live rfl).elim | cases stateRead
        obtain ⟨_, _, other, otherSent, below⟩ :=
          TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs matched state
        rw [finSent] at otherSent
        cases otherSent
        exact (acknowledged below).elim

end TcpLayerSizeRefusal
