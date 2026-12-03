import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpLayerTopInv
import TcpLayerTopHandshakeReclaim
import TcpLayerTopHandshakeHostLog
import TcpProtoSpec.Progress
import TcpLayerTopRecoverableRecoverable

/-! # TcpLayerTopRecoverable: OnTime and Recoverable step lemmas for phases 1 to 4 -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section OnTimeHelpers
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-- Monotonicity of `Recoverable` in the lower time bound: `t₁ ≤ t₂ → Recoverable l t₂ → Recoverable l t₁`. -/
theorem recoverable_mono_le {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hrec : (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t₂) :
    (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t₁ := by
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  exact ⟨ext, hown, fun e he ta hta => Nat.le_trans hle (hfrom e he ta hta), hfin⟩

/-- Extract `AckDeadlinesOkCalls`, closed `FinishedAckOkCalls`, and live `needsAck` deadlines
directly from `TcpTopRel` + `Recoverable l t` via `RfcFormTcpUniq`! -/
theorem ackDeadlines_and_live_of_rel_recoverable
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (ht : s.clock.val ≤ t)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable l t) :
    (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, AckDeadlinesOkCalls l nm c.agreed c.proto) ∧
    (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, ¬ ActiveRowOwns mem laws s l nm c →
      FinishedAckOkCalls l nm c.agreed c.proto) ∧
    (∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) := by
  have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have hrec_lat : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l) :=
    recoverable_mono_le (by rw [← hClk.clock_eq]; exact ht) hrec
  refine ⟨?_, ?_, ?_⟩
  · intro nm hnm c hc
    exact Uniq.ackDeadlinesOkCalls_of_recoverable hR ht_h hrec hnm
      (hRows.reopen_no_syn_data nm hnm) (hRows.listen_start_clean nm hnm) hc (hRows.all_syns_ws nm hnm c hc)
  · intro nm hnm c hc hna
    exact ((hRows.closed_inc_ended nm hnm c hc hna).2.2 hrec_lat).2
  · intro i row inc hact
    exact Uniq.unacked_needsAck_deadline_of_recoverable hR ht_h hrec hact.2.2.2.in_names
      (hRows.reopen_no_syn_data _ hact.2.2.2.in_names) (hRows.listen_start_clean _ hact.2.2.2.in_names)
      hact.2.2.1 hact.2.2.2.not_ended
      (hRows.all_syns_ws _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1))

/-- **1-line `OnTime` discharger when `toHostLog (l ++ es) = toHostLog l` with the same `cs`**
(covers `clockTick`, `pullReport`, `sendReply`, `unsentReply`, `deferred`, `hostRefused`,
`localSetting`, `upperRefusal`, `flushAbort`, etc.)! -/
theorem onTime_of_rel_same_host
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hRows' : RowsInv mem laws config key s' cs (l ++ es))
    (hsame_host : toHostLog (l ++ es) = toHostLog l)
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ es)) :
    OnTime (tcpHostForm config.receive_bytes key) l es t t := by
  intro hrec
  obtain ⟨hack_l, hfin_l, _⟩ := ackDeadlines_and_live_of_rel_recoverable hClk hR hRows ht hrec
  have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs := by rwa [hsame_host]
  have hack_all : ∀ nm ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs nm,
      AckDeadlinesOkCalls (l ++ es) nm c.agreed c.proto := by
    intro nm hnm c hc
    rw [hsame_host] at hnm
    exact ackDeadlinesOkCalls_append_right (hack_l nm hnm c hc)
  have hfin_closed : ∀ nm ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs nm,
      ¬ ActiveRowOwns mem laws s' (l ++ es) nm c →
      FinishedAckOkCalls (l ++ es) nm c.agreed c.proto := by
    intro nm hnm c hc hna'
    have hend_c : ended c.proto = true := (hRows'.closed_inc_ended nm hnm c hc hna').1
    have hna : ¬ ActiveRowOwns mem laws s l nm c := by
      rintro ⟨_, _, _, _, _, hm⟩
      rw [hm.not_ended] at hend_c; cases hend_c
    rw [hsame_host] at hnm
    exact finishedAckOkCalls_append_right (hfin_l nm hnm c hc hna)
  have hno_missed : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ es) i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) (slotRecordId i row) r := by
    intro i row inc hact idx r hi hna
    have hnm_l : slotRecordId i row ∈ names (toHostLog l) := by
      rw [← hsame_host]; exact hact.2.2.2.in_names
    have h0 := Uniq.unacked_needsAck_deadline_of_recoverable hR ht_h hrec hnm_l
      (hRows.reopen_no_syn_data _ hnm_l) (hRows.listen_start_clean _ hnm_l)
      hact.2.2.1 hact.2.2.2.not_ended
      (hRows.all_syns_ws _ hnm_l inc (List.mem_of_getLast? hact.2.2.1))
      idx r hi hna
    rcases h0 with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
    · exact Or.inl ⟨k, tx, hik, hk, htime.imp id ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr (Or.inl hlt)
    · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  exact recoverable_of_rel_at hClk' hQ' hR' hRows' ht' hack_all hfin_closed hno_missed icmp

/-- **`DueInv`-powered `Recoverable` theorem (for `wake_step` and `prepare = none`):**
If `TcpTopRel` holds with `Recoverable l (latest l)`, and at target time `t ≥ s.clock.val`
every active row with an armed ACK deadline satisfies `¬ (row.ack_owed ∧ row.owes)` and
`(row.timers.ack ≠ FAR → t ≤ row.timers.ack.val)`, then `Recoverable l t` holds! -/
theorem recoverable_of_rel_due_at
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hDue : DueInv mem laws s cs l)
    (ht : s.clock.val ≤ t)
    (hrec_lat : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l))
    (hrows_ok : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      ¬ (row.ack_owed = true ∧ row.owes = true) ∧
      (row.timers.ack ≠ seq.FAR → t ≤ row.timers.ack.val)) :
    (tcpHostForm config.receive_bytes key).Recoverable l t := by
  have hrec_clk : (tcpHostForm config.receive_bytes key).Recoverable l s.clock.val := by
    rw [hClk.clock_eq]; exact hrec_lat
  obtain ⟨hack_all, hfin_closed, hlive_clk⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hClk hR hRows (Nat.le_refl _) hrec_clk
  refine recoverable_of_rel_at hClk hQ hR hRows ht hack_all hfin_closed ?_
    (unmatchedIcmpOk_of_recoverable hrec_lat)
  intro i row inc hact idx r hi hna
  by_cases hex : ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
      acksRx inc.agreed (inc.proto.take idx) r tx = true
  · -- Already acked in `inc.proto`! Extract its timing from `hlive_clk` (or `hack_all`!).
    -- Actually, wait: `hlive_clk` gives either a timely ACK, or `s.clock.val < r.t + ackDelayMs`, or `AckDeferredBelow`!
    -- Wait: if `hex` gives an ACK `k` with `r.t + ackDelayMs ≤ tx.t`, then `hack_all` at `(idx, k)` ALREADY gives
    -- either an EARLIER timely ACK `k' < k`, OR `AckDeferredBelow l nm r`!
    obtain ⟨k, tx, hik, hk, hacks⟩ := hex
    by_cases hlt : tx.t < r.t + ackDelayMs
    · exact Or.inl ⟨k, tx, hik, hk, Or.inl hlt, hacks⟩
    · rcases hack_all _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1)
          idx k r hik hi hna ⟨.sent tx, hk, by simp [Event.time]; omega⟩ with
        ⟨k', tx', hik', _, hk', hkt', hacks'⟩ | hdef
      · exact Or.inl ⟨k', tx', hik', hk', Or.inl hkt', hacks'⟩
      · exact Or.inr (Or.inr hdef)
  · -- Unacked in `inc.proto`: `DueInv.ack_deadline_armed` applies directly!
    have hunacked : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) r tx = false := by
      intro k tx hik hk
      cases ha : acksRx inc.agreed (inc.proto.take idx) r tx with
      | false => rfl
      | true => exact False.elim (hex ⟨k, tx, hik, hk, ha⟩)
    obtain ⟨_, _, _, hcases⟩ := hDue.ack_deadline_armed i row inc idx r hact hi hna hunacked
    obtain ⟨hno_owes, hack_ge⟩ := hrows_ok i row inc hact
    rcases hcases with h1 | ⟨_, _, hdef⟩ | ⟨hne_far, hlt_ack⟩
    · exact False.elim (hno_owes h1)
    · rcases hdef with hdb | hclk_ge
      · exact Or.inr (Or.inr hdb)
      · rcases hlive_clk i row inc hact idx r hi hna with
          ⟨k, tx, hik, hk, _, hacks⟩ | hlt_clk | hdb
        · exact False.elim (hex ⟨k, tx, hik, hk, hacks⟩)
        · omega
        · exact Or.inr (Or.inr hdb)
    · have := hack_ge hne_far
      exact Or.inr (Or.inl (by omega))

#print axioms onTime_of_rel_same_host

#print axioms recoverable_of_rel_due_at

end OnTimeHelpers

end TcpLayerTopRecoverable
