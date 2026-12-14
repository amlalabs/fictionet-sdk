import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Timers.Burst.Host.PathMssFrame
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf

/-! # A prepared row stays ready when only its path MSS changes

`PreparedRowReady` reads the row's planner, segment builder and R1/R2 gate runs, and its
fields; none of them reads the path MSS (`PathMssFrame`, and `retransmission_allowed`
through `retransmission_allowed_spec`, whose answer and row depend on the timers, the
send state and the settings only). A row ready for `built` stays ready for it with any
path MSS. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A denied resend is denied with any path MSS, and leaves the row with that path MSS. -/
theorem retransmission_allowed_denied_path_mss {g checked : conn.Conn B E} {flags : U8}
    {now : U64} (p : U64)
    (denied : arrive.Conn.retransmission_allowed iR iM eR eM g flags now = ok (false, checked)) :
    arrive.Conn.retransmission_allowed iR iM eR eM
        { g with incarnation.send_cold.path_mss := p } flags now =
      ok (false, { checked with incarnation.send_cold.path_mss := p }) := by
  obtain ⟨allow, row', run, deny, -⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM g flags now
  rw [denied] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
  obtain ⟨blocked, rowEq⟩ := deny rfl
  obtain ⟨allow1, row1, run1, deny1, allowed1⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM
      { g with incarnation.send_cold.path_mss := p } flags now
  cases allow1 with
  | false =>
    obtain ⟨-, rowEq1⟩ := deny1 rfl
    rw [run1, rowEq1, rowEq]
  | true =>
    exfalso
    obtain ⟨-, notBlocked⟩ := allowed1 rfl
    have notExempt : ¬ TcpLayerRetransAllowed.FirstSynAckExempt g flags := by
      intro exempt
      have answer := TcpLayerRetransAllowed.retransmission_allowed_exempt iR iM eR eM g flags now
        exempt
      rw [denied] at answer
      cases (Prod.mk.inj (Library.ok_inj answer)).1
    exact notBlocked notExempt blocked

theorem DeniedRetransmission.path_mss {prepared : conn.Conn B E}
    (denied : DeniedRetransmission iR iM eR eM prepared) (p : U64) :
    DeniedRetransmission iR iM eR eM { prepared with incarnation.send_cold.path_mss := p } := by
  obtain ⟨source, gate, checked, plan, at_, planned, gateEq, seqLt, occupies, allowed, back, now⟩ :=
    denied
  refine ⟨{ source with incarnation.send_cold.path_mss := p },
    { gate with incarnation.send_cold.path_mss := p },
    { checked with incarnation.send_cold.path_mss := p }, plan, at_,
    by rw [plan_path_mss]; exact planned, ?_, seqLt, occupies,
    retransmission_allowed_denied_path_mss p allowed, ?_, now⟩
  · exact congrArg (fun row : conn.Conn B E => { row with incarnation.send_cold.path_mss := p }) gateEq
  · exact congrArg (fun row : conn.Conn B E => { row with incarnation.send_cold.path_mss := p }) back

/-- A prepared row is ready with any path MSS. -/
theorem PreparedRowReady.path_mss {c : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len) (p : U64) :
    PreparedRowReady iR iM eR eM { c with incarnation.send_cold.path_mss := p } built len where
  len_eq := ready.len_eq
  built_ok := by rw [build_path_mss]; exact ready.built_ok
  plan_facts := ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max,
    ready.plan_facts.progress, ready.plan_facts.ka_exact⟩
  cold_tx_sound := ready.cold_tx_sound
  tx_ok := ready.tx_ok
  iss_una := ready.iss_una
  iss_next := ready.iss_next
  next_max := ready.next_max
  una_max := ready.una_max
  max_lt := ready.max_lt
  rto_ge := ready.rto_ge
  ka_ms_ok := ready.ka_ms_ok
  ut_ms_ok := ready.ut_ms_ok
  idle_ok := ready.idle_ok
  plan_origin := ready.plan_origin
  live := ready.live
  occupied_not_time_wait := ready.occupied_not_time_wait
  syn_seated := ready.syn_seated
  unsent_syn := ready.unsent_syn
  plan_start := ready.plan_start
  planner_source := by
    rcases ready.planner_source with ⟨source, same, cwnd, planned⟩ | ⟨text, ack, seq, owed, denied⟩
    · refine Or.inl ⟨{ source with incarnation.send_cold.path_mss := p }, ?_, cwnd,
        by rw [plan_path_mss]; exact planned⟩
      exact congrArg (fun row : conn.Conn B E => { row with incarnation.send_cold.path_mss := p }) same
    · exact Or.inr ⟨text, ack, seq, owed, denied.path_mss p⟩
  first_syn_ack := ready.first_syn_ack

/-- Resolution bookkeeping is preserved by the denied retransmission check. -/
theorem retransmission_allowed_denied_resolution_fields {g checked : conn.Conn B E} {flags : U8}
    {now : U64} (p : U64) (soft : Option fictionet_interface_datagrams.IcmpMessage)
    (changed : Bool) (reports : conn.Reports)
    (denied : arrive.Conn.retransmission_allowed iR iM eR eM g flags now = ok (false, checked)) :
    arrive.Conn.retransmission_allowed iR iM eR eM
        { g with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports } flags now =
      ok (false, { checked with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports }) := by
  obtain ⟨allow, row', run, deny, -⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM g flags now
  rw [denied] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
  obtain ⟨blocked, rowEq⟩ := deny rfl
  obtain ⟨allow1, row1, run1, deny1, allowed1⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM
      { g with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports } flags now
  cases allow1 with
  | false =>
    obtain ⟨-, rowEq1⟩ := deny1 rfl
    rw [run1, rowEq1, rowEq]
  | true =>
    exfalso
    obtain ⟨-, notBlocked⟩ := allowed1 rfl
    have notExempt : ¬ TcpLayerRetransAllowed.FirstSynAckExempt g flags := by
      intro exempt
      have answer := TcpLayerRetransAllowed.retransmission_allowed_exempt iR iM eR eM g flags now
        exempt
      rw [denied] at answer
      cases (Prod.mk.inj (Library.ok_inj answer)).1
    exact notBlocked notExempt blocked

theorem DeniedRetransmission.resolution_fields {prepared : conn.Conn B E}
    (denied : DeniedRetransmission iR iM eR eM prepared) (p : U64) (soft : Option fictionet_interface_datagrams.IcmpMessage)
    (changed : Bool) (reports : conn.Reports) :
    DeniedRetransmission iR iM eR eM { prepared with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports } := by
  obtain ⟨source, gate, checked, plan, at_, planned, gateEq, seqLt, occupies, allowed, back, now⟩ :=
    denied
  refine ⟨{ source with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports },
    { gate with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports },
    { checked with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports }, plan, at_,
    by rw [plan_resolution_fields]; exact planned, ?_, seqLt, occupies,
    retransmission_allowed_denied_resolution_fields p soft changed reports allowed, ?_, now⟩
  · exact congrArg (fun row : conn.Conn B E => { row with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports }) gateEq
  · exact congrArg (fun row : conn.Conn B E => { row with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports }) back

/-- Updating resolution bookkeeping preserves the prepared send. -/
theorem PreparedRowReady.resolution_fields {c : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len) (p : U64) (soft : Option fictionet_interface_datagrams.IcmpMessage)
    (changed : Bool) (reports : conn.Reports) :
    PreparedRowReady iR iM eR eM { c with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports } built len where
  len_eq := ready.len_eq
  built_ok := by rw [build_resolution_fields]; exact ready.built_ok
  plan_facts := ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max,
    ready.plan_facts.progress, ready.plan_facts.ka_exact⟩
  cold_tx_sound := ready.cold_tx_sound
  tx_ok := ready.tx_ok
  iss_una := ready.iss_una
  iss_next := ready.iss_next
  next_max := ready.next_max
  una_max := ready.una_max
  max_lt := ready.max_lt
  rto_ge := ready.rto_ge
  ka_ms_ok := ready.ka_ms_ok
  ut_ms_ok := ready.ut_ms_ok
  idle_ok := ready.idle_ok
  plan_origin := ready.plan_origin
  live := ready.live
  occupied_not_time_wait := ready.occupied_not_time_wait
  syn_seated := ready.syn_seated
  unsent_syn := ready.unsent_syn
  plan_start := ready.plan_start
  planner_source := by
    rcases ready.planner_source with ⟨source, same, cwnd, planned⟩ | ⟨text, ack, seq, owed, denied⟩
    · refine Or.inl ⟨{ source with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports }, ?_, cwnd,
        by rw [plan_resolution_fields]; exact planned⟩
      exact congrArg (fun row : conn.Conn B E => { row with incarnation.wait_v6 := p, incarnation.soft_error := soft, changed, reports }) same
    · exact Or.inr ⟨text, ack, seq, owed, denied.resolution_fields p soft changed reports⟩
  first_syn_ack := ready.first_syn_ack

theorem PreparedRowReady.wait_v6 {c : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len) (token : U64) :
    PreparedRowReady iR iM eR eM { c with incarnation.wait_v6 := token } built len :=
  ready.resolution_fields token c.incarnation.soft_error c.changed c.reports

end TcpLayerTopTimersBurstHost
