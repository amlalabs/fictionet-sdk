import DnsResponseExists
import DnsPoolCoverage

namespace DnsEngine.Interface

open DnsEngine.Semantics DnsEngine.AnswerWellformed DnsEngine.AnswerData DnsEngine.PoolCoverage

theorem answerIn_rcode_le (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    ∀fuel n seen first, (answerIn zs qt cls fuel n seen first).rcode ≤ 5 := by
  intro fuel
  induction fuel with
  | zero => intro n seen first; simp [answerIn]
  | succ fuel ih =>
    intro n seen first
    simp only [answerIn]
    split
    · split <;> simp
    · split
      · simp
      · split
        · simp
        · split
          · split
            · simp
            · split
              · simp
              · exact ih _ _ _
          · simp

theorem authorityPlan_rcode_le (zs : List Zone) (fuel : Nat) (qn : Dns.Question) :
    (authorityPlan zs fuel qn).rcode ≤ 5 := by
  unfold authorityPlan
  split
  · simp only
    repeat' split <;> simp
  · exact answerIn_rcode_le _ _ _ _ _ _ _

theorem availableAddresses_address_type (zs : List Zone) :
    ∀r ∈ availableAddresses zs, r.type.val = 1 ∨ r.type.val = 28 := by
  intro r hr
  obtain ⟨n,cls,hmem⟩ := availableAddresses_origin hr
  exact (localAddresses_fields zs n cls r hmem).2.2

theorem responseBudget_lower (cfg : Config) (route : Route) (q : Dns.Message) :
    282 ≤ responseBudget cfg route q := by
  have hcfg := cfg.udpSendRange.1
  have hq : 512 ≤ Dns.udpResponseLimit q := by
    unfold Dns.udpResponseLimit
    cases q.opt?
    · exact Nat.le_refl _
    · exact Nat.le_max_left _ _
  cases route with
  | udp l r => change 282 ≤ min cfg.udpSendLimit (Dns.udpResponseLimit q); omega
  | tcp c => change 282 ≤ 65535; decide

theorem serverOutput_writes_of_wire {cfg : Config} {route : Route} {q : Dns.Message}
    {p : AnswerPlan} {zs : List Zone}
    (h : ∃bytes, ResponseWire (.query q) (responseMessage cfg q p) (responseBudget cfg route q)
      (availableAddresses zs) bytes) : ∃bytes, Writes (serverOutput cfg route q p zs) bytes := by
  obtain ⟨rb,hrb⟩ := h
  cases route with
  | udp l r => exact ⟨rb,hrb⟩
  | tcp c => exact ⟨Dns.tcpFrame rb,rb,hrb,rfl⟩

theorem authoritative_serverOutput_writes {zs : List Zone} (hz : ZonesValid zs)
    (cfg : Config) (route : Route) (q : Dns.Message) (qn : Dns.Question)
    (hq : q.question = [qn]) (hn : qn.qname.Valid) (he : immediateError q = none) :
    ∃bytes, Writes (serverOutput cfg route q (authorityPlan zs cfg.workLimit qn) zs) bytes := by
  have hplan : (authorityPlan zs cfg.workLimit qn).rcode ≤ Dns.Rcode.yxDomain :=
    Nat.le_trans (authorityPlan_rcode_le zs cfg.workLimit qn) (by decide)
  apply serverOutput_writes_of_wire
  apply response_wire_exists (normalResponseCode he hplan) (Or.inl hplan)
    ?_ (authorityPlan_answer_ready hz cfg.workLimit qn hn)
    (authorityPlan_authority_ready hz cfg.workLimit qn) (availableAddresses_ready hz)
    (availableAddresses_address_type zs) (authorityPlan_authority_type zs cfg.workLimit qn)
    (authorityPlan_sections_disjoint hz cfg.workLimit qn)
    (authorityPlan_pool_coverage hz cfg.workLimit qn) (responseBudget_lower cfg route q)
  intro x hx
  rw [hq] at hx
  exact List.mem_singleton.mp hx ▸ hn

theorem immediateError_allowed {q : Dns.Message} {code : Nat} (h : immediateError q = some code) :
    code ≤ 5 ∨ code = 16 := by
  unfold immediateError at h
  repeat' first | split at h | cases h
  all_goals omega

theorem error_serverOutput_writes {zs : List Zone} (hz : ZonesValid zs)
    (cfg : Config) (route : Route) (q : Dns.Message) (code : Nat)
    (hq : ∀qn ∈ q.question, qn.qname.Valid) (hc : Dns.optCount q.additional ≤ 1)
    (he : immediateError q = some code) :
    ∃bytes, Writes (serverOutput cfg route q ⟨false,code,[],[]⟩ zs) bytes := by
  apply serverOutput_writes_of_wire
  apply response_wire_exists (errorResponseCode hc he) ?_ hq
    (by simp) (by simp) (availableAddresses_ready hz) (availableAddresses_address_type zs)
    (by simp) (by simp) (by simp) (responseBudget_lower cfg route q)
  exact (immediateError_allowed he).imp (fun h => Nat.le_trans h (by decide)) id

theorem immediateError_none_singleton {q : Dns.Message} (he : immediateError q = none) :
    ∃qn, q.question = [qn] := by
  have hlen : q.question.length = 1 := by
    unfold immediateError at he
    repeat' first | split at he | cases he
    all_goals simp_all
  cases hq : q.question with
  | nil => simp [hq] at hlen
  | cons qn qs =>
    have htail : qs = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [hq, List.length_cons] at hlen
      omega
    exact ⟨qn, by rw [htail]⟩

theorem answered_output_writes (cfg : Config) (a : Asked) (hz : ZonesValid a.zones)
    (hn : ∀qn ∈ a.query.question, qn.qname.Valid) (he : immediateError a.query = none) :
    let plan := match a.query.question with
      | [qn] => authorityPlan a.zones cfg.workLimit qn
      | _ => ⟨false,1,[],[]⟩
    ∃bytes, Writes (serverOutput cfg a.route a.query plan a.zones) bytes := by
  obtain ⟨qn,hq⟩ := immediateError_none_singleton he
  simpa only [hq] using authoritative_serverOutput_writes hz cfg a.route a.query qn hq
    (hn qn (by rw [hq]; exact List.mem_cons_self)) he

theorem failure_serverOutput_writes {zs : List Zone} (hz : ZonesValid zs)
    (cfg : Config) (route : Route) (q : Dns.Message) (code : Nat) (hcode : code ≤ 5)
    (hq : ∀qn ∈ q.question, qn.qname.Valid) (he : immediateError q = none) :
    ∃bytes, Writes (serverOutput cfg route q ⟨false,code,[],[]⟩ zs) bytes := by
  apply serverOutput_writes_of_wire
  have hallowed : code ≤ Dns.Rcode.yxDomain := Nat.le_trans hcode (by decide)
  apply response_wire_exists (normalResponseCode he hallowed) (Or.inl hallowed) hq
    (by simp) (by simp) (availableAddresses_ready hz) (availableAddresses_address_type zs)
    (by simp) (by simp) (by simp) (responseBudget_lower cfg route q)

theorem servfail_serverOutput_writes (cfg : Config) (route : Route) (q : Dns.Message)
    (he : immediateError q = none) (hn : ∀qn ∈ q.question, qn.qname.Valid) :
    ∃bytes, Writes (serverOutput cfg route q ⟨false,2,[],[]⟩ []) bytes :=
  failure_serverOutput_writes (by simp [ZonesValid, localTargetsOK, sourceRecords]) cfg route q 2 (by decide) hn he

#print axioms immediateError_none_singleton
#print axioms answered_output_writes
#print axioms failure_serverOutput_writes
#print axioms servfail_serverOutput_writes

#print axioms answerIn_rcode_le
#print axioms authorityPlan_rcode_le
#print axioms availableAddresses_address_type
#print axioms responseBudget_lower
#print axioms serverOutput_writes_of_wire
#print axioms authoritative_serverOutput_writes
#print axioms immediateError_allowed
#print axioms error_serverOutput_writes

end DnsEngine.Interface
