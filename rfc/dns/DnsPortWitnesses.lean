import DnsSatisfiable

/-!
# Witnesses for `QueryAddressing`: the configured server port

A query goes to one of the configured servers, at the port configured for it;
53 (`serverPort`) is the default a server entry gets (RFC 1035 4.2.1, 4.2.2).

* `configured_port_ok` and `lookup_l1p`: a query to a server configured on
  port 5353 is accepted, alone and as the lookup `l1` with its server there;
* `other_port_rejected` and `l1w_rejected`: a query to that server's address
  on port 53, which is not its configured port, is rejected;
* `unconfigured_rejected`: a query to an address with no configured server is
  rejected.
-/

namespace Dns.PortWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

/-- The server of `l1`, configured on port 5353. -/
@[simp] def server5353 : Endpoint := ⟨[192, 0, 2, 1], 5353⟩

theorem configured_port_ok : QueryAddressing [server5353] server5353 :=
  List.mem_singleton_self _

theorem other_port_rejected : ¬ QueryAddressing [server5353] server := by decide

/-- A query to an address with no configured server: rejected. -/
theorem unconfigured_rejected : ¬ QueryAddressing [server5353] server2 := by decide

/-- `l1` with its server configured on port 5353, and its query and reply
there. -/
def l1p : Lookup :=
  { l1 with
    log := [.sent 1000 .udp (client 40000) server5353 (b q1),
      .received 1000 .udp server5353 (client 40000) (b r1)],
    servers := [server5353] }

theorem tab_l1p : ∀ i < 2, ∀ j < 2,
    answersB true l1p i j = if i = 1 ∧ j = 0 then some (q1, r1) else none := by decide +kernel
theorem used_l1p : l1p.usedReply true = some r1 := by decide +kernel

theorem lookup_l1p : LookupOk requestor l1p := by
  have ans : ∀ {i j q r}, l1p.Answers true i j q r → i = 1 ∧ j = 0 ∧ q = q1 ∧ r = r1 := by
    intro i j q r h
    have := answers_table (n := 2) (by decide) tab_l1p h
    split at this
    · rename_i hij
      cases this
      exact ⟨hij.1, hij.2, rfl, rfl⟩
    · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l1p, l1, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by
      by_cases h : server5353 = dst <;> simp only [server5353] at h <;>
        simp [l1p, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h),
    fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l1p] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q1 qsr_q1 rfl configured_port_ok (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i hi
    cases hi
    exact ⟨0, q1, r1, answers_of (by
      show answersB true l1p 1 0 = _
      rw [tab_l1p 1 (by decide) 0 (by decide)]; rfl)⟩
  · intro i j q r h htc
    obtain ⟨-, -, -, rfl⟩ := ans h
    cases htc
  · intro i j q r hi h
    obtain ⟨-, -, -, rfl⟩ := ans h
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl⟩
  · intro res _
    show TemporaryFailureNotAbsence (l1p.usedReply true) res
    rw [used_l1p]
    intro h
    cases h
  · intro i hi j q r h
    obtain ⟨-, -, rfl, rfl⟩ := ans h
    exact ⟨cacheUpdate_l1, negUpdate_l1⟩

/-- `l1p`'s query sent to its server's address on port 53 instead of the
configured 5353. -/
def l1w : Lookup :=
  { l1p with
    log := [.sent 1000 .udp (client 40000) server (b q1),
      .received 1000 .udp server (client 40000) (b r1)] }

theorem l1w_rejected : ¬ LookupOk requestor l1w := by
  intro h
  obtain ⟨q, -, -, -, ha, -⟩ := h.1 0 1000 .udp (client 40000) server (b q1) rfl
  exact other_port_rejected ha

#print axioms configured_port_ok
#print axioms other_port_rejected
#print axioms lookup_l1p
#print axioms l1w_rejected
#print axioms unconfigured_rejected

end Dns.PortWitnesses
