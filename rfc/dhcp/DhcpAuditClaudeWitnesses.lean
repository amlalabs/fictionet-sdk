import DhcpBehavior
import DhcpRun
import DhcpServerRun
import DhcpLiveRun
import DhcpServerImplCounter
import DhcpServerProofs
import DhcpSpecTests

/-!
# Claude Audit-3 Counterexample Witnesses (DHCP)

Machine-checked negative and positive witnesses under the exact theorem names
from `audit-claude-dhcp-dns-cx/dhcp-*.lean`, proving that every counterexample
pattern is rejected by the fixed DHCP RFC spec (`rfc/dhcp`).

Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/

namespace Dhcp
namespace AuditClaudeWitnesses

open Examples
open Run

/-! ## `dhcp-engine-1.lean` (D2): Non-vacuous rejection by `ClientExpiryMust`, `ClientTimersMust`, `ClientSendMust` -/

/-- `ClientExpiryMust` holds on `.expire`, and rejects any non-`.expire` event
once the bound lease's expiry (`3600000`) has arrived. -/
theorem expiryMust_of_expire_any :
    ClientExpiryMust s4 (.expire 3600000) ∧
    ¬ ClientExpiryMust s4 (.timeT1 3600000) ∧
    ¬ ClientExpiryMust s4 (.retransmit 3600000) := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · have he := h lease 3600000 rfl rfl rfl (Nat.le_refl _)
    cases he
  · have he := h lease 3600000 rfl rfl rfl (Nat.le_refl _)
    cases he

private def badRenewMsg : Message :=
  { extendMsg with opts := collect [(53, [3]), (54, [192, 0, 2, 1])] }

/-- A `DHCPREQUEST` in `RENEWING` carrying Option 54 (`serverId`) is rejected
by `ClientSendMust`, and staying in `.bound` past `T1` (`1800000`) is rejected
by `ClientTimersMust`. -/
theorem renew_conjuncts_any :
    ¬ ClientSendMust 1 s4.hw (.requestRenewing lease.addr lease.server) badRenewMsg ∧
    ¬ ClientTimersMust s4 (.timeT1 1800000) s4 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h54 := h.2.2.2.2.2.2.2.2.2.2.2.1 54
    have hhas : badRenewMsg.has 54 = true := by decide +kernel
    simp [clientOptionRule, Req.mustHold, hhas] at h54
  · exact h.1 lease 1800000 rfl rfl (by decide) rfl (Nat.le_refl _) rfl

private def badReleaseMsg : Message :=
  { discoverMessage with
    ciaddr := 0, broadcast := false,
    opts := collect [(53, [7]), (54, [192, 0, 2, 1])] }

/-- A `DHCPRELEASE` with `ciaddr = 0` (missing the leased address) is rejected
by `ClientSendMust`. -/
theorem release_step_any :
    ¬ ClientSendMust 1 s4.hw (.release lease.addr lease.server) badReleaseMsg := by
  intro h
  have hci := h.2.2.2.2.2.2.2.2.2.1
  exact absurd hci (by decide)

private def badInformMsg : Message :=
  { informMsg with opts := collect [(53, [8]), (54, [192, 0, 2, 1])] }

/-- A `DHCPINFORM` carrying Option 54 (`serverId`) is rejected by
`ClientSendMust`. -/
theorem inform_step_any :
    ¬ ClientSendMust 1 s0.hw (.inform 0xC000020A) badInformMsg := by
  intro h
  have h54 := h.2.2.2.2.2.2.2.2.2.2.2.1 54
  have hhas : badInformMsg.has 54 = true := by decide +kernel
  simp [clientOptionRule, Req.mustHold, hhas] at h54

/-! ## `dhcp-params.lean` (D3): `ServerConfig.SelectOk` and `ServerParamsMust` reject unconfigured options -/

/-- A server configured with nothing for any client, class, or subnet. -/
def emptyCfg (base : ServerConfig) : ServerConfig :=
  { base with perClient := fun _ _ => none, perClass := fun _ _ => none,
              perSubnet := fun _ _ => none }

/-- With no client, class, or subnet parameters, `emptyCfg` selects `[none]`
for unrequested parameters and `SelectOk` rejects inventing Option 3. -/
theorem select_unrequested_none (base : ServerConfig) (net : IPv4) (req : Message)
    (c : UInt8) (hc : req.requests c = false) :
    (emptyCfg base).choices none net req c = [none] ∧
    ¬ (emptyCfg cfg).SelectOk none (netOf discoverMessage iface) discoverMessage
        (fun k => if k == 3 then some [192, 0, 2, 1] else none) := by
  constructor
  · unfold ServerConfig.choices ServerConfig.later
    simp only [hc, emptyCfg, Bool.false_eq_true, ↓reduceIte]
    cases req.opts 60
    · simp
    · simp; exact ite_self _
  · intro h
    have h3 := h 3
    have hreq : discoverMessage.requests 3 = false := by decide +kernel
    have h60 : discoverMessage.opts 60 = none := by decide +kernel
    simp [ServerConfig.choices, ServerConfig.later, emptyCfg, cfg, hreq, h60] at h3

private def badRouterOffer : Message :=
  { offer with opts := collect [(53, [2]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16]),
    (3, [192, 0, 2, 1])] }

/-- With `want = fun _ => none` and no requested options, `ServerParamsMust`
rejects a `DHCPOFFER` that invents an unconfigured Option 3 router. -/
theorem params_must_any :
    (∀ c, discoverMessage.requests c = false) ∧
    ¬ ServerParamsMust self (fun _ => none) (.offer discoverMessage) badRouterOffer := by
  refine ⟨fun c => by unfold Message.requests Message.prl; rw [show discoverMessage.opts 55 = none by decide +kernel]; rfl, ?_⟩
  exact SpecTests.d3_neg

/-! ## `dhcp-unavail.lean` (D5): Decline probation clearing and early-clear rejection in `ServerRunOk` -/

private def probCfg : ServerConfig := { cfg with declineProbation := some 600 }

/-- 192.0.2.10 offered to the client of `exDecline` (the address is the
client's, `ServerDb.holds`). -/
private def dbHeld : ServerDb :=
  { db0 with offered := fun a => if a = 0xC000020A then some (cfg.key exDecline iface) else none }

private def dbDeclined100 : ServerDb :=
  { dbHeld with
    unavailable := fun a => a = 0xC000020A
    declinedAt := fun a => if a = 0xC000020A then some 100 else none }

/-- While `ServerStep` preserves `unavailable`, `ServerRunOk` allows clearing a
declined address after `declineProbation` elapses (`d5_pos`) and rejects
clearing it early (`699 < 100 + 600`) or when `declineProbation = none`. -/
theorem unavailable_monotone :
    ServerRunOk self probCfg
      [ { now := 100, db := dbHeld, ev := .recv iface exDecline none, db' := dbDeclined100 },
        { now := 700, db := dbDeclined100, ev := .tick, db' := db0 } ] ∧
    ¬ ServerRunOk self probCfg
      [ { now := 100, db := dbHeld, ev := .recv iface exDecline none, db' := dbDeclined100 },
        { now := 699, db := dbDeclined100, ev := .tick, db' := db0 } ] ∧
    ¬ ServerRunOk self cfg
      [ { now := 100, db := dbHeld, ev := .recv iface exDecline none, db' := dbDeclined100 },
        { now := 10000, db := dbDeclined100, ev := .tick, db' := db0 } ] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi; have : i = 0 := by simp at hi; omega
      subst this; rfl
    · intro i hi; have : i = 0 := by simp at hi; omega
      subst this; change 100 ≤ 700; omega
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨?_, fun _ hx => by cases hx⟩
        unfold ServerStep
        rw [show exDecline.op = .bootRequest from rfl,
            show exDecline.msgType = some .decline by decide +kernel]
        refine ⟨rfl, ?_⟩
        rw [show exDecline.serverId = some 0xC0000201 by decide +kernel]
        have hrip : exDecline.requestedIp = some 0xC000020A := by decide +kernel
        refine ⟨fun _ => ⟨fun _ => ?_, fun hn =>
          absurd ⟨0xC000020A, hrip, Or.inr (by simp [dbHeld, probCfg]; rfl)⟩ hn⟩, fun h => absurd rfl h⟩
        refine ⟨fun a => ?_, fun a => ?_, by simp [db0, dbHeld, dbDeclined100], fun _ _ => rfl⟩
        · simp [dbDeclined100, dbHeld, db0, hrip, eq_comm]
        · simp [dbDeclined100, dbHeld, db0, hrip, eq_comm]
      · refine ⟨fun k b hb => by simp [ServerDb.active, dbDeclined100, dbHeld, db0] at hb,
          fun _ _ => Or.inl rfl, fun _ h => False.elim h, ?_, fun _ h => False.elim h,
          fun _ _ => rfl, fun _ => Or.inr rfl⟩
        intro a ha _
        simp only [dbDeclined100] at ha
        subst ha
        exact ⟨600, 100, rfl, by simp [dbDeclined100], by decide⟩
  · intro h
    have htick : ServerTickStep probCfg 699 dbDeclined100 db0 :=
      h.2.2 { now := 699, db := dbDeclined100, ev := .tick, db' := db0 } (by simp)
    obtain ⟨d, t0, hd, ht0, hle⟩ :=
      htick.2.2.2.1 0xC000020A (by simp [dbDeclined100]) (by simp [db0])
    simp only [probCfg, Option.some.injEq] at hd
    simp only [dbDeclined100, ↓reduceIte, Option.some.injEq] at ht0
    omega
  · intro h
    have htick : ServerTickStep cfg 10000 dbDeclined100 db0 :=
      h.2.2 { now := 10000, db := dbDeclined100, ev := .tick, db' := db0 } (by simp)
    obtain ⟨d, t0, hd, _, _⟩ :=
      htick.2.2.2.1 0xC000020A (by simp [dbDeclined100]) (by simp [db0])
    simp [cfg] at hd

#print axioms expiryMust_of_expire_any
#print axioms renew_conjuncts_any
#print axioms release_step_any
#print axioms inform_step_any
#print axioms select_unrequested_none
#print axioms params_must_any
#print axioms unavailable_monotone

end AuditClaudeWitnesses
end Dhcp
