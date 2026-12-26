import RfcFormLinkWorth.Admissible
import RfcFormLinkCalls.Routers

/-! # `link_worth` as typed fails: a test solicitation the host cannot send

`Rfc.Worth` has the log without the deferral make, at the deferral's time,
the outputs that waited on it. That needs the output to be one the host can
make. A host can send no Duplicate Address Detection solicitation (`NoTest`)

* on a bare IP medium (`bareIp = true`): `Step`'s `dadNs` needs
  `bareIp = false`;
* while its link MTU (`vars.linkMtu`) is below 1280 or above the device MTU
  (`deviceMtu`): `EncodesInEthernetUpTo` needs the sender well formed
  (`Sender.WellFormedUpTo`: `minLinkMtu ≤ linkMtu ∧ linkMtu ≤ maxMtu`).

The witness, for a config `c` with one test solicitation and a timer slack
of 1000 (`TestCfg`): `xLl` is installed at 0 with a valid lifetime of one
second, in a state where `NoTest` holds. The address is tentative; its first
solicitation is due by 1000 (`started + timerSlack`). The layer below
answers "later" at 1000.

* With the deferral, the log can be finished from 1001: the solicitation is
  moved to 1001 (`NdState.Moved`), where the address's valid lifetime has
  ended; `age 1001` takes the address off the interface and its report goes
  up (`with_deferral_finishes`, in `TestFinish.lean`).
* Without it, the only output that waits on the deferral is the test's
  solicitation at 1000, which is no step; nothing untimed takes the address
  off; and the first timed event from 1001 on finds the solicitation overdue,
  which latches `missedDeadline` (`step_inv` here, `not_recoverable`).

`linkLayerConfig` is none of these: it sets `transmits := if bareIp then 0
else 1`, `vars₀.linkMtu := deviceMtu`, `configuredMtuBound := true` and
`supportsLifetimes := false`. -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace TestWitness

open Logs

/-- What the witness reads of the config: one test solicitation, timer slack
1000, address lifetimes, no bound on addresses or reports, solicited
advertisements to unknown neighbours allowed. -/
structure TestCfg (c : Config) : Prop where
  transmits : c.transmits = 1
  slack : c.timerSlack = 1000
  unknownNs : c.answerOnlyKnownNs = false
  owedUp : c.maxOwedUp = none
  lifetimes : c.supportsLifetimes = true
  room6 : c.maxAddrs6 = none

/-- The host can send no test solicitation with the variables `v`. -/
def NoTest (c : Config) (v : Variables) : Prop :=
  c.bareIp = true ∨ v.linkMtu < minLinkMtu ∨ c.deviceMtu < v.linkMtu

/-- `xLl`, tentative, no solicitation sent, valid until 1000. -/
def ox : OwnAddress := ⟨xLl, false, .tentative ⟨0, 0⟩, some 1000, none⟩

variable {c : Config}

/-! ## Without the deferral: stuck -/

/-- `xLl` under test with its first solicitation not sent, due since 0;
nothing else owed a frame; no deferral; no test solicitation can go. -/
structure Stuck (c : Config) (q : State) : Prop where
  own : q.nd.own = [ox]
  enabled : q.nd.ipv6Disabled = false
  started : q.nd.started xLl = 0
  dadTimes : q.nd.dadTimes xLl = []
  dadRefused : q.nd.dadRefused xLl = none
  retransChangedAt : q.nd.retransChangedAt = 0
  deferrals : ∀ x, q.nd.deferrals x = none
  owedNs : q.nd.owedNs = []
  owedNa : q.nd.owedNa = []
  noTest : NoTest c q.nd.vars

theorem test_of {n : NdState} (hown : n.own = [ox]) : n.test xLl = some ⟨0, 0⟩ := by
  unfold NdState.test; simp [hown, ox]

theorem test_only {n : NdState} (hown : n.own = [ox]) {a : Ip6} {d : Dad}
    (h : n.test a = some d) : a = xLl ∧ d = ⟨0, 0⟩ := by
  unfold NdState.test at h
  rw [hown] at h
  by_cases ha : xLl = a
  · subst ha; simp [ox] at h; subst h; exact ⟨rfl, rfl⟩
  · simp [ox, ha] at h

/-- Stuck, the solicitation is overdue at every time from 1001 on. -/
theorem stuck_overdue (hc : TestCfg c) {q : State} (h : Stuck c q) {T : Nat} (hT : 1001 ≤ T) :
    q.nd.Overdue c T := by
  refine ⟨h.enabled, Or.inl ⟨xLl, ⟨0, 0⟩, test_of h.own, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
  · rw [hc.transmits]; exact Nat.zero_lt_one
  · simp only [h.dadTimes, h.started, h.retransChangedAt, NdState.dadRetryAt, h.dadRefused,
      List.getLast?_nil, hc.slack]
    show max (max 0 0) 0 + 1000 < T
    simp; omega
  · rintro ⟨s, hs, -⟩; rw [h.deferrals] at hs; cases hs

/-- No test solicitation is a step. -/
theorem no_test {q q' : State} (hbad : NoTest c q.nd.vars)
    {t : Nat} {a : Ip6} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request}
    {w : Bytes} (hs : Step c q (.dadNs t a opts ip icmp r w) q') : False := by
  obtain ⟨-, hb, -, d, -, -, -, -, -, -, henc, -⟩ := hs
  rcases hbad with hbare | hlt | hgt
  · rw [hbare] at hb; cases hb
  · have h1 : minLinkMtu ≤ q.nd.vars.linkMtu := henc.1.1.1
    exact absurd h1 (Nat.not_le.mpr hlt)
  · have h1 : q.nd.vars.linkMtu ≤ c.deviceMtu := henc.1.1.2.1
    exact absurd h1 (Nat.not_le.mpr hgt)

/-- Missed, or stuck. -/
def Inv (c : Config) (q : State) : Prop :=
  q.nd.missedDeadline = true ∨ Stuck c q

theorem pre_of (hc : TestCfg c) {q : State} (hi : Inv c q) {T : Nat} (hT : 1001 ≤ T) :
    q.nd.missedDeadline = true ∨ q.nd.Overdue c T :=
  hi.imp_right fun h => stuck_overdue hc h hT

/-- Every admissible step keeps `Inv`. -/
theorem step_inv (hc : TestCfg c) {q q' : State} {e : Ev} (hi : Inv c q)
    (ha : Admissible c e) (hs : Step c q e q') : Inv c q' := by
  obtain ⟨hown, htime⟩ := ha
  cases e with
  | station se =>
    obtain ⟨arp', m, -, hm, rfl, -, -⟩ := hs
    rcases hi with hmd | hst
    · left
      show m = true
      cases se <;> first
        | exact hm.mpr (Or.inl hmd)
        | exact hm ▸ hmd
    · right; exact ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9, hst.10⟩
  | tick t =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | arpResolutionFailed nh =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hs
    exact hi.imp id fun hst =>
      ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9, hst.10⟩
  | na t s reply opts ip icmp r w =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, pre, post, m, howed, hm, -, -, -, -, -, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · rw [hst.owedNa] at howed
      simp at howed
  | dropUnresolvedNa t s =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, pre, post, m, -, hm, -, -, -, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | expireUnresolvedAnycastNa t s =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, pre, post, m, -, hm, -, -, -, -, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | retargetNa s mac =>
    obtain ⟨hk, -⟩ := hs
    rw [hc.unknownNs] at hk
    cases hk
  | ns t target act opts ip icmp r w =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, hmem, -, -, -, m, hm, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · rw [hst.owedNs] at hmem
      cases hmem
  | nsUnsendable t target act =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, hmem, -, m, hm, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · rw [hst.owedNs] at hmem
      cases hmem
  | nsEnds t target =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, ⟨act, hmem⟩, -, -, -, m, hm, en, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := hs <;>
    · rcases hi with hmd | hst
      · exact Or.inl (latched hm (Or.inl hmd))
      · rw [hst.owedNs] at hmem
        cases hmem
  | dadNs t a opts ip icmp r w =>
    rcases hi with hmd | hst
    · obtain ⟨-, -, -, d, hd, -, -, -, -, -, -, m, hm, rfl⟩ := hs
      exact Or.inl (latched hm (Or.inl hmd))
    · exact (no_test hst.noTest hs).elim
  | dadEnd t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, d, -, -, n', m, -, hm, rfl⟩ := hs
    left
    show (n'.missedDeadline || m) = true
    rw [latched hm (pre_of hc hi htime)]
    simp
  | rs t opts ip icmp r w =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, -, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | nud t a ev router =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, m, hm, -, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | resolve t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, -, -, -, -, -, m, hm, hq⟩ := hs
    simp only at hq
    subst hq
    exact Or.inl (latched hm (pre_of hc hi htime))
  | collect t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, en, m, -, -, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | evict t claim a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, m, hm, hrem⟩ := hs
    have hmt := latched hm (pre_of hc hi htime)
    left
    cases claim with
    | peer _ =>
      rcases hrem with ⟨en, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact hmt
    | send _ =>
      rcases hrem with ⟨en, -, -, -, -, rfl⟩ | ⟨en, -, -, -, hq⟩ | ⟨-, -, rfl⟩
      · exact hmt
      · simp only at hq; subst hq; exact hmt
      · exact hmt
    | router _ =>
      rcases hrem with ⟨en, -, -, -, hq⟩ | ⟨en, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · simp only at hq; subst hq; exact hmt
      · exact hmt
      · exact hmt
  | collectDest d =>
    subst hs
    exact hi.imp id fun hst =>
      ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9, hst.10⟩
  | collectRouter t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, m, hm, n', hrc, rfl⟩ := hs
    obtain ⟨o, r, rfl⟩ := hrc.eq
    exact Or.inl (latched hm (pre_of hc hi htime))
  | routerExpires t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, d, -, -, m, hm, n', hrc, rfl⟩ := hs
    obtain ⟨o, r, rfl⟩ := hrc.eq
    exact Or.inl (latched hm (pre_of hc hi htime))
  | age t own' reports =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hc hi htime))
  | up u _ =>
    obtain ⟨_, _, rfl⟩ := step_up_frame hs
    exact hi.imp id fun hst =>
      ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9, hst.10⟩
  | _ =>
    exfalso
    simp [rfc, Rfc.ofSteps, Rfc.Own] at hown

/-- A stuck state is not finished. -/
theorem inv_not_done {q : State} (hi : Inv c q) : ¬ Done c q := by
  rintro ⟨-, -, hmd, hon⟩
  rcases hi with h | h
  · rw [h] at hmd; cases hmd
  · exact (hon h.enabled).2.2.1 ox (by rw [h.own]; simp) ⟨0, 0⟩ rfl

end TestWitness
end Calls
end Link
