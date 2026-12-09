import RfcFormLinkCalls

/-! # `link_worth` as typed fails: a test solicitation the host cannot send

`Rfc.Worth` has the log without the deferral make, at the deferral's time,
the outputs that waited on it. That needs the output to be one the host can
make. `link_worth`'s statement ranges over every `Config` with a timer slack
or a RetransTimer of at least one, and some of those can send no Duplicate
Address Detection solicitation at all:

* a bare IP medium (`bareIp = true`) with `DupAddrDetectTransmits = 1`:
  `Step`'s `dadNs` needs `bareIp = false`;
* a starting link MTU (`vars₀.linkMtu`) below 1280, or above the device MTU
  (`deviceMtu`, here 1500), the interface still enabled:
  `EncodesInEthernetUpTo` needs the sender well formed
  (`Sender.WellFormedUpTo`: `minLinkMtu ≤ linkMtu ∧ linkMtu ≤ maxMtu`).

The witness, for either (`k bare mtu`): IP installs `xLl` at 0 with a valid
lifetime of one second. The address is tentative; its first solicitation is
due by 1000 (`started + timerSlack`). The layer below answers "later" at
1000.

* With the deferral, the log can be finished from 1001: the solicitation is
  moved to 1001 (`NdState.Moved`), where the address's valid lifetime has
  ended; `age 1001` takes the address off the interface and its report goes
  up (`with_deferral_finishes`).
* Without it, the only output that waits on the deferral is the test's
  solicitation at 1000, which is no step; nothing untimed takes the address
  off; and the first timed event from 1001 on finds the solicitation overdue,
  which latches `missedDeadline` (`not_recoverable`).

`linkLayerConfig` is neither: it sets `transmits := if bareIp then 0 else 1`,
`vars₀.linkMtu := deviceMtu` and `supportsLifetimes := false`. -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace TestWitness

/-- Station X of `Checks` (one test solicitation, timer slack 1000), on a
bare IP medium when `bare`, starting with the link MTU `mtu`. -/
def k (bare : Bool) (mtu : Nat) : Config :=
  { Checks.x with bareIp := bare, vars₀ := ⟨mtu, 0, 30000, 30000, 1000⟩ }

/-- `link_worth`'s premise holds: timer slack 1000 (and RetransTimer 1000). -/
theorem k_premise (bare : Bool) (mtu : Nat) :
    1 ≤ (k bare mtu).timerSlack ∨ 1 ≤ (k bare mtu).vars₀.retransTimer :=
  Or.inl (show 1 ≤ 1000 by decide)

/-- The configurations that can send no test solicitation. -/
def NoTest (bare : Bool) (mtu : Nat) : Prop :=
  bare = true ∨ mtu < minLinkMtu ∨ maxEthernetMtu < mtu

/-- `xLl`, tentative, no solicitation sent, valid until 1000. -/
def ox : OwnAddress := ⟨xLl, false, .tentative ⟨0, 0⟩, some 1000, none⟩

variable {bare : Bool} {mtu : Nat}

/-! ## Without the deferral: stuck -/

/-- `xLl` under test with its first solicitation not sent, due since 0;
nothing else owed a frame; no deferral. -/
structure Stuck (bare : Bool) (mtu : Nat) (q : State) : Prop where
  own : q.nd.own = [ox]
  enabled : q.nd.ipv6Disabled = false
  started : q.nd.started xLl = 0
  dadTimes : q.nd.dadTimes xLl = []
  dadRefused : q.nd.dadRefused xLl = none
  retransChangedAt : q.nd.retransChangedAt = 0
  deferrals : ∀ x, q.nd.deferrals x = none
  owedNs : q.nd.owedNs = []
  owedNa : q.nd.owedNa = []
  vars : q.nd.vars = (k bare mtu).vars₀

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
theorem stuck_overdue {q : State} (h : Stuck bare mtu q) {T : Nat} (hT : 1001 ≤ T) :
    q.nd.Overdue (k bare mtu) T := by
  refine ⟨h.enabled, Or.inl ⟨xLl, ⟨0, 0⟩, test_of h.own, Or.inl ⟨Nat.zero_lt_one, ?_, ?_⟩⟩⟩
  · simp only [h.dadTimes, h.started, h.retransChangedAt, NdState.dadRetryAt, h.dadRefused,
      List.getLast?_nil]
    show max (max 0 0) 0 + 1000 < T
    simp; omega
  · rintro ⟨s, hs, -⟩; rw [h.deferrals] at hs; cases hs

/-- No test solicitation is a step. -/
theorem no_test (hbad : NoTest bare mtu) {q q' : State} (hv : q.nd.vars = (k bare mtu).vars₀)
    {t : Nat} {a : Ip6} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request}
    {w : Bytes} (hs : Step (k bare mtu) q (.dadNs t a opts ip icmp r w) q') : False := by
  obtain ⟨-, hb, -, d, -, -, -, -, -, -, henc, -⟩ := hs
  rcases hbad with rfl | hlt | hgt
  · exact absurd (show true = false from hb) (by decide)
  · have h1 : minLinkMtu ≤ q.nd.vars.linkMtu := henc.1.1.1
    rw [hv] at h1
    exact absurd (show minLinkMtu ≤ mtu from h1) (Nat.not_le.mpr hlt)
  · have h1 : q.nd.vars.linkMtu ≤ maxEthernetMtu := henc.1.1.2.1
    rw [hv] at h1
    exact absurd (show mtu ≤ maxEthernetMtu from h1) (Nat.not_le.mpr hgt)

/-- What `Rfc.Worth` lets `es` hold for the deferral at 1000, and what an own
extension from 1001 holds. -/
def Admissible (bare : Bool) (mtu : Nat) (e : Ev) : Prop :=
  (rfc (k bare mtu)).Own e ∧ ((rfc (k bare mtu)).time e = none ∨
    (∃ T, (rfc (k bare mtu)).time e = some T ∧ 1001 ≤ T) ∨
    ((rfc (k bare mtu)).time e = some 1000 ∧ (rfc (k bare mtu)).Waits (.deferred 1000) e))

/-- Missed, or stuck. -/
def Inv (bare : Bool) (mtu : Nat) (q : State) : Prop :=
  q.nd.missedDeadline = true ∨ Stuck bare mtu q

theorem latched {c : Config} {n : NdState} {t : Nat} {m : Bool} (hm : missedAt c n t m)
    (h : n.missedDeadline = true ∨ n.Overdue c t) : m = true := hm.mpr h

theorem pre_of {q : State} (hi : Inv bare mtu q) {T : Nat} (hT : 1001 ≤ T) :
    q.nd.missedDeadline = true ∨ q.nd.Overdue (k bare mtu) T :=
  hi.imp_right fun h => stuck_overdue h hT

/-- Every admissible step keeps `Inv`. -/
theorem step_inv (hbad : NoTest bare mtu) {q q' : State} {e : Ev} (hi : Inv bare mtu q)
    (ha : Admissible bare mtu e) (hs : Step (k bare mtu) q e q') : Inv bare mtu q' := by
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
    exact Or.inl (latched hm (pre_of hi htime))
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
    exact Or.inl (latched hm (pre_of hi htime))
  | expireUnresolvedAnycastNa t s =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, pre, post, m, -, hm, -, -, -, -, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | retargetNa s mac =>
    obtain ⟨hk, -⟩ := hs
    exact absurd (show false = true from hk) (by decide)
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
  | dadNs t a opts ip icmp r w =>
    rcases hi with hmd | hst
    · obtain ⟨-, -, -, d, hd, -, -, -, -, -, -, m, hm, rfl⟩ := hs
      exact Or.inl (latched hm (Or.inl hmd))
    · exact (no_test hbad hst.vars hs).elim
  | dadEnd t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, d, -, -, n', m, -, hm, rfl⟩ := hs
    left
    show (n'.missedDeadline || m) = true
    rw [latched hm (pre_of hi htime)]
    simp
  | rs t opts ip icmp r w =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, -, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | nud t a ev =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | resolve t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, -, -, -, -, m, hm, hq⟩ := hs
    simp only at hq
    subst hq
    exact Or.inl (latched hm (pre_of hi htime))
  | collect t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, en, m, -, -, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | evict t claim a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, m, hm, hrem⟩ := hs
    have hmt := latched hm (pre_of hi htime)
    left
    cases claim with
    | peer _ =>
      obtain ⟨en, -, -, -, -, rfl⟩ := hrem
      exact hmt
    | send _ =>
      rcases hrem with ⟨en, -, -, -, -, rfl⟩ | ⟨en, -, -, -, hq⟩
      · exact hmt
      · simp only at hq; subst hq; exact hmt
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
    obtain ⟨-, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | routerExpires t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, d, -, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | age t own' reports =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | up u =>
    obtain ⟨pre, post, -, rfl⟩ := hs
    exact hi.imp id fun hst =>
      ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9, hst.10⟩
  | _ =>
    exfalso
    simp [rfc, Rfc.ofSteps, Rfc.Own] at hown

/-- A stuck state is not finished. -/
theorem inv_not_done {q : State} (hi : Inv bare mtu q) : ¬ Done (k bare mtu) q := by
  rintro ⟨-, -, hmd, hon⟩
  rcases hi with h | h
  · rw [h] at hmd; cases hmd
  · exact (hon h.enabled).2.2.1 ox (by rw [h.own]; simp) ⟨0, 0⟩ rfl

end TestWitness
end Calls
end Link
