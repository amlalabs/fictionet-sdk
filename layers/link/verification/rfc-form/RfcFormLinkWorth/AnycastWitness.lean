import RfcFormLinkWorth.Admissible
import RfcFormLinkCalls.Routers

/-! # `link_worth` needs a well-formed link MTU with no address test too

`ka` is station X of `Checks` with `DupAddrDetectTransmits = 0` and a
starting link MTU of 0 (device MTU 1500). It tests no address, yet it owes
frames it cannot make: an advertisement for an anycast address is due
`MAX_ANYCAST_DELAY_TIME` after its solicitation, and no advertisement can be
encoded (`Sender.WellFormedUpTo`: `minLinkMtu ≤ linkMtu`).

The witness: IP installs the anycast address `xLl` at 0 with a valid
lifetime of one second and takes its report; Y solicits `xLl` at 0
(advertisement `s1` owed, due by 1000). The layer below answers "later" at
1000.

* With the deferral, the log can be finished from 1001: the advertisement is
  moved to 1001, where the address's valid lifetime has ended; `age 1001`
  takes the address off the interface, which drops the advertisement
  (`filterAssignedNa`), and the report goes up (`AnycastLog.lean`).
* Without it, the advertisement at 1000 is no step, nothing untimed drops
  it, and the first timed event from 1001 on finds it overdue (`step_inv`). -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace AnycastWitness

open Logs

/-- Station X of `Checks`, testing no address, starting with a link MTU
of 0. -/
def ka : Config :=
  { Checks.x with transmits := 0, vars₀ := ⟨0, 0, 30000, 30000, 1000⟩ }

/-- X's anycast address `xLl`, assigned, valid until 1000. -/
def oa : OwnAddress := ⟨xLl, true, .assigned false, some 1000, none⟩

/-- Y's unicast solicitation of `xLl`. -/
def nsIp1 : IpFields := ⟨yLl, xLl, 255, [], 0, none⟩
def ns1 : Bytes := build nsIp1 (.ns xLl) [yLinkOpt]

/-- The advertisement owed. -/
def s1 : Solicited := ⟨0, nsIp1, ns1, xLl, none⟩

/-- `s1` owed for the anycast address `xLl`, Y's entry resolved, IPv6 on, no
deferral, and a link MTU no frame can be encoded with. -/
structure Stuck (q : State) : Prop where
  owed : s1 ∈ q.nd.owedNa
  own : q.nd.own = [oa]
  cache : q.nd.cache yLl = some ⟨.stale, some yMac, false⟩
  enabled : q.nd.ipv6Disabled = false
  deferrals : ∀ x, q.nd.deferrals x = none
  owedNs : q.nd.owedNs = []
  mtu : q.nd.vars.linkMtu < minLinkMtu

/-- Stuck, `s1` is overdue at every time from 1001 on. -/
theorem stuck_overdue {q : State} (h : Stuck q) {T : Nat} (hT : 1001 ≤ T) : q.nd.Overdue ka T := by
  refine ⟨h.enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s1, h.owed, ?_, ?_, ?_, ?_⟩)))⟩
  · rw [h.own]; decide
  · right; rw [show s1.ip.src = yLl from rfl, h.cache]; rfl
  · show 0 + 1000 < T; omega
  · rintro ⟨s, hs', -⟩; rw [h.deferrals] at hs'; cases hs'

/-- Missed, or stuck. -/
def Inv (q : State) : Prop := q.nd.missedDeadline = true ∨ Stuck q

theorem pre_of {q : State} (hi : Inv q) {T : Nat} (hT : 1001 ≤ T) :
    q.nd.missedDeadline = true ∨ q.nd.Overdue ka T :=
  hi.imp_right fun h => stuck_overdue h hT

/-- Every admissible step keeps `Inv`. -/
theorem step_inv {q q' : State} {e : Ev} (hi : Inv q) (ha : Admissible ka e)
    (hs : Step ka q e q') : Inv q' := by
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
    · right; exact ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7⟩
  | tick t =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | arpResolutionFailed nh =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hs
    exact hi.imp id fun hst => ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7⟩
  | na t s reply opts ip icmp r w =>
    obtain ⟨-, -, -, pre, post, m, howed, hm, -, henc, -, -, -, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · have h1 : minLinkMtu ≤ q.nd.vars.linkMtu := henc.1.1.1
      exact absurd h1 (Nat.not_le.mpr hst.mtu)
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
    obtain ⟨-, -, -, hmem, -, -, -, m, hm, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · rw [hst.owedNs] at hmem
      cases hmem
  | nsUnsendable t target act =>
    obtain ⟨-, -, hmem, -, m, hm, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · rw [hst.owedNs] at hmem
      cases hmem
  | nsEnds t target =>
    obtain ⟨-, -, ⟨act, hmem⟩, -, -, -, m, hm, en, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := hs <;>
    · rcases hi with hmd | hst
      · exact Or.inl (latched hm (Or.inl hmd))
      · rw [hst.owedNs] at hmem
        cases hmem
  | dadNs t a opts ip icmp r w =>
    obtain ⟨-, -, -, d, hd, -, -, -, -, -, -, m, hm, rfl⟩ := hs
    rcases hi with hmd | hst
    · exact Or.inl (latched hm (Or.inl hmd))
    · exfalso
      unfold NdState.test at hd
      simp [hst.own, oa] at hd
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
  | nud t a ev router =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, m, hm, -, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | resolve t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, -, -, -, -, -, -, -, m, hm, hq⟩ := hs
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
    exact hi.imp id fun hst => ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7⟩
  | collectRouter t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, m, hm, n', hrc, rfl⟩ := hs
    obtain ⟨o, r, rfl⟩ := hrc.eq
    exact Or.inl (latched hm (pre_of hi htime))
  | routerExpires t a =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, d, -, -, m, hm, n', hrc, rfl⟩ := hs
    obtain ⟨o, r, rfl⟩ := hrc.eq
    exact Or.inl (latched hm (pre_of hi htime))
  | age t own' reports =>
    simp [rfc, Rfc.ofSteps] at htime
    obtain ⟨-, -, m, hm, rfl⟩ := hs
    exact Or.inl (latched hm (pre_of hi htime))
  | up u _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hs
    exact hi.imp id fun hst => ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7⟩
  | _ =>
    exfalso
    simp [rfc, Rfc.ofSteps, Rfc.Own] at hown

/-- A stuck state is not finished. -/
theorem inv_not_done {q : State} (hi : Inv q) : ¬ Done ka q := by
  rintro ⟨-, -, hmd, hon⟩
  rcases hi with h | h
  · rw [h] at hmd; cases hmd
  · have hna := (hon h.enabled).1
    have := h.owed
    rw [hna] at this
    cases this

end AnycastWitness
end Calls
end Link
