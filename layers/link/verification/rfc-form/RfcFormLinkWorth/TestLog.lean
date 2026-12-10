import RfcFormLinkWorth.TestFinish

/-! # `link_worth` fails for a config that starts unable to send a test solicitation

`k bare mtu` is station X of `Checks` on a bare IP medium when `bare`,
starting with the link MTU `mtu` (device MTU 1500). When it is on bare IP,
or `mtu` is below 1280 or above 1500, the starting state is `Ready` and
`worth_fails_of` applies to the empty log: `worth_fails_bare`,
`worth_fails_mtu`, `worth_fails_over`. They refute `link_worth` as first
typed, with `bareIp = false` added, and with the test premise of
`RULING_LINK_WORTH_RESTATE`. -/

set_option autoImplicit false

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace TestWitness

/-- Station X of `Checks` (one test solicitation, timer slack 1000), on a
bare IP medium when `bare`, starting with the link MTU `mtu`. -/
def k (bare : Bool) (mtu : Nat) : Config :=
  { Checks.x with bareIp := bare, vars₀ := ⟨mtu, 0, 30000, 30000, 1000⟩ }

theorem k_cfg (bare : Bool) (mtu : Nat) : TestCfg (k bare mtu) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `link_worth`'s premise holds: timer slack 1000 (and RetransTimer 1000). -/
theorem k_premise (bare : Bool) (mtu : Nat) :
    1 ≤ (k bare mtu).timerSlack ∨ 1 ≤ (k bare mtu).vars₀.retransTimer :=
  Or.inl (show 1 ≤ 1000 by decide)

variable {bare : Bool} {mtu : Nat}

theorem ready_initial (hbad : bare = true ∨ mtu < minLinkMtu ∨ maxEthernetMtu < mtu) :
    Ready (k bare mtu) (State.initial (k bare mtu)) where
  own := rfl
  enabled := rfl
  retransChangedAt := rfl
  deferrals _ := rfl
  owedNs := rfl
  owedNa := rfl
  noTest := hbad
  owed := rfl
  table := rfl
  clock := rfl
  cache a en h := by cases h
  routers _ := rfl
  owedUp := rfl
  missed := rfl

/-- **`link_worth` is false as typed.** For a config `k bare mtu` that can
send no test solicitation, the deferral at 1000 after the install lets the
log be finished from 1001, but no `es` the law allows does. -/
theorem worth_fails (hbad : bare = true ∨ mtu < minLinkMtu ∨ maxEthernetMtu < mtu) :
    ¬ (rfc (k bare mtu)).Worth :=
  worth_fails_of (k_cfg bare mtu) (l₀ := [])
    (fun q h => by have := Logs.runs_nil h; subst this; exact ready_initial hbad)
    ⟨_, .nil rfl⟩

/-- On a bare IP medium with one test solicitation. -/
theorem worth_fails_bare : ¬ (rfc (k true 1500)).Worth := worth_fails (Or.inl rfl)

/-- On Ethernet, starting with a link MTU of 0. -/
theorem worth_fails_mtu : ¬ (rfc (k false 0)).Worth := worth_fails (Or.inr (Or.inl (by decide)))

/-- On Ethernet, starting with a link MTU of 1501 on a device that carries
1500. -/
theorem worth_fails_over : ¬ (rfc (k false 1501)).Worth := worth_fails (Or.inr (Or.inr (by decide)))

/-- So `link_worth`'s statement, with its premise met, is false. -/
theorem link_worth_statement_false :
    ¬ ∀ c : Config, (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) → (rfc c).Worth :=
  fun h => worth_fails_bare (h (k true 1500) (k_premise true 1500))

/-- Nor does requiring Ethernet repair it. -/
theorem link_worth_statement_false_on_ethernet :
    ¬ ∀ c : Config, c.bareIp = false → (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) →
      (rfc c).Worth :=
  fun h => worth_fails_mtu (h (k false 0) rfl (k_premise false 0))

/-- Nor does a test that is on Ethernet with a link MTU of at least 1280
(the premise of `RULING_LINK_WORTH_RESTATE`): the link MTU may still be
above the device MTU. -/
theorem link_worth_statement_false_with_test_premise :
    ¬ ∀ c : Config, (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) →
      (c.transmits ≠ 0 → c.bareIp = false ∧ minLinkMtu ≤ c.vars₀.linkMtu) → (rfc c).Worth :=
  fun h => worth_fails_over (h (k false 1501) (k_premise false 1501)
    (fun _ => ⟨rfl, show 1280 ≤ 1501 by decide⟩))

end TestWitness
end Calls
end Link
