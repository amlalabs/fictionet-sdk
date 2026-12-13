import RfcFormLinkWorth.TestFinish
import RfcFormLinkCalls.Routers

/-! # `link_worth` needs the advertised MTU bounded by the device MTU

`kb` is station X of `Checks` on a device that carries 1400 octets, starting
with the link MTU 1400, without `configuredMtuBound`. Its start is well
formed, but a Router Advertisement's MTU option of 1500 is acted on
(`Nd.mustIgnore` reads only 1500 when no MTU is configured) and
`raVariables` takes it, so the link MTU becomes 1500, above the device MTU:
from then on no test solicitation can be encoded
(`Sender.WellFormedUpTo`). After the advertisement and its parameters going
up, the state is `Ready`, and `worth_fails_of` applies (`worth_fails_bound`).
So `link_worth` needs `configuredMtuBound = true ∨ maxEthernetMtu ≤
deviceMtu` (`link_worth_needs_bound`). -/

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

open Machines Link.Eth Link.Nd Link.Nd.Host Link.HostModel

namespace Link
namespace Calls
namespace TestWitness

open Logs

/-- Station X of `Checks` on a 1400-octet device, link MTU 1400. -/
def kb : Config :=
  { Checks.x with deviceMtu := 1400, vars₀ := ⟨1400, 0, 30000, 30000, 1000⟩ }

theorem kb_cfg : TestCfg kb := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The advertisement -/

/-- An MTU option of 1500. -/
def mtuOpt : RawOption := ⟨optMtu, 1, [0, 0, 0, 0, 5, 220]⟩

/-- A final advertisement (Router Lifetime 0) with the MTU option. -/
def raBodyB : Body := .ra (some 64) false false 0 none none
def raWireB : Bytes := build raIp raBodyB [mtuOpt]

theorem ra_encodesB : Encodes (Examples.advertiser 600) .none raBodyB [mtuOpt] raIp raWireB := by
  refine ⟨Examples.advertiser_wellFormed _, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, show byteAt raWireB 5 % 64 = 0 by decide +kernel,
    by decide +kernel, ?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  · intro o m
    simp only [List.mem_singleton] at m
    subst m
    exact ⟨by unfold optionSenderOk; decide, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · refine ⟨Or.inl ⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, by decide, by decide,
      Or.inl rfl, ?_, ?_, rfl⟩
    · intro r h; cases h
    · intro o m _
      simp only [List.mem_singleton] at m
      subst m
      decide

def raHeaderB : Bytes := [0x60, 0, 0, 0, 0, 24, 58, 255] ++ Examples.routerLl.toList ++ allNodes.toList
def raFrameB : Request := ⟨xMac, yMac, none, .typed etherTypeIPv6 (raHeaderB ++ raWireB)⟩
def raFB : Frame := ⟨xMac, yMac, none, .typed etherTypeIPv6 (raHeaderB ++ raWireB)⟩

theorem carriesB : CarriesNd (Model.frame raFrameB) raFB raIp raWireB := by
  refine ⟨⟨.envelope, true, Or.inl (by decide +kernel)⟩, rfl, _, rfl, ?_, by decide +kernel⟩
  refine ⟨raHeaderB, raWireB, none, by decide +kernel, by decide, by decide, by decide +kernel,
    by decide, by decide, by decide, ?_, by decide +kernel, rfl⟩
  exact .upper true

/-- The advertisement arrives at 0. -/
def eRa : Ev :=
  .nd (Model.frame raFrameB) raFB 0 raIp raWireB (.accept raBodyB [.mtu 1500]) false false

/-- The parameters it changes: link MTU 1500, hop limit 64, no default
router. -/
def pB : StackBoundary.LinkParameters := ⟨1500, 64, none⟩
def eUp : Ev := .up (.parameters pB)

/-- `Ready` but for what is owed to IP. -/
structure Pre (q : State) (ups : List Up) : Prop where
  own : q.nd.own = []
  enabled : q.nd.ipv6Disabled = false
  retransChangedAt : q.nd.retransChangedAt = 0
  deferrals : ∀ x, q.nd.deferrals x = none
  owedNs : q.nd.owedNs = []
  owedNa : q.nd.owedNa = []
  mtu : q.nd.vars.linkMtu = 1500
  owed : q.arp.owed = []
  table : q.arp.table = []
  clock : q.arp.clock = 0
  cache : ∀ a, q.nd.cache a = none
  routers : ∀ a, q.nd.routers a = none
  owedUp : q.nd.owedUp = ups
  missed : q.nd.missedDeadline = false

theorem ready_of {q : State} (h : Pre q []) : Ready kb q where
  own := h.own
  enabled := h.enabled
  retransChangedAt := h.retransChangedAt
  deferrals := h.deferrals
  owedNs := h.owedNs
  owedNa := h.owedNa
  noTest := Or.inr (Or.inr (by rw [h.mtu]; show 1400 < 1500; decide))
  owed := h.owed
  table := h.table
  clock := h.clock
  cache a en hen := by rw [h.cache] at hen; cases hen
  routers := h.routers
  owedUp := h.owedUp
  missed := h.missed

/-- What accepting the advertisement in the starting state leaves. -/
structure AfterRa (n' : NdState) : Prop where
  own : n'.own = []
  enabled : n'.ipv6Disabled = false
  retransChangedAt : n'.retransChangedAt = 0
  deferrals : ∀ x, n'.deferrals x = none
  owedNs : n'.owedNs = []
  owedNa : n'.owedNa = []
  mtu : n'.vars.linkMtu = 1500
  cache : ∀ a, n'.cache a = none
  routers : ∀ a, n'.routers a = none
  owedUp : n'.owedUp = [.parameters pB]
  missed : n'.missedDeadline = false

theorem accepts_ra {n' : NdState}
    (h : Accepts kb (State.initial kb).nd 0 raIp raWireB raBodyB [.mtu 1500] n' false) :
    AfterRa n' := by
  simp only [Accepts, raBodyB, NdState.WithObservation, NdState.observe] at h
  obtain ⟨sample, vars', -, hv, -, h⟩ := h
  rcases h with ⟨-, hpos, -, -⟩ | ⟨-, -, rfl⟩
  · exact absurd hpos (by decide)
  · subst hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [NdState.setObservedEntry, NdState.setEntry, State.initial, raVariables,
        raBaseReachableTime, advertisedTime, mtus, kb, Checks.x, raLearn, slla,
        routerUpdate, Variables.parameters, pB, raIp, minLinkMtu, maxEthernetMtu, NdState.tell]

theorem ex_accepts_ra :
    ∃ n', Accepts kb (State.initial kb).nd 0 raIp raWireB raBodyB [.mtu 1500] n' false := by
  simp only [Accepts, raBodyB, NdState.WithObservation, NdState.observe]
  refine ⟨_, 30000, _, ?_, rfl, ?_, Or.inr ⟨?_, fun a => by simp [State.initial, routerUpdate], rfl⟩⟩
  · exact And.intro (by decide) (by decide)
  · intro h; cases h
  · exact fun h => absurd h.2.1 (by decide)

theorem ra_pre {q' : State} (h : Step kb (State.initial kb) eRa q') : Pre q' [.parameters pB] := by
  obtain ⟨-, -, -, -, -, m, hm, n', hacc, -, hq'⟩ := h
  have hm0 : m = false := missed_false hm rfl (Checks.initial_not_overdue kb 0)
  subst hm0
  have ha := accepts_ra hacc
  simp only at hq'
  subst hq'
  exact ⟨ha.own, ha.enabled, ha.retransChangedAt, ha.deferrals, ha.owedNs, ha.owedNa, ha.mtu, rfl,
    rfl, rfl, ha.cache, ha.routers, ha.owedUp, by simp [ha.missed]⟩

theorem up_pre {q q' : State} {u : Up} (hq : Pre q [u]) (h : Step kb q (.up u) q') : Pre q' [] := by
  obtain ⟨pre, post, hpp, rfl⟩ := h
  rw [hq.owedUp] at hpp
  have hnil : pre ++ post = [] := by
    rcases pre with _ | ⟨x, pre⟩
    · simp at hpp; simp [hpp]
    · simp at hpp
  exact ⟨hq.own, hq.enabled, hq.retransChangedAt, hq.deferrals, hq.owedNs, hq.owedNa, hq.mtu,
    hq.owed, hq.table, hq.clock, hq.cache, hq.routers, hnil, hq.missed⟩

theorem rx_wellFormedB : ((State.initial kb).nd.rx kb 0).WellFormed := by
  refine ⟨fun a h => ?_, fun a h => ?_⟩ <;>
    simp [NdState.rx, NdState.assigned, NdState.tentative, NdState.test, State.initial] at h

theorem usedB : (usedOptions ⟨raBodyB, [mtuOpt].map interpret⟩).filter
    (fun o => !unusableOnEthernet o && !mustIgnore ((State.initial kb).nd.rx kb 0) o)
    = [.mtu 1500] := by decide +kernel

theorem ex_ra : ∃ q', Step kb (State.initial kb) eRa q' := by
  obtain ⟨n', hacc⟩ := ex_accepts_ra
  have ha := accepts_ra hacc
  have hrec : kb.station.recog.Recognizes xMac := Or.inr (Or.inl rfl)
  refine ⟨_, Nat.le_refl _, rfl, carriesB, hrec, ?_, false,
    missedAt_false rfl (Checks.initial_not_overdue kb 0), n', hacc, ?_, rfl⟩
  · split
    · simp only [kb, Checks.x, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact usedB ▸ ra_encodesB.receives rx_wellFormedB trivial
    · rename_i hcond
      exact absurd ⟨rfl, Or.inl rfl, by decide, by decide⟩ hcond
  · rw [ha.enabled]; rfl

theorem ex_up {q : State} {u : Up} (hq : Pre q [u]) : ∃ q', Step kb q (.up u) q' :=
  ⟨_, [], [], hq.owedUp, rfl⟩

/-- **`Rfc.Worth` fails for `kb`.** -/
theorem worth_fails_bound : ¬ (rfc kb).Worth := by
  refine worth_fails_of kb_cfg (l₀ := [eRa, eUp]) ?_ ?_
  · intro q h
    obtain ⟨q1, h1, s2⟩ := runs_last (xs := [eRa]) h
    obtain ⟨q0, h0, s1⟩ := runs_last (xs := []) h1
    have := runs_nil h0
    subst this
    exact ready_of (up_pre (ra_pre s1) s2)
  · obtain ⟨q1, s1⟩ := ex_ra
    obtain ⟨q2, s2⟩ := ex_up (ra_pre s1)
    exact ⟨q2, .snoc (.snoc (log := []) (.nil (init := fun q => q = State.initial kb) rfl) s1) s2⟩

/-- So `link_worth` needs its third premise: without it the statement is
false for `kb`, which meets the other three. -/
theorem link_worth_needs_bound :
    ¬ ∀ c : Config, (1 ≤ c.timerSlack ∨ 1 ≤ c.vars₀.retransTimer) →
      (c.bareIp = true → c.transmits = 0) →
      (minLinkMtu ≤ c.deviceMtu → minLinkMtu ≤ c.vars₀.linkMtu ∧ c.vars₀.linkMtu ≤ c.deviceMtu) →
      (rfc c).Worth :=
  fun h => worth_fails_bound (h kb (Or.inl (show 1 ≤ 1000 by decide))
    (fun hb => absurd (show false = true from hb) (by decide))
    (fun _ => ⟨show 1280 ≤ 1400 by decide, Nat.le_refl _⟩))

end TestWitness
end Calls
end Link
