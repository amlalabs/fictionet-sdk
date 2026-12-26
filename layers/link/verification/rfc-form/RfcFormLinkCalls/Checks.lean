import RfcFormLinkCalls.Step
import Link.Witnesses.Fixtures

open Machines Aeneas.Std

namespace Link
namespace Calls

open Link.Eth Link.Nd Link.Nd.Host

/-! ## Checks: the reading is not vacuous

The station's example of `RfcFormLinkStation.lean` (Y answering X's ARP
request) is a log of this reading: allowed, not finished while the reply is
owed, finished once it is sent. And Neighbor Discovery: station X holding
`xLl` (`LinkSatisfiable`'s host model) accepts Y's solicitation for it, which
leaves an advertisement owed (not finished); sending the advertisement
section 7.2.4 gives, in an Ethernet frame, finishes it. -/

namespace Checks

open Link.Examples

/-- Y of `RfcFormLinkStation`'s checks, with RFC 4861's default variables,
one Duplicate Address Detection solicitation, no multicast loopback. -/
def y : Config :=
  { station := Station.Checks.y
    vars₀ := ⟨1500, 0, 30000, 30000, 1000⟩
    transmits := 1
    loopback := false
    maxRtrAdvInterval := 600
    minRtrAdvInterval := 198
    timerSlack := 1000 }

/-- The run of a one-event log: the state the event leaves. -/
theorem runs_single {c : Config} {e : Ev} {q : State}
    (h : Rfc.Runs (fun q => q = State.initial c) (Step c) [e] q) :
    Step c (State.initial c) e q := by
  generalize hl : [e] = l at h
  cases h with
  | nil _ => cases hl
  | snoc r s =>
    rename_i log q₀ e'
    obtain ⟨rfl, rfl⟩ : log = [] ∧ e' = e := by
      rcases log with _ | ⟨x, xs⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hl
        exact ⟨rfl, hl.symm⟩
      · have := congrArg List.length hl
        simp at this
    generalize hl' : ([] : List Ev) = l' at r
    cases r with
    | nil h0 => subst h0; exact s
    | snoc _ _ =>
      have := congrArg List.length hl'
      simp at this

/-- The state after Y takes X's request. -/
def afterTook : State := { State.initial y with arp := Station.Checks.afterTook }

theorem initial_not_overdue (c : Config) (t : Nat) : ¬ (State.initial c).nd.Overdue c t := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩ <;>
    simp [State.initial, NdState.test] at h

theorem step_took : Step y (State.initial y) (.station Station.Checks.took) afterTook :=
  ⟨_, false, Station.Checks.step_took, by
    change missedAt y (State.initial y).nd 0 false
    simp only [missedAt, initial_not_overdue, or_false]
    simp [State.initial],
    rfl, (fun _ _ _ h => by cases h), Or.inr rfl, nofun⟩

/-- Taking X's request is allowed. -/
theorem took_allowed : (rfc y).Allowed [.station Station.Checks.took] :=
  ⟨afterTook, .snoc (log := []) (.nil rfl) step_took⟩

/-- Taking it and sending nothing does not finish the log: RFC 826 has Y
send the reply. -/
theorem took_not_finished : ¬ (rfc y).Finished [.station Station.Checks.took] := by
  rintro ⟨q, run, ⟨owed, -⟩, -⟩
  obtain ⟨arp', m, s, -, rfl, -⟩ := runs_single run
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := s
  have hst : (State.station y (State.initial y)).st = Station.Checks.yStation := rfl
  rw [hst] at owed
  simp only [State.initial, Station.State.tbl, List.map_nil,
    Station.Checks.receive_request] at owed
  simp at owed

/-- Sending the reply finishes it. -/
theorem answered_finished :
    (rfc y).Finished [.station Station.Checks.took, .station Station.Checks.answered] := by
  refine ⟨{ State.initial y with arp := ⟨Station.Checks.afterTook.table, [], [], 0, []⟩ },
    .snoc (log := [Ev.station Station.Checks.took]) (.snoc (log := []) (.nil rfl) step_took)
      ⟨_, false, ⟨_, [], rfl, Station.Checks.reply_encodes, rfl⟩, rfl,
        rfl, (fun _ _ _ h => by cases h), Or.inr rfl, nofun⟩, ?_⟩
  refine ⟨⟨rfl, ?_⟩, rfl, rfl, fun _ => ⟨rfl, rfl, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩⟩
  rotate_left
  · intro o h; simp [State.initial] at h
  · intro a en h; simp [State.initial] at h
  · intro a; rfl
  intro ea hea
  simp only [Station.Checks.afterTook, List.mem_singleton] at hea
  subst hea
  simp [State.station, y, Station.Checks.y]

/-! ### Neighbor Discovery: X answers Y's solicitation for `xLl` -/

open Link.HostModel

/-- X's MAC: its own address and broadcast, no group, not promiscuous. -/
def xRecognition : Recognition where
  station := Link.HostModel.xMac
  station_individual := by decide
  active _ := false
  active_group _ h := Bool.noConfusion h
  promiscuous := false

/-- Station X, holding `xLl` for IPv6, with the one-minute ARP timeout. -/
def x : Config :=
  { station := ⟨Link.HostModel.station, xRecognition, 60000, ⟨by simp, by simp⟩, [], maxClientData⟩
    vars₀ := ⟨1500, 0, 30000, 30000, 1000⟩
    transmits := 1
    loopback := false
    maxRtrAdvInterval := 600
    minRtrAdvInterval := 198
    timerSlack := 1000 }

/-- `xLl`, assigned, with infinite lifetimes. -/
def xOwn : OwnAddress := ⟨xLl, false, .assigned false, none, none⟩

/-- X's Neighbor Discovery state holding `xLl`. -/
def n0 : NdState := { (State.initial x).nd with own := [xOwn] }

/-- What X acts on in Y's solicitation: Y's Source Link-layer Address. -/
def nsOptions : List Option' := [interpret yLinkOpt]

/-- X after accepting it: Y's entry learned, the advertisement owed. -/
def n1 : NdState :=
  { (n0.setObservedEntry 0 nsIp.src (nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src)) false) with
    owedNa := [⟨0, nsIp, nsWire, xLl, none⟩] }

theorem rx_x : n0.rx x 0 = receiverX := by
  simp only [NdState.rx, receiverX, x]
  congr 1
  · funext a
    simp only [NdState.assigned, n0, xOwn, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    by_cases h : a = xLl
    · subst h; simp
    · have h' : xLl ≠ a := fun e => h e.symm
      simp [h, h']
  · funext a
    simp [NdState.tentative, NdState.test, n0, xOwn]

/-- X's view takes Y's solicitation as valid. -/
theorem ns_valid_x : Valid (n0.rx x 0) nsIp nsWire ⟨.ns xLl, nsOptions⟩ := rx_x ▸ ns_valid

theorem test_x : n0.test xLl = none := by simp [NdState.test, n0, xOwn]
theorem assigned_x : n0.assigned xLl = true := by simp [NdState.assigned, n0, xOwn]

/-- Accepting Y's solicitation owes the advertisement (RFC 4861 7.2.4). -/
theorem ns_owes : Accepts x n0 0 nsIp nsWire (.ns xLl) nsOptions n1 := by
  simp only [Accepts, NdState.WithObservation, NdState.observe, test_x, assigned_x, x,
    Bool.false_eq_true, false_implies, true_and, ↓reduceIte]
  rfl

/-- With the advertisement owed, X's log is not finished. -/
theorem owed_not_done (arp : Station.State) : ¬ Done x ⟨arp, x.station.st.addrs, [], n1, []⟩ := by
  rintro ⟨-, -, -, h⟩
  have hna := (h rfl).1
  simp [n1] at hna

/-- The advertisement section 7.2.4 gives: to Y, solicited, overriding,
with X's link-layer address. -/
def reply : Reply := ⟨yLl, false, true, true, xLl, some Link.HostModel.xMac⟩

/-- Its IPv6 packet, with no extension header, and its frame to Y. -/
def naHeader : Bytes := [0x60, 0, 0, 0, 0, 32, 58, 255] ++ xLl.toList ++ yLl.toList
def naPacket : Bytes := naHeader ++ naWire
def naFrame : Request :=
  ⟨Link.HostModel.yMac, Link.HostModel.xMac, none, .typed etherTypeIPv6 naPacket⟩

theorem sender_x : n1.sender x = senderX := by
  have ha : (fun a => n1.assigned a = true) = (fun a => a = xLl) := by
    funext a
    apply propext
    simp only [NdState.assigned, n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_true, beq_iff_eq]
    exact eq_comm
  have ht : (fun a => n1.tentative a = true) = (fun _ => False) := by
    funext a
    simp [NdState.tentative, NdState.test, n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn]
  show Sender.mk _ (fun a => n1.assigned a = true) _ _ _ _ (fun a => n1.tentative a = true) _ _ = _
  rw [ha, ht]
  rfl

theorem na_in_ethernet : EncodesInEthernetUpTo x.deviceMtu (n1.sender x) (.answers nsIp nsWire) naBody [xLinkOpt]
    naIp naWire naFrame (Model.frame naFrame) := by
  rw [sender_x]
  have hwf : senderX.WellFormedUpTo x.deviceMtu := na_encodes.1
  have henc_nd : Nd.EncodesUpTo x.deviceMtu senderX (.answers nsIp nsWire) naBody [xLinkOpt] naIp naWire := by
    exact (Link.Nd.encodesUpTo_maxEthernetMtu_iff _ _ _ _ _ _).mpr na_encodes
  have henc_eth : Eth.EncodesUpTo x.deviceMtu naFrame (Model.frame naFrame) :=
    (Link.Eth.encodesUpTo_maxClientData_untagged_iff_basic naFrame (Model.frame naFrame) rfl).mpr
      ⟨by decide +kernel, (Model.encodes_frame (by decide +kernel)).1⟩
  refine ⟨henc_nd, rfl, ⟨⟨_, rfl⟩, rfl, fun h => absurd h (by decide)⟩,
    henc_eth, naPacket, rfl,
    ⟨naHeader, naWire, none, rfl, rfl, by decide, by decide +kernel, by decide, by decide,
      by decide, ?_, by decide +kernel, rfl⟩, Or.inl rfl⟩
  exact .upper true

/-- X's state once the advertisement went at 1. -/
def answered : State :=
  { State.at ⟨⟨[], [], [], 0, []⟩, x.station.st.addrs, [], n1, []⟩ 1 with nd := { n1 with owedNa := [] } }

/-- Sending the advertisement is a step of the reading. -/
theorem step_na : Step x ⟨⟨[], [], [], 0, []⟩, x.station.st.addrs, [], n1, []⟩
    (.na 1 ⟨0, nsIp, nsWire, xLl, none⟩ reply [xLinkOpt] naIp naWire naFrame (Model.frame naFrame)) answered := by
  have hnot_od : ¬ n1.Overdue x 1 := by
    rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -⟩ | ⟨s, hs, hany, -, -⟩ | ⟨a, d, h, -⟩⟩
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, NdState.test, xOwn] at h
    · simp only [n1, NdState.setObservedEntry, NdState.setEntry] at h
      split at h
      · have hv : nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src) =
            some ⟨.stale, some Link.HostModel.yMac, false⟩ := by decide +kernel
        rw [hv] at h; cases h; rcases hor with ⟨hc, -⟩ | ⟨hc | hc, -⟩ <;> cases hc
      · simp [n0, State.initial] at h
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, State.initial] at h
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn] at hany
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, State.initial] at h
  refine ⟨by decide, rfl, rfl, [], [], false, rfl, ?_, ?_, na_in_ethernet, rfl, ?_, by decide, rfl⟩
  · simp only [missedAt, hnot_od, or_false]
    simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, State.initial]
  · left
    refine ⟨id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    refine ⟨by decide, ?_, false, ?_⟩
    · intro h; exact absurd h (by simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn])
    · simp only [n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn, List.any_cons, List.any_nil, Bool.or_false]
      decide +kernel
  · intro _
    have hdst : naIp.dst = nsIp.src := rfl
    have hv : nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src) =
        some ⟨.stale, some Link.HostModel.yMac, false⟩ := by decide +kernel
    refine ⟨⟨.stale, some Link.HostModel.yMac, false⟩, Link.HostModel.yMac, ?_, by decide, rfl, rfl⟩
    simp only [n1, NdState.setObservedEntry, NdState.setEntry, hdst, ↓reduceIte, hv]

/-- Once it went, nothing is owed: the log is finished. -/
theorem answered_done : Done x answered := by
  refine ⟨⟨rfl, fun _ h => by cases h⟩, rfl, rfl, fun _ => ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro o h d
    simp only [answered, State.at, n1, n0, NdState.setObservedEntry, NdState.setEntry, List.mem_singleton] at h
    subst h; simp [xOwn]
  · intro a en h
    have hv : nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src) =
        some ⟨.stale, some (macAt Link.HostModel.yMac.toList 0), false⟩ := by decide +kernel
    simp only [answered, State.at, n1, NdState.setObservedEntry, NdState.setEntry] at h
    split at h
    · rw [hv] at h; cases h; exact Or.inr rfl
    · cases h
  · intro a
    simp [answered, State.at, n1, NdState.setObservedEntry, NdState.setEntry, n0, State.initial]
  · simp only [answered, State.at, n1, NdState.setObservedEntry, NdState.setEntry, n0]
    exact ⟨by decide, by decide⟩

/-! ### Capacity limits, unsupported lifetimes, and bare IP pass-through -/

/-- Configuration with a 1-entry IPv4/IPv6 address table and no finite-lifetime support. -/
def xCap1 : Config :=
  { x with maxAddrs4 := some 1, maxAddrs6 := some 1, maxOwedUp := some 1, supportsLifetimes := false }

/-- Below capacity, installing a new IPv4 address cannot be a no-op. -/
theorem addr4_below_cap_cannot_noop :
    ¬ Step xCap1 { State.initial xCap1 with addrs4 := [] }
        (.address4 (.install [10, 0, 0, 1]))
        { State.initial xCap1 with addrs4 := [] } := by
  intro h
  simp [Step, xCap1] at h

/-- Once `yIp` is withdrawn, the reply Y still owed for it is gone: no reply can go. -/
theorem withdrawn_reply_refused (q' q'' : State) (r : Request) (w : Bytes)
    (withdraws : Step y { afterTook with addrs4 := [(etherTypeIPv4, yIp)] } (.address4 (.withdraw yIp)) q') :
    ¬ Step y q' (.station (.reply r w)) q'' := by
  have none : q'.arp.owed = [] := by
    rw [show q' = _ from withdraws]
    rfl
  rintro ⟨_, _, ⟨_, _, owed, _⟩, _⟩
  rw [none] at owed
  cases owed

/-- The reply owed for `yIp` stays when another address is withdrawn. -/
theorem other_reply_stays (q' : State)
    (withdraws : Step y { afterTook with addrs4 := [(etherTypeIPv4, yIp)] } (.address4 (.withdraw xIp)) q') :
    q'.arp.owed = afterTook.arp.owed := by
  rw [show q' = _ from withdraws]
  rfl

/-- At capacity, installing a fresh IPv4 address is a no-op. -/
theorem addr4_at_cap_noops :
    Step xCap1 { State.initial xCap1 with addrs4 := [(etherTypeIPv4, [10, 0, 0, 1])] }
      (.address4 (.install [10, 0, 0, 2]))
      { State.initial xCap1 with addrs4 := [(etherTypeIPv4, [10, 0, 0, 1])] } := by
  simp [Step, xCap1]

/-- At IPv6 capacity, installing a fresh IPv6 address is a no-op. -/
theorem addr6_at_cap_noops :
    Step xCap1 { State.initial xCap1 with nd := n0 }
      (.request 0 (.install yLl.toList false none none) n0.own [])
      { State.initial xCap1 with nd := n0 } := by
  refine ⟨Nat.le_refl _, false, ?_, Or.inl ⟨Or.inr (Or.inr (Or.inr ?_)), rfl, rfl, rfl⟩⟩
  · have hno : ¬ n0.Overdue xCap1 0 := by
      rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩ <;>
        simp [n0, xOwn, State.initial, NdState.test] at h
    simp only [missedAt, hno, or_false]
    simp [n0, State.initial]
  · refine ⟨by simp [xCap1, n0, State.initial], ?_, by simp [State.initial]⟩
    decide +kernel

/-- Below IPv6 capacity, installing a valid IPv6 address cannot leave `own` unchanged. -/
theorem addr6_below_cap_cannot_noop :
    ¬ Step xCap1 (State.initial xCap1)
        (.request 0 (.install yLl.toList false none none) [] [])
        (State.initial xCap1) := by
  rintro ⟨-, m, -, hnoop | ⟨hallow, -, -⟩⟩
  · obtain ⟨hcond, -⟩ := hnoop
    rcases hcond with hdis | hinv | hlife | hcap
    · simp [xCap1, State.initial, x, maxEthernetMtu, minLinkMtu] at hdis
    · exact hinv ⟨yLl, rfl, by decide, by decide, by decide⟩
    · simp at hlife
    · simp [xCap1, State.initial] at hcap
  · rcases hallow with ⟨addr, hlist, -, -, -, hbranch⟩ | ⟨hinv, -⟩
    · split at hbranch <;> simp [State.initial] at hbranch
    · exact hinv ⟨yLl, rfl, by decide, by decide, by decide⟩

/-- Bare IP pass-through is accepted when `bareIp = true`. -/
theorem bare_ip_in_allowed :
    Step { x with bareIp := true } (State.initial { x with bareIp := true })
      (.bareIpIn [0x45, 0] (some (.ipv4 [0x45, 0] .unicast)))
      (State.initial { x with bareIp := true }) := by
  simp [Step]

/-- Bare IP pass-through is refused on an Ethernet configuration (`bareIp = false`). -/
theorem bare_ip_in_refused_on_eth :
    ¬ Step x (State.initial x)
        (.bareIpIn [0x45, 0] (some (.ipv4 [0x45, 0] .unicast)))
        (State.initial x) := by
  simp [Step, x]

end Checks

end Calls
end Link

