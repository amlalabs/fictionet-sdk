import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Given6

/-! # A link keeps what it was given

A link's IPv4 addresses, its directed broadcasts and its IPv6 addresses change only when a setting is logged: over
events none of which is one, the list of broadcasts stays as it is, and the IPv4 and the IPv6 addresses are the same
ones. A test that finds an address a duplicate marks it, and no address runs out: the link was given no
lifetime. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The IPv4 addresses the link holds. -/
def givenOwn4 (s : lm.State) : List U32 := s.addresses.val.take s.addresses_len.val

/-- The directed broadcasts the link holds. -/
def givenBroadcasts (s : lm.State) : List U32 := s.ipv4_broadcasts.val.take s.broadcasts_len.val

/-- The two links hold the same directed broadcasts, in the same order, and the same IPv4 and IPv6 addresses. -/
structure SameGiven (s s' : lm.State) : Prop where
  addrs4 : (givenOwn4 s').Perm (givenOwn4 s)
  broadcasts : givenBroadcasts s' = givenBroadcasts s
  addrs6 : ∀ a : U128, a ∈ (givenOwn s').map (·.address) ↔ a ∈ (givenOwn s).map (·.address)

variable {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {t t' : U64} {l more : List LinkConfigEv}
  {h h' : LinkCrossed} {cs cs' : LinkConfigState}

/-- What events that are no setting leave of the rules' state. -/
private structure Stays (cs cs' : LinkConfigState) : Prop where
  addrs4 : cs'.state.addrs4 = cs.state.addrs4
  broadcasts : cs'.broadcasts = cs.broadcasts
  source : ∀ a, Named cs'.state a → Named cs.state a
  on : cs'.state.nd.ipv6Disabled = false → cs.state.nd.ipv6Disabled = false
  stays : cs'.state.nd.ipv6Disabled = false → Untimed cs.state.nd →
    Untimed cs'.state.nd ∧ ∀ a, Named cs.state a → Named cs'.state a

private theorem stays_of_run (plain : ∀ e ∈ more, ¬ e.IsSetting)
    (runs : Machines.Rfc.Runs (fun x => x = cs) (LinkConfigStep c₀) more cs') : Stays cs cs' := by
  induction runs with
  | nil start => subst start; exact ⟨rfl, rfl, fun _ => id, id, fun _ untimed => ⟨untimed, fun _ => id⟩⟩
  | @snoc past before _ ev _ step ih =>
    have past_ := ih fun e member => plain e (List.mem_append_left _ member)
    have here := plain ev (by simp)
    obtain ⟨e, rfl⟩ := LinkConfigEv.normal_of_not_setting here
    have other : ∀ t rq own reports, e ≠ .request t rq own reports :=
      fun t rq own reports eq => here (.inr ⟨t, rq, own, reports, eq⟩)
    have from_ := owned_of_step step.1 other
    exact {
      addrs4 := (from_.addrs4 fun rq eq => here (.inl ⟨rq, eq⟩)).trans past_.addrs4
      broadcasts := step.2.1.trans past_.broadcasts
      source := fun a named => past_.source a (named_of_step step.1 other named)
      on := fun on => past_.on (from_.own.on on)
      stays := fun on untimed => by
        obtain ⟨mid, kept⟩ := past_.stays (from_.own.on on) untimed
        exact ⟨(from_.own.stays on mid).1, fun a named => named_stays step.1 other on mid (kept a named)⟩ }

/-- With IPv6 off from the start the rules name no address. -/
private theorem none_named (off : c₀.deviceMtu < 1280)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    cs.state.nd.ipv6Disabled = true ∧ ∀ a, ¬ Named cs.state a := by
  induction runs with
  | nil start => subst start; exact ⟨decide_eq_true off, fun a named => by rcases named with found | found <;> cases found⟩
  | @snoc past before _ ev _ step ih =>
    obtain ⟨still, none_⟩ := ih
    have requested : ∀ {c : _root_.Link.Calls.Config} {q' : _root_.Link.Calls.State} {time rq own reports},
        _root_.Link.Calls.Step c before.state (.request time rq own reports) q' →
        q'.nd.ipv6Disabled = true ∧ ∀ a, ¬ Named q' a := by
      intro c q' time rq own reports step
      refine ⟨(ipv6Disabled_of_request step).trans still, fun a named => ?_⟩
      have source := named_of_request step named
      cases rq with
      | install => exact source.elim (fun on => by simp [still] at on) (none_ a)
      | withdraw => exact none_ a source.2
    have others : ∀ {c : _root_.Link.Calls.Config} {q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev},
        _root_.Link.Calls.Step c before.state e q' → (∀ t rq own reports, e ≠ .request t rq own reports) →
        q'.nd.ipv6Disabled = true ∧ ∀ a, ¬ Named q' a := fun step other =>
      ⟨Bool.eq_true_of_not_eq_false fun on => absurd ((owned_of_step step other).own.on on) (by simp [still]),
        fun a named => none_ a (named_of_step step other named)⟩
    cases ev with
    | normal e =>
      by_cases request : ∃ time rq own reports, e = .request time rq own reports
      · obtain ⟨time, rq, own, reports, rfl⟩ := request
        exact requested step.1
      · exact others step.1 fun time rq own reports eq => request ⟨time, rq, own, reports, eq⟩
    | directAddress4 _ => exact others step.1 (by simp)
    | directRequest6 _ _ _ _ => exact requested step.1
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ⟨still, none_⟩
    | directLearn4 _ _ _ => rw [step.2]; exact ⟨still, none_⟩

/-- What the rules' state `cs` says of the addresses the link `s` holds. -/
private structure Reads (s : lm.State) (cs : LinkConfigState) : Prop where
  addrs4 : cs.state.addrs4.Perm ((givenOwn4 s).map fun a => (0x0800, bytes4 a))
  broadcasts : cs.broadcasts = (givenBroadcasts s).map bytes4
  untimed : Untimed cs.state.nd
  named : ∀ a : U128, Named cs.state (ip6Of a) ↔ a ∈ (givenOwn s).map (·.address)

/-- Every run of one history says the same. -/
private theorem Reads.of_run (reads : Reads s cs)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (runs' : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs') : Reads s cs' := by
  obtain ⟨settings, agree⟩ := linkConfigRuns_agree runs runs'
  refine ⟨agree.addrs4_eq ▸ reads.addrs4, settings.1 ▸ reads.broadcasts, ?_, fun a => ?_⟩
  · rw [Untimed, ← agree.own_eq]; exact reads.untimed
  · rw [Named, ← agree.own_eq, ← agree.dups_eq]; exact reads.named a

private theorem EthernetReads.reads (reads : EthernetReads s cs) : Reads s cs where
  addrs4 := reads.addrs4
  broadcasts := reads.broadcasts
  untimed := reads.untimed
  named a := by
    rw [Named, reads.own6, reads.duplicate6, List.mem_map]
    constructor
    · rintro (⟨o, held, same, -⟩ | ⟨o, held, same, -⟩) <;> exact ⟨o, held, same⟩
    · rintro ⟨o, held, same⟩
      by_cases state : o.state = .Duplicate
      · exact .inr ⟨o, held, same, state⟩
      · exact .inl ⟨o, held, same, state⟩

private theorem BareIpReads.reads (reads : BareIpReads s cs) : Reads s cs where
  addrs4 := reads.addrs4
  broadcasts := reads.broadcasts
  untimed := reads.untimed
  named a := by
    rw [Named, reads.own6, reads.no_duplicate6]
    simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map]
    exact ⟨fun ⟨o, held, same⟩ => ⟨o, held, ip6Of_inj same⟩, fun ⟨o, held, same⟩ => ⟨o, held, congrArg ip6Of same⟩⟩

private theorem sameGiven (plain : ∀ e ∈ more, ¬ e.IsSetting) {before : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l before) (first : Reads s before)
    (runs' : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ more) cs')
    (last : Reads s' cs') (on : cs'.state.nd.ipv6Disabled = false ∨ givenOwn s = []) : SameGiven s s' := by
  obtain ⟨cs, runs_, rest⟩ := runs_split_append runs'
  have first := first.of_run runs runs_
  have stays := stays_of_run plain rest
  refine ⟨?_, ?_, fun a => ?_⟩
  · exact (List.map_perm_map_iff fun _ _ same => bytes4_inj (congrArg Prod.snd same)).mp
      (last.addrs4.symm.trans (stays.addrs4 ▸ first.addrs4))
  · exact List.map_injective_iff.mpr (fun _ _ => bytes4_inj)
      (last.broadcasts.symm.trans (stays.broadcasts.trans first.broadcasts))
  · rw [← last.named, ← first.named]
    refine ⟨stays.source _, fun named => ?_⟩
    rcases on with on | none_
    · exact (stays.stays on first.untimed).2 _ named
    · have held := (first.named a).mp named
      rw [none_] at held
      cases held

/-- **An Ethernet link with IPv6 keeps what it was given** while no setting is logged. -/
theorem LinkClockRel.same_given (rel : LinkClockRel c₀ s t l h) (rel' : LinkClockRel c₀ s' t' (l ++ more) h')
    (plain : ∀ e ∈ more, ¬ e.IsSetting) : SameGiven s s' := by
  obtain ⟨_, runs, reads⟩ := rel.reads
  obtain ⟨_, runs', reads'⟩ := rel'.reads
  obtain ⟨_, body⟩ := rel'
  have on := (linkConfigRuns_agree runs' body.at_target.runs).2.ipv6Disabled_eq.trans body.at_target.inv.ipv6_enabled
  exact sameGiven plain runs reads.reads runs' reads'.reads (.inl on)

/-- The same of an Ethernet link without IPv6. -/
theorem DisabledV6EthClockRel.same_given (rel : DisabledV6EthClockRel c₀ s t l h)
    (rel' : DisabledV6EthClockRel c₀ s' t' (l ++ more) h') (plain : ∀ e ∈ more, ¬ e.IsSetting) : SameGiven s s' := by
  obtain ⟨_, runs, reads, -, -, -, none_⟩ := rel.reads
  obtain ⟨_, runs', reads', -⟩ := rel'.reads
  exact sameGiven plain runs reads.reads runs' reads'.reads (.inr none_)

/-- The same of a link on bare IP, whatever its clock and the clock of its log. -/
theorem BareIpLogRel.same_given {ahead ahead' : Prop} (rel : BareIpLogRel ahead c₀ s l h)
    (rel' : BareIpLogRel ahead' c₀ s' (l ++ more) h') (plain : ∀ e ∈ more, ¬ e.IsSetting) : SameGiven s s' := by
  obtain ⟨_, runs, reads⟩ := rel.reads
  obtain ⟨_, runs', reads'⟩ := rel'.reads
  refine sameGiven plain runs reads.reads runs' reads'.reads ?_
  by_cases off : c₀.deviceMtu < 1280
  · refine .inr (List.eq_nil_iff_forall_not_mem.mpr fun o held => ?_)
    exact (none_named off runs).2 _ ((reads.reads.named _).mpr (List.mem_map_of_mem held))
  · obtain ⟨_, body⟩ := rel'
    refine .inl ((linkConfigRuns_agree runs' body.runs).2.ipv6Disabled_eq.trans ?_)
    rw [body.inv.nd_ipv6_disabled, ← body.inv.device_mtu_eq.1]
    exact decide_eq_false off

#print axioms LinkClockRel.same_given
#print axioms DisabledV6EthClockRel.same_given
#print axioms BareIpLogRel.same_given

end LinkLayerForm
