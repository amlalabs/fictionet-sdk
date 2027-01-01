import LinkLayer.Top.Form.BareIp.Meets
import LinkLayer.Top.Form.DisabledV6.Arrive
import LinkLayer.Top.Form.Ethernet.Calls
import LinkLayer.Top.Form.Tested

/-! # When the link leaves a control frame alone, and what a finished history does not say

`LinkConfigRel.arrive_left`, `DisabledV6EthConfigRel.arrive_left`: a frame that `arrive` leaves alone leaves a
history that is not finished, whatever the link had to send. On bare IP the link has nothing of its own to send
(`BareIpLogRel.nothing_to_prepare`, `BareIpLogRel.nothing_held_back`), so it leaves no frame alone.

To have a frame to send is not enough for that: a finished history says nothing of Router Solicitations.
`LinkConfigRel.finished_of_empty` gives the finished history of a link at time 0 with empty tables and nothing
queued. A link that was given an IPv6 address and lost it again at time 0 is such a link, and sends its first
Router Solicitation within a second. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.arrive_left (rel : LinkConfigRel c₀ s l h) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s' es, lm.takes.arrive s now below = ok (a, s') ∧
      (LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∨
        (a = .Done ∧ LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          ¬ (linkConfigRfc c₀).Finished (l ++ es))) := by
  obtain ⟨a, s', ran, _, ⟨es, after, _⟩ | ⟨done, _, _, es, leaves, after, _⟩⟩ :=
    linkConfigRel_arrive_spec now below rel fits
  · exact ⟨a, s', es, ran, .inl after⟩
  · exact ⟨a, s', es, ran, .inr ⟨done, after, leaves.1⟩⟩

/-- Ethernet without IPv6. -/
theorem DisabledV6EthConfigRel.arrive_left (rel : DisabledV6EthConfigRel c₀ s l h) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s' es, lm.takes.arrive s now below = ok (a, s') ∧
      ((a ≠ .Held → DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a)) ∨
        (a = .Done ∧ DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          ¬ (linkConfigRfc c₀).Finished (l ++ es))) := by
  obtain ⟨a, s', ran, _, ⟨es, after, _⟩ | ⟨done, _, _, es, leaves, after, _⟩⟩ :=
    disabledV6EthConfigRel_arrive now below rel fits
  · exact ⟨a, s', es, ran, .inl after⟩
  · exact ⟨a, s', es, ran, .inr ⟨done, after, leaves.1⟩⟩

/-- Bare IP: no frame is ever the link's own. -/
theorem BareIpLogRel.nothing_to_prepare {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) (now : U64) :
    ¬ Machines.Calls.OwesPrepare lm.takes s now := by
  rintro ⟨hd, s', ran⟩
  obtain ⟨cs, body⟩ := rel
  exact absurd (Library.ok_pair_inj ((LinkLayerBareIp.bare_prepare_none body.inv now).symm.trans ran)).1 nofun

/-- Bare IP: the device's "later" holds back no frame of the link's own. -/
theorem BareIpLogRel.nothing_held_back {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) (now : U64) :
    ¬ Machines.Calls.HeldBack lm.takes s now := by
  rintro ⟨s₁, ran, owes⟩
  obtain ⟨s₂, ran', after⟩ := (bareIpLog_logsOwn c₀).unblocked rel
  cases Library.ok_inj (ran.symm.trans ran')
  exact after.nothing_to_prepare now owes

/-- A link at time 0 with empty tables and nothing queued has a finished history. -/
theorem LinkConfigRel.finished_of_empty (rel : LinkConfigRel c₀ s l h) (zero : s.now.val = 0)
    (addresses : s.nd.own_len.val = 0) (frames : s.owed_len.val = 0) (reports : s.owed_up_len.val = 0)
    (neighbours : ∀ n ∈ s.nd.cache.val, n.address = 0#u128)
    (routers : ∀ r ∈ s.nd.routers.val, r.address = 0#u128) :
    (linkConfigRfc c₀).Finished l := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  have clock : cs.state.arp.clock = 0 := inv.clock_eq.trans zero
  have clean := linkConfig_none_missed body.runs clock
  have ring : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = [] := by rw [frames]; rfl
  have own : cs.state.nd.own = [] := by rw [inv.own_eq, addresses]; rfl
  refine ⟨cs, body.runs, ⟨?_, fun ea member => ?_⟩, ?_, clean, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have rows := inv.owed_arp_rel
    rw [ring] at rows
    simpa [owedArps] using rows
  · change _ < ea.2.merged + (effectiveConfig c₀ cs).station.timeout
    rw [clock, inv.station_timeout, inv.keep_ms_eq]
    exact Nat.lt_of_lt_of_le (by rw [LinkEffect.keep_ms_eq]; decide) (Nat.le_add_left _ _)
  · rw [inv.owed_up_eq, reports]; rfl
  · obtain ⟨live, same, rows⟩ := owed_na_live inv zero clean
    rw [ring] at rows
    have none_ : live = [] := by simpa [owedNds] using rows
    rw [none_] at same
    exact same.eq_nil
  · refine List.eq_nil_iff_forall_not_mem.mpr fun p found => ?_
    obtain ⟨n, member, read⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp found)
    simp [neighbours n member] at read
  · rw [own]; nofun
  · intro a en read
    rw [inv.cache_eq] at read
    obtain ⟨n, found, _⟩ := Option.bind_eq_some_iff.mp read
    have named := List.find?_some found
    simp [neighbours n (List.mem_of_find?_eq_some found)] at named
  · intro a
    rw [inv.routers_eq]
    cases found : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rfl
    | some r =>
      have named := List.find?_some found
      simp [routers r (List.mem_of_find?_eq_some found)] at named
  · rw [own]; exact ⟨rfl, rfl⟩

end LinkLayerForm
