import LayerOnTime
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.SettingAt

/-! # A bare IP link while the stack's clock is ahead of the link's

Time passes in the log alone. The direct calls leave the link's own clock where it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines.Calls (latest_append latest_le_at)
open LinkLayerState LinkLayerArp LinkLayerBareIp

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The relation, with the log at time `t`. -/
structure BareIpClockRel (c₀ : _root_.Link.Calls.Config) (s : lm.State) (t : Nat) (l : List LinkConfigEv)
    (h : LinkCrossed) (ahead : Prop := False) : Prop where
  rel : BareIpLogRel ahead c₀ s l h
  clock : (linkConfigRfc c₀).latest l = t

namespace BareIpClockRel

variable {ahead : Prop} {c₀ : _root_.Link.Calls.Config} {s : lm.State} {t : Nat} {l : List LinkConfigEv} {h : LinkCrossed}

/-- Time passes and the link is not told. -/
theorem later (rel : BareIpClockRel (ahead := True) c₀ s t l h) {t' : Nat} (le : t ≤ t') :
    BareIpClockRel (ahead := True) c₀ s t' (l ++ [.normal (.tick t')]) h := by
  obtain ⟨⟨cs, body⟩, rfl⟩ := rel
  have at_ : (linkConfigRfc c₀).latest [.normal (.tick t')] = t' := Nat.max_zero t'
  refine ⟨?_, by rw [latest_append, at_]; exact Nat.max_eq_right le⟩
  rw [← linkConfigRuns_clock_eq_latest body.runs] at le
  obtain ⟨step, inv⟩ := bare_time body.inv (now := s.now) le ⟨body.inv.clock.1.trans le, .inl trivial⟩
  have after := body.extend_normal (LinkLayerProgress.runs_single_step step) inv body.used_le (xs := [])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  rw [List.append_nil] at after
  exact ⟨_, after⟩

private theorem set (rel : BareIpClockRel (ahead := ahead) c₀ s t l h) {s' : lm.State} {e : LinkConfigEv}
    (after : BareIpLogRel ahead c₀ s' (l ++ [e]) h) (setting : SettingAt t e) : BareIpClockRel (ahead := ahead) c₀ s' t (l ++ [e]) h :=
  ⟨after, by
    rw [latest_append, rel.clock]
    exact Nat.max_eq_left (latest_le_at (settings_at fun _ here => List.mem_singleton.mp here ▸ setting))⟩

theorem address4_step (rel : BareIpClockRel (ahead := ahead) c₀ s t l h) (request : fictionet_interface_packets.Address4Request) :
    ∃ next, Link.address4 lm.mem s request = ok next ∧
      BareIpClockRel (ahead := ahead) c₀ next t (l ++ [.directAddress4 (readAddress4Request request)]) h ∧ next.now = s.now :=
  let ⟨next, ran, after, clock⟩ := rel.rel.address4_step request
  ⟨next, ran, rel.set after trivial, clock⟩

theorem set_ipv4_broadcasts_step (rel : BareIpClockRel (ahead := ahead) c₀ s t l h) (addresses : Slice U32) :
    ∃ next, Link.set_ipv4_broadcasts lm.mem s addresses = ok next ∧
      BareIpClockRel (ahead := ahead) c₀ next t (l ++ [.directSetIpv4Broadcasts
        ((addresses.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h ∧ next.now = s.now :=
  let ⟨next, ran, after, clock⟩ := rel.rel.set_ipv4_broadcasts_step addresses
  ⟨next, ran, rel.set after trivial, clock⟩

theorem request6_step (rel : BareIpClockRel (ahead := ahead) c₀ s t l h) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    ∃ next own reports, discovery.Link.request lm.mem s now request = ok next ∧
      BareIpClockRel (ahead := ahead) c₀ next t (l ++ [.directRequest6 t (readAddressRequest request) own reports]) h ∧
      next.now = s.now := by
  obtain ⟨next, own, reports, ran, after, clock⟩ := rel.rel.request6_step now request
  rw [rel.clock] at after
  exact ⟨next, own, reports, ran, rel.set after rfl, clock⟩

end BareIpClockRel

end LinkLayerForm
