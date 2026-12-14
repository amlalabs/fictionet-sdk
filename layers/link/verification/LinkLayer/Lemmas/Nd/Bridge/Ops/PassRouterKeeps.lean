import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed

/-! # What `pass_router` keeps, from any state it runs from

`pass_router` (RFC 4861 section 6.3.6, selection in turn) changes only the
router generation, where selection in turn starts, the router told of and
the notices up: the clock, the timing variables and the Neighbor Cache stay. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

theorem owe_parameters_keeps_cache {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.cache = s.nd.cache := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, s1⟩, howe, h⟩ := result_bind_eq_ok h
  have kept := owe_up_preserves_nd_now howe
  simp only [uncurry_apply_pair] at h
  split at h <;>
    (rw [ok.injEq] at h; rw [← h]; exact ⟨kept.2.1, by rw [kept.1], by rw [kept.1]⟩)

theorem routers_changed_keeps_cache {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.cache = s.nd.cache := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split at h
  · have kept := owe_parameters_keeps_cache h
    exact kept
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem pass_router_keeps_cache {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.cache = s.nd.cache := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    have kept := routers_changed_keeps_cache h
    exact kept

end LinkLayerNdBridge
