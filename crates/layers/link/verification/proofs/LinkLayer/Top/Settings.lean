import LinkLayer.Inv.State.NewTick.Construction

/-! # The settings a new link starts with

`link_driven_meets_rfc` reads the rules' configuration from what `Link::new`
was given. For the configurations the stack asks for, which have the default
sizes but for the places of neighbours, this file writes that configuration out
in numbers. Only the reachable time is drawn: from the
link's own random source, between a half and one and a half of 30 seconds (RFC
4861 section 6.3.2). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A link made with the default sizes, but for the places of neighbours, has the medium and the address it was
given. Its rules' configuration has these numbers, and the reachable time in
it is the one the link holds. -/
theorem link_new_settings {neighbours neighbours6 : Usize} {arenas : lm.Arenas} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {s₀ : lm.State}
    (start : Link.new lm.mem { memory.Config.DEFAULT with neighbours, neighbours6 } arenas medium address sources deviceMtu = ok (some s₀)) :
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd
      (Medium.casesOn (motive := fun _ => Bool) medium false true)
      nd.sample_from KEEP_MS memory.Config.DEFAULT.unreachable_ms memory.Config.DEFAULT.upward_notices
      nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
        arenas.routers6)
      arenas.owed_up.val.length deviceMtu
    s₀.medium = medium ∧ s₀.address = address ∧
      cfg = _root_.Link.Calls.linkLayerConfig address sources.nd
        (Medium.casesOn (motive := fun _ => Bool) medium false true)
        nd.sample_from 60000#u64 3000#u64 16#usize 30000#u64 2 arenas.owed_up.val.length deviceMtu ∧
      ∃ reachable : Nat, 15000 ≤ reachable ∧ reachable ≤ 45000 ∧
        s₀.nd.reachable_ms.val = reachable ∧
        cfg.vars₀ = ⟨deviceMtu.val, 0, 30000, reachable, 1000⟩ := by
  intro cfg
  have places : _root_.Link.Calls.linkRouterPlaces lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst
      arenas.routers6 = 2 := by
    change max 2 arenas.routers6.to_slice.val.length = 2
    simp [Array.val_to_slice, arenas.routers6.property]
  obtain ⟨reachable, next, drawn, range, -⟩ := LinkEffect.Nd.first_sample_spec sources.nd
  cases LinkEffect.link_new_to_run lm.mem _ arenas medium address sources deviceMtu _ start with
  | created _ _ _ _ _ _ ndCall _ _ _ _ fields =>
    obtain ⟨w, run⟩ := LinkEffect.nd_new_to_run lm.mem _ _ _ _ _ _ _ _ ndCall
    rw [run.intoStream, Std.bind_ok] at drawn
    have held : s₀.nd.reachable_ms = reachable := by
      rw [fields.ndEq, run.reachableEq]
      exact (Library.ok_pair_inj (run.sampleCall.symm.trans drawn)).1
    refine ⟨fields.mediumEq, fields.addressEq, ?_, reachable.val, ?_, ?_, by rw [held], ?_⟩
    · simp only [cfg, places, LinkEffect.keep_ms_eq, LinkEffect.reachable_time_ms_eq,
        LinkEffect.default_config_eq, LinkEffect.unreachable_default_ms_eq, LinkEffect.owed_up_eq]
    · have := range.1; omega
    · have := range.2; omega
    · simp only [cfg, _root_.Link.Calls.linkLayerConfig, run.intoStream, bind_tc_ok, drawn]
      rfl

end LinkLayerTop
