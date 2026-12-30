import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Total

/-! # The server never panics, as the RFC spec states it

`server_never_panics_rfc`: every run of the translated server from
`Server::new`, on every configuration it accepts and every lawful memory,
is a trace `Dhcp.ServerRunOk` allows, and from the state it reaches every
`tick` and every `receive` returns (the translation's `fail` is a Rust
panic: an overflow, an index or a slice out of bounds). It is
`DhcpServerTop.server_meets_rfc` with `DhcpServerTotal.server_never_panics`,
with every view written out through `DhcpEngineServerRfc`'s notations; a run
is given as there. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-- Every run of the server whose `tick` is `tick`, from `Server::new`, on
every configuration and every lawful memory, is a trace `Dhcp.ServerRunOk`
allows, and from the state it ends in every `tick` and every `receive`
returns. -/
scoped notation "srvRunsTotal " tick:max =>
  ∀ {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J),
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
        inst.coreconvertAsMutSelf_OffersSliceOfferInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
        inst.coreconvertAsMutSelf_PlacesSlicePlaceInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        inst.coreconvertAsMutSelf_JoinedSliceU8Inst →
    ∀ (config : server.config.Config) (arenas : server.Arenas M B O D Pl J) (now : U64)
      (restored : server.Restored) (s0 : server.Server M B O D Pl J),
      server.Server.new inst config arenas now restored = ok (some s0) →
      ∀ (n : Nat) (st : Nat → server.Server M B O D Pl J) (ticks : Nat → Bool) (ms : Nat → U64)
        (done : Nat → Bool) (payload : Nat → Slice U8) (iface : Nat → core.net.ip_addr.Ipv4Addr)
        (out : Nat → Slice U8) (outcome : Nat → server.Outcome) (out' : Nat → Slice U8),
        st 0 = s0 →
        (∀ i < n, if ticks i then (tick) inst (st i) (ms i) = ok (done i, st (i + 1))
          else server.Server.receive inst (st i) (payload i) (iface i) (out i) =
            ok (outcome i, st (i + 1), out' i)) →
        (∀ i < n, ticks i = false → outcome i = server.Outcome.Refused →
          srvRefusal inst config (st i) (payload i) (out i)) ∧
        Dhcp.ServerRunOk (srvSelf config) (srvCfg config)
          ((List.range n).filterMap (fun i =>
            if ticks i then
              if done i then
                some (⟨srvNow (st (i + 1)), srvDb inst (st i), Dhcp.ServerRunEvent.tick,
                  srvDb inst (st (i + 1))⟩ : Dhcp.ServerRunStep)
              else none
            else
              match outcome i with
              | server.Outcome.Refused => none
              | o =>
                some (⟨srvNow (st i), srvDb inst (st i),
                  Dhcp.ServerRunEvent.recv (srvAddr (iface i)) (srvMsg (srvOcts (payload i).val))
                    (srvReply (srvMsg (srvOcts (payload i).val)) o (out' i)),
                  srvDb inst (st (i + 1))⟩ : Dhcp.ServerRunStep))) ∧
        (∀ t : U64, ∃ r, (tick) inst (st n) t = ok r) ∧
        (∀ (p : Slice U8) (f : core.net.ip_addr.Ipv4Addr) (o : Slice U8), ∃ r,
          server.Server.receive inst (st n) p f o = ok r)

/-- The server's top theorem with panic freedom, stated against the RFC
spec alone: every run of the translated server from `Server::new` is a
trace `Dhcp.ServerRunOk` allows, and from every state a run reaches every
`tick` and every `receive` returns. -/
theorem server_never_panics_rfc : srvRunsTotal server.Server.tick := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload iface
    out outcome out' h0 hcalls
  obtain ⟨hrefs, hrun⟩ := server_meets_rfc_rfc inst hb ho hd hp hj config arenas now restored s0 hs0 n st
    ticks ms done payload iface out outcome out' h0 hcalls
  refine ⟨hrefs, hrun, ?_⟩
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  exact DhcpServerTotal.server_never_panics inst hb ho hd hp hj config arenas now restored s0 hs0 n st
    _ _ h0 hc

end DhcpEngineRfc
