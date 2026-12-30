import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Vendor.Run

/-! # The vendor SHOULDs, as the RFC spec states them

`server_vendor_rfc` is `DhcpServerVendorRun.vendor_trace` with every view
written out through `DhcpEngineServerRfc`'s notations, so that its
statement names only the translation, the RFC spec, Aeneas, Lean core and
`core/verification`. For every run of the translated server from
`Server::new`, on every configuration it accepts and every lawful memory,
every step of the run's trace (the trace of `srvRunsRfc`) that sends a
reply meets:

* `Dhcp.VendorReplyShould` (RFC 2132 §9.13), with `vendorSpecific c`: RFC
  2132 does not define option `c` (`Dhcp.kindOf c = none`) and the
  configuration has a value of `c` for the vendor class the request names
  (`perClass`);
* `Dhcp.VendorEncapsulationShould` (RFC 2132 §8.4), with `multiple` the
  configuration's `vendor_items` (`Several`: option 43 holds several
  items).

The statement takes `receive` as a parameter (`srvVendorRfc`), so that
`DhcpEngineServerVendorCheck`'s refutation states it over a mutant
`receive`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-- Every reply of every run of the server whose `receive` is `receive`,
from `Server::new`, on every configuration and every lawful memory, meets
RFC 2132's vendor SHOULDs: every step of the run's trace (as in
`srvRunsRfc`) that sends a reply. -/
scoped notation "srvVendorRfc " receive:max =>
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
        (∀ i < n, if ticks i then server.Server.tick inst (st i) (ms i) = ok (done i, st (i + 1))
          else (receive) inst (st i) (payload i) (iface i) (out i) =
            ok (outcome i, st (i + 1), out' i)) →
        List.Forall (fun r : Dhcp.ServerRunStep =>
            match r.ev with
            | Dhcp.ServerRunEvent.recv _ req (some x) =>
              Dhcp.VendorReplyShould (fun c => (Dhcp.kindOf c).isNone &&
                  (req.opts 60).any (fun cl => ((srvCfg config).perClass cl c).isSome)) x.2.1 ∧
                Dhcp.VendorEncapsulationShould
                  (match config.vendor_items with
                   | server.config.VendorItems.Several => true
                   | server.config.VendorItems.One => false) x.2.1
            | _ => True)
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
                  srvDb inst (st (i + 1))⟩ : Dhcp.ServerRunStep)))

/-- `vendor_trace` for every memory is the written-out statement. -/
theorem vendor_rfc_of : srvVendorRfc server.Server.receive := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload iface
    out outcome out' h0 hcalls
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  have hv := DhcpServerVendorRun.vendor_trace inst ⟨hb, ho, hd, hp, hj⟩ config arenas now restored s0 hs0
    n st _ _ h0 hc
  unfold DhcpServerView.traceOf at hv
  refine List.forall_iff_forall_mem.2 (fun r hr => ?_)
  have hr' : r ∈ (List.range n).filterMap (fun i => DhcpServerView.stepOf inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1))) := by
    refine (congrArg (r ∈ ·) ?_).mp hr
    congr 1
    funext i
    dsimp only
    cases ticks i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases outcome i <;> (simp only [DhcpServerView.stepOf, db_eq]; try rfl)
    · simp only [↓reduceIte]
      cases done i <;> rfl
  have := hv r hr'
  unfold DhcpServerVendorRun.VendorShould at this
  exact this

/-- RFC 2132 §8.4 and §9.13 on the server, stated against the RFC spec
alone: every reply of every run of the translated server from
`Server::new`, on every configuration it accepts and every lawful memory,
uses only option 43 for the client's vendor-specific information, and with
several items in option 43 encodes it as encapsulated vendor-specific
options. -/
theorem server_vendor_rfc : srvVendorRfc server.Server.receive := vendor_rfc_of

end DhcpEngineRfc
