import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Should

/-! # The server's SHOULDs, as the RFC spec states them

`server_shoulds_rfc` is `DhcpServerShould.server_meets_shoulds` with every
view written out through the notations of `DhcpEngineServerRfc`, so that
its statement names only the translation, the RFC spec, Aeneas, Lean core
and `core/verification`. A run is given as in `server_meets_rfc_rfc`. For
each call `i` of it:

* a `tick` that reports `true` meets `Dhcp.OfferReclaimShould` (RFC 2131
  section 3.1 step 2, section 4.3.2): an address times out when every offer
  row held for it before the call is held until a moment at or before the
  clock after the call, and after the call no address that timed out is on
  record as offered;
* every reply of a `receive` meets `Dhcp.PreferenceOrderShould` (RFC 2132
  sections 3.5 to 3.13 and 8) and `Dhcp.StaticRouteOrderShould` (RFC 2132
  section 5.8), with the order of preference of each address-list option
  the address list of the value the RFC 2131 section 4.3.1 rules select for
  the client (`Dhcp.ServerConfig.SelectOk`, as `Dhcp.ServerReplyOk` reads
  it), and the order of priority of the static routes the route list of the
  value selected for option 33.

The notation `srvShouldsRfc` takes the `tick`, so that
`DhcpEngineServerShouldCheck`'s refutation states the same statement over
a mutant `tick`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-- The typed value of the value `want` selects for code `c`
(`DhcpServerShould.valueOf`). -/
scoped notation "srvSelValue " want:max c:max =>
  (match (want) (c), Dhcp.kindOf (c) with
   | some v, some k => Dhcp.Kind.decode k v
   | _, _ => none)

/-- The SHOULDs of every run of the server whose `tick` is `tick`, from
`Server::new`, on every configuration and every lawful memory. -/
scoped notation "srvShouldsRfc " tick:max =>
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
        ∀ i < n,
          (ticks i = true → done i = true →
            Dhcp.OfferReclaimShould
              (fun a => ∀ o ∈ (srvView (inst).coreconvertAsRefSelf_OffersSliceOfferInst
                  (st i).arenas.offers).take (st i).offers_len.val,
                srvAddr o.address = a → o.held_until_ms.val ≤ (st (i + 1)).now_ms.val)
              (srvDb inst (st (i + 1)))) ∧
          (ticks i = false →
            ∀ x, srvReply (srvMsg (srvOcts (payload i).val)) (outcome i) (out' i) = some x →
              ∃ want, Dhcp.ServerConfig.SelectOk (srvCfg config)
                  (match x.1 with
                   | Dhcp.ServerSend.ackInform _ => none
                   | _ => (srvDb inst (st i)).binding
                       ((srvCfg config).key (srvMsg (srvOcts (payload i).val)) (srvAddr (iface i))))
                  (Dhcp.netOf (srvMsg (srvOcts (payload i).val)) (srvAddr (iface i)))
                  (srvMsg (srvOcts (payload i).val)) want ∧
                Dhcp.PreferenceOrderShould
                  (fun c => match srvSelValue want c with
                    | some (Dhcp.Value.addrs l) => l
                    | _ => [])
                  x.2.1 ∧
                Dhcp.StaticRouteOrderShould
                  (match srvSelValue want (33 : UInt8) with
                   | some (Dhcp.Value.addrPairs l) => l
                   | _ => [])
                  x.2.1)

/-- `MeetsShoulds` for every memory is the written-out statement. -/
theorem rfc_of_shoulds (h : ∀ {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J),
    DhcpServerShould.MeetsShoulds inst) : srvShouldsRfc server.Server.tick := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload iface
    out outcome out' h0 hcalls i hi
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  obtain ⟨htick, hrecv⟩ := h inst hb ho hd hp hj config arenas now restored s0 hs0 n st _ _ h0 hc i hi
  refine ⟨fun hk hdn => ?_, fun hk x hx => ?_⟩
  · exact htick (ms i) (by simp [hk]) (by simp [hk, hdn])
  · exact hrecv (payload i) (iface i) (out i) (outcome i) (out' i) (by simp [hk]) (by simp [hk])
      x hx

/-- The server's SHOULDs, stated against the RFC spec alone: in every run
of the translated server from `Server::new`, on every configuration it
accepts and every lawful memory, every `tick` that reports `true` lets go
of the offers that timed out (`Dhcp.OfferReclaimShould`), and every reply
keeps the administrator's order of the address lists and static routes
selected for the client (`Dhcp.PreferenceOrderShould`,
`Dhcp.StaticRouteOrderShould`). -/
theorem server_shoulds_rfc : srvShouldsRfc server.Server.tick :=
  rfc_of_shoulds (fun inst => DhcpServerShould.server_meets_shoulds inst)

end DhcpEngineRfc
