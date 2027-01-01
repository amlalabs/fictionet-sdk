import FictionetEngineDhcp
import DhcpRfc
import DhcpBehavior
import StorageLaws

/-! # What a run of the DHCP server is, and what it must meet

A run begins with a server that `Builder::build_in` made of the program's
settings (`crates/engines/dhcp/src/server/builder.rs`), and goes on with calls
of `step` and `receive`. Each notation here reads the settings the program
gave, the state of the server or a message as the RFC spec states it
(`rfc/dhcp`: `DhcpBehavior`, `DhcpProtoSpec`, `HostDefaults`), so a statement
names only the translation (`FictionetEngineDhcp`), the RFC spec, Aeneas, Lean
core and `core/verification` (`Machines.Storage.SliceLawful`).

The statements take the calls as parameters, so that the refutations state them
over a wrong `step` or `receive`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-! ## Octets, addresses and spans of time -/

scoped notation "srvOct " x:max => (⟨UScalar.bv x⟩ : UInt8)
scoped notation "srvOcts " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l
scoped notation "srvIp " x:max => (UInt32.ofNat (x).val : Dhcp.IPv4)
scoped notation "srvAddr " x:max => srvIp (core.num.U32.from_be_bytes (x).octets)
scoped notation "srvNum " x:max => UScalar.val (core.num.U32.from_be_bytes (x).octets)

/-- A lease of the settings, `none` one without end, in whole seconds: a part of one counts as a
whole one. -/
scoped notation "srvLease " l:max =>
  (match l with
   | some (span : setup.TimeSpan) =>
     Dhcp.Duration.seconds (span.seconds.val + if span.nanoseconds.val = 0 then 0 else 1)
   | none => Dhcp.Duration.infinity)

/-! ## The settings -/

/-- The mask of a pool: as many ones as its prefix is long. -/
scoped notation "srvMask " p:max =>
  UInt32.ofNat (2 ^ 32 - 2 ^ (32 - (p).network.length.val))

/-- The subnet of a pool: the address of its prefix under the mask. The builder
refuses an IPv6 one. -/
scoped notation "srvSubnet " p:max =>
  ((match (p).network.address with
    | .V4 octets => (srvIp (core.num.U32.from_be_bytes octets)) &&& srvMask p
    | .V6 _ => 0) : Dhcp.IPv4)

/-- The first pool whose subnet holds `a`. -/
scoped notation "srvPoolAt " ps:max a:max =>
  (List.find? (fun p : server.setup.Pool => ((a) &&& srvMask p) == srvSubnet p) (ps))

/-- The subnet of pool `i`, none past the list. -/
scoped notation "srvNetworkOf " ps:max i:max =>
  (((ps)[(i).val]?).map (fun p : server.setup.Pool => srvSubnet p))

/-- Pool `p` leases `a`: `first` to `last`. -/
scoped notation "srvLeases " p:max a:max =>
  (srvNum (p).first ≤ (a).toNat ∧ (a).toNat ≤ srvNum (p).last)

/-- A client that a setting names. -/
scoped notation "srvClient " k:max =>
  ((match k with
    | .Id octets => Dhcp.ClientKey.clientId (srvOcts octets.val)
    | .Hardware (.Ethernet octets) => Dhcp.ClientKey.hw 1 (srvOcts octets.val)
    | .Hardware (.Other kind octets) => Dhcp.ClientKey.hw (srvOct kind) (srvOcts octets.val)) :
    Dhcp.ClientKey)

/-- The Host Requirements context: what the host can do and its TCP keepalive
interval, two hours when it is shorter, which the builder refuses. -/
scoped notation "srvHost " h:max =>
  ({ ethernet := (h).ethernet
     tcpKeepalive := (h).tcp_keepalive
     routerDiscovery := (h).router_discovery
     multicast := (h).multicast
     keepaliveInterval :=
       if hk : 7200 ≤ (UInt32.ofNat (h).keepalive_interval_seconds.val).toNat
       then ⟨UInt32.ofNat (h).keepalive_interval_seconds.val, hk⟩ else ⟨7200, by decide⟩ } :
    DhcpHostDefaults.Context)

/-- The settings as the spec's configuration. The first row of a code counts, in
each list, and for the subnet mask no row gives the pool's own. -/
scoped notation "srvCfg " c:max =>
  ({ explicit := fun code =>
       ((c).parameters.val.find? (fun r : server.setup.Param => srvOct r.code == code)).map
         (fun r : server.setup.Param => srvOcts r.value.val)
     recognizesHostParameter := fun code => (c).recognized.val.any (fun x : U8 => srvOct x == code)
     hostContext := srvHost (c).host
     perClient := fun k code =>
       match k with
       | Dhcp.ClientKey.scoped s key =>
         ((c).client_parameters.val.find? (fun r : server.setup.ClientParam =>
             srvNetworkOf (c).pools.val r.pool == some s &&
             srvClient r.client == key && srvOct r.code == code)).map
           (fun r : server.setup.ClientParam => srvOcts r.value.val)
       | _ => none
     perClass := fun cls code =>
       ((c).class_parameters.val.find? (fun r : server.setup.ClassParam =>
           srvOcts r.class.val == cls && srvOct r.code == code)).map
         (fun r : server.setup.ClassParam => srvOcts r.value.val)
     perSubnet := fun s code =>
       ((c).subnet_parameters.val.find? (fun r : server.setup.SubnetParam =>
           srvNetworkOf (c).pools.val r.pool == some s && srvOct r.code == code)).map
         (fun r : server.setup.SubnetParam => srvOcts r.value.val) <|>
       if code == 1 then
         ((c).pools.val.find? (fun p : server.setup.Pool => srvSubnet p == s)).map
           (fun p : server.setup.Pool => DhcpHostDefaults.wordBytes (srvMask p))
       else none
     pool := fun net a => ∃ p ∈ (c).pools.val, srvSubnet p = net ∧ srvLeases p a
     subnetOf := fun a =>
       match srvPoolAt (c).pools.val a with
       | some p => srvSubnet p
       | none => a
     subnetMask := fun n =>
       match (c).pools.val.find? (fun p : server.setup.Pool => srvSubnet p == n) with
       | some p => srvMask p
       | none => 0xFFFFFFFF
     reachable := fun net a =>
       ∃ p ∈ (c).pools.val, srvSubnet p = net ∧ srvAddr p.server_address = a
     understandsClass := fun cls =>
       (c).class_parameters.val.any (fun r : server.setup.ClassParam => srvOcts r.class.val == cls)
     understandsVendor := fun _ => false
     canUnicast := fun _ hw => (c).unicasts_unconfigured && hw.length == 6
     defaultLease := srvLease (c).default_lease
     authority := fun a => ∃ p, srvPoolAt (c).pools.val a = some p ∧
       p.authority = server.config.Authority.Extends
     declineProbation := (c).decline_probation.map (fun t : setup.TimeSpan =>
       t.seconds.val + if t.nanoseconds.val = 0 then 0 else 1) } : Dhcp.ServerConfig)

/-- The server's own addresses (RFC 2131 section 4.1). -/
scoped notation "srvSelf " c:max =>
  (fun a : Dhcp.IPv4 => ∃ p ∈ (c).pools.val, srvAddr p.server_address = a)

/-! ## State -/

scoped notation "srvView " r:max x:max =>
  ((fun (X T : Type) (rr : core.convert.AsRef X (Slice T)) (xx : X) =>
    (match (core.convert.AsRef.as_ref rr xx).match with
     | .ok sl => sl.val
     | _ => [] : List T)) _ _ (r) (x))
scoped notation "srvKey " k:max =>
  ((fun kk : server.Key =>
    match kk.kind with
    | server.config.KeyKind.ClientId =>
      Dhcp.ClientKey.clientId (srvOcts (kk.octets.val.take kk.length.val))
    | server.config.KeyKind.Hardware =>
      Dhcp.ClientKey.hw (srvOct kk.htype) (srvOcts (kk.octets.val.take kk.length.val))) k)
scoped notation "srvScoped " ps:max pool:max k:max =>
  (Dhcp.ClientKey.scoped ((srvNetworkOf ps pool).getD 0) (srvKey k))
scoped notation "srvParams " p:max =>
  (fun code : UInt8 =>
    (((p).entries.val.take (p).count.val).find? (fun e : server.Stored => srvOct e.code == code)).map
      (fun e : server.Stored => srvOcts (((p).octets.val.drop e.start.val).take e.length.val)))
scoped notation "srvBinding " b:max =>
  ({ addr := srvAddr (b).address
     expiry := (b).expires_s.map (fun t : U64 => t.val)
     t1 := none
     t2 := none
     params := srvParams (b).params
     released := match (b).state with
       | server.LeaseState.Released => true
       | server.LeaseState.Live => false } : Dhcp.Binding)

/-- The server's tables as the spec's database. `ps` are the pools of its
settings, which the rows name by number. -/
scoped notation "srvDb " inst:max ps:max s:max =>
  ({ binding := fun k =>
       (((srvView (inst).coreconvertAsRefSelf_BindingsSliceBindingInst (s).state.bindings).take
           (s).state.bindings_len.val).find? (fun b : server.Binding =>
             srvScoped ps b.pool b.key == k)).map
         (fun b : server.Binding => srvBinding b)
     unavailable := fun a =>
       ∃ d ∈ (srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst (s).state.declined).take
           (s).state.declined_len.val, srvAddr d.address = a
     offered := fun a =>
       (((srvView (inst).coreconvertAsRefSelf_OffersSliceOfferInst (s).state.offers).take
           (s).state.offers_len.val).find? (fun o : server.Offer => srvAddr o.address == a)).map
         (fun o : server.Offer => srvScoped ps o.pool o.key)
     declinedAt := fun a =>
       (((srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst (s).state.declined).take
           (s).state.declined_len.val).find? (fun d : server.Declined =>
             srvAddr d.address == a)).map
         (fun d : server.Declined => d.at_s.val) } : Dhcp.ServerDb)

scoped notation "srvNow " s:max => ((s).state.now_ms.val / 1000)

/-! ## Messages -/

scoped notation "srvMsg " b:max =>
  (match Dhcp.decode (b) with
   | .ok rd => rd.msg
   | .error _ => Dhcp.Examples.discoverMessage)
scoped notation "srvSend " req:max m:max =>
  (match (req).msgType, (m).msgType with
   | some .discover, _ => Dhcp.ServerSend.offer (req)
   | some .inform, _ => Dhcp.ServerSend.ackInform (req)
   | _, some .nak => Dhcp.ServerSend.nak (req)
   | _, _ => Dhcp.ServerSend.ackRequest (req))
scoped notation "srvDest " d:max =>
  ({ srcIp := some (srvAddr (d).source)
     dstIp := srvAddr (d).destination
     dstPort := (d).port.val
     linkBroadcast := match (d).link with
       | server.Link.Broadcast => true
       | _ => false
     linkDst := match (d).link with
       | server.Link.Hardware n a => some (srvOcts (a.val.take n.val))
       | _ => none } : Dhcp.Dest)
scoped notation "srvReply " req:max o:max out:max =>
  (let send := fun (n : Usize) (d : server.Dest) =>
     let b := srvOcts ((out).val.take n.val)
     some (srvSend req (srvMsg b), srvMsg b, b, srvDest d)
   match (o) with
   | server.Outcome.Reply n d => send n d
   | server.Outcome.Commit _ n d => send n d
   | _ => none)

/-! ## Refusals -/

scoped notation "srvOutside " ps:max a:max =>
  (!(ps).any (fun p : server.setup.Pool => decide (srvLeases p a)))
scoped notation "srvPoolCount " ps:max =>
  (min (((ps).map (fun p : server.setup.Pool => srvNum p.last + 1 - srvNum p.first)).sum) (2 ^ 32))

/-- Why `receive` may refuse a datagram: a reply buffer under 548 octets; a
payload the spec does not read as a DHCP message, or reads with 'op' against
its type (RFC 2131 section 3); a DHCPINFORM whose client identifier is longer
than `client_id_bytes`; or a DHCPDECLINE naming this server of an address that
no pool leases and that is not marked yet, when the table of declined addresses
has no more rows than one per pool address and one per such address marked. -/
scoped notation "srvRefusal " inst:max c:max s:max payload:max out:max =>
  ((out).val.length < 548 ∨
    (∃ e, Dhcp.decode (srvOcts (payload).val) = .error e) ∨
    (∃ rd, Dhcp.decode (srvOcts (payload).val) = .ok rd ∧
      Dhcp.Deviation.opMismatch ∈ rd.deviations) ∨
    ((srvMsg (srvOcts (payload).val)).op = .bootRequest ∧
      (srvMsg (srvOcts (payload).val)).msgType = some .inform ∧
      ∃ id, (srvMsg (srvOcts (payload).val)).opts 61 = some id ∧
        (c).client_id_bytes.val < id.length) ∨
    ((srvMsg (srvOcts (payload).val)).op = .bootRequest ∧
      (srvMsg (srvOcts (payload).val)).msgType = some .decline ∧
      (∃ sid, (srvMsg (srvOcts (payload).val)).serverId = some sid ∧ (srvSelf c) sid) ∧
      ∃ a, (srvMsg (srvOcts (payload).val)).requestedIp = some a ∧
        srvOutside (c).pools.val a = true ∧
        ¬ (srvDb inst (c).pools.val s).unavailable a ∧
        (srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst (s).state.declined).length ≤
          srvPoolCount (c).pools.val +
            ((srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst
                (s).state.declined).take (s).state.declined_len.val).countP
              (fun d : server.Declined => srvOutside (c).pools.val (srvAddr d.address))))

/-! ## Runs -/

/-- Memory that hands out the same tables each time and keeps what is written to
them. -/
scoped notation "srvLawful " inst:max =>
  (Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_BindingsSliceBindingInst
      (inst).coreconvertAsMutSelf_BindingsSliceBindingInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_OffersSliceOfferInst
      (inst).coreconvertAsMutSelf_OffersSliceOfferInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      (inst).coreconvertAsMutSelf_DeclinedSliceDeclinedInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_PlacesSlicePlaceInst
      (inst).coreconvertAsMutSelf_PlacesSlicePlaceInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_JoinedSliceU8Inst
      (inst).coreconvertAsMutSelf_JoinedSliceU8Inst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_PoolsSlicePoolRowInst
      (inst).coreconvertAsMutSelf_PoolsSlicePoolRowInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_ValuesSliceU8Inst
      (inst).coreconvertAsMutSelf_ValuesSliceU8Inst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_ParametersSliceParamRowInst
      (inst).coreconvertAsMutSelf_ParametersSliceParamRowInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_ClientParametersSliceClientParamRowInst
      (inst).coreconvertAsMutSelf_ClientParametersSliceClientParamRowInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_ClassParametersSliceClassParamRowInst
      (inst).coreconvertAsMutSelf_ClassParametersSliceClassParamRowInst ∧
    Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_SubnetParametersSliceSubnetParamRowInst
      (inst).coreconvertAsMutSelf_SubnetParametersSliceSubnetParamRowInst)

/-- `holds` of every run from `Builder::build_in`, whatever the settings and
the lawful memory: `n` calls, `st i` the server before call `i`, a `step` to
`time i` where `ticks i` and else a `receive`. -/
scoped macro "srvRuns " step:term:max ppSpace receive:term:max " | " c:ident inst:ident n:ident
    st:ident ticks:ident done:ident payload:ident iface:ident out:ident outcome:ident out':ident
    " => " holds:term : term =>
  `(∀ {A M B O D Pl J Po Va Pa Cl Cs Su : Type}
      ($inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su), srvLawful $inst →
      ∀ (b : server.builder.Builder A) (now : fictionet_core.Time)
        (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su)
        (s0 : server.Server M B O D Pl J Po Va Pa Cl Cs Su),
        server.builder.Builder.build_in $inst b now arenas = ok (.Ok s0) →
        ∀ ($n : Nat) ($st : Nat → server.Server M B O D Pl J Po Va Pa Cl Cs Su)
          ($ticks : Nat → Bool) (time : Nat → fictionet_core.Time) ($done : Nat → Bool)
          ($payload : Nat → Slice U8) ($iface : Nat → core.net.ip_addr.Ipv4Addr)
          ($out : Nat → Slice U8) ($outcome : Nat → server.Outcome) ($out' : Nat → Slice U8),
          $st 0 = s0 →
          (∀ i < $n, if $ticks i then ($step) $inst ($st i) (time i) = ok ($done i, $st (i + 1))
            else ($receive) $inst ($st i) ($payload i) ($iface i) ($out i) =
              ok ($outcome i, $st (i + 1), $out' i)) →
          let $c := b.settings
          $holds)

/-- The spec's trace of a run: a step of the spec for each `step` that reports `true` and for
each datagram that is not refused. -/
scoped notation "srvTrace " c:max inst:max n:max st:max ticks:max done:max payload:max iface:max
    outcome:max out':max =>
  ((List.range n).filterMap (fun i =>
    if ticks i then
      if done i then
        some (⟨srvNow (st (i + 1)), srvDb inst (c).pools.val (st i), Dhcp.ServerRunEvent.tick,
          srvDb inst (c).pools.val (st (i + 1))⟩ : Dhcp.ServerRunStep)
      else none
    else
      match outcome i with
      | server.Outcome.Refused => none
      | o =>
        some (⟨srvNow (st i), srvDb inst (c).pools.val (st i),
          Dhcp.ServerRunEvent.recv (srvAddr (iface i)) (srvMsg (srvOcts (payload i).val))
            (srvReply (srvMsg (srvOcts (payload i).val)) o (out' i)),
          srvDb inst (c).pools.val (st (i + 1))⟩ : Dhcp.ServerRunStep)))

/-! ## The statements -/

/-- The trace of every run is one that `Dhcp.ServerRunOk` allows, and a datagram
is refused, which is no step of the trace, only for a `srvRefusal`. -/
scoped notation "srvRunsRfc " step:max =>
  srvRuns step server.Server.receive
    | c inst n st ticks done payload iface out outcome out' =>
    (∀ i < n, ticks i = false → outcome i = server.Outcome.Refused →
      srvRefusal inst c (st i) (payload i) (out i)) ∧
    Dhcp.ServerRunOk (srvSelf c) (srvCfg c)
      (srvTrace c inst n st ticks done payload iface outcome out')

/-- As `srvRunsRfc`, and from the server a run ends with every `step` and every
`receive` returns: the translation's `fail` is a Rust panic. -/
scoped notation "srvRunsTotal " step:max =>
  srvRuns step server.Server.receive
    | c inst n st ticks done payload iface out outcome out' =>
    (∀ i < n, ticks i = false → outcome i = server.Outcome.Refused →
      srvRefusal inst c (st i) (payload i) (out i)) ∧
    Dhcp.ServerRunOk (srvSelf c) (srvCfg c)
      (srvTrace c inst n st ticks done payload iface outcome out') ∧
    (∀ time, ∃ r, (step) inst (st n) time = ok r) ∧
    ∀ payload iface out, ∃ r, server.Server.receive inst (st n) payload iface out = ok r

/-- The typed value of the value that `want` selects for code `c`. -/
scoped notation "srvSelValue " want:max c:max =>
  (match (want) (c), Dhcp.kindOf (c) with
   | some v, some k => Dhcp.Kind.decode k v
   | _, _ => none)

/-- Of every run: a `step` that reports `true` lets go of each offer whose hold
has ended (RFC 2131 sections 3.1 and 4.3.2), and a reply keeps the order of the
address lists and the static routes that the rules of RFC 2131 section 4.3.1
select for the client (RFC 2132 sections 3.5 to 3.13, 5.8 and 8). -/
scoped notation "srvShouldsRfc " step:max =>
  srvRuns step server.Server.receive
    | c inst n st ticks done payload iface out outcome out' =>
    ∀ i < n,
      (ticks i = true → done i = true →
        Dhcp.OfferReclaimShould
          (fun a => ∀ o ∈ (srvView (inst).coreconvertAsRefSelf_OffersSliceOfferInst
              (st i).state.offers).take (st i).state.offers_len.val,
            srvAddr o.address = a → o.held_until_ms.val ≤ (st (i + 1)).state.now_ms.val)
          (srvDb inst (c).pools.val (st (i + 1)))) ∧
      (ticks i = false →
        ∀ x, srvReply (srvMsg (srvOcts (payload i).val)) (outcome i) (out' i) = some x →
          ∃ want, Dhcp.ServerConfig.SelectOk (srvCfg c)
              (match x.1 with
               | Dhcp.ServerSend.ackInform _ => none
               | _ => (srvDb inst (c).pools.val (st i)).binding
                   ((srvCfg c).key (srvMsg (srvOcts (payload i).val)) (srvAddr (iface i))))
              (Dhcp.netOf (srvMsg (srvOcts (payload i).val)) (srvAddr (iface i)))
              (srvMsg (srvOcts (payload i).val)) want ∧
            Dhcp.PreferenceOrderShould
              (fun code => match srvSelValue want code with
                | some (Dhcp.Value.addrs l) => l
                | _ => [])
              x.2.1 ∧
            Dhcp.StaticRouteOrderShould
              (match srvSelValue want (33 : UInt8) with
               | some (Dhcp.Value.addrPairs l) => l
               | _ => [])
              x.2.1)

/-- Of every run: the rule `rule` holds on its trace. -/
scoped notation "srvRunRule " rule:max receive:max =>
  srvRuns server.Server.step receive
    | c inst n st ticks done payload iface out outcome out' =>
    (rule) (srvSelf c) (srvCfg c) (srvTrace c inst n st ticks done payload iface outcome out')

/-- Every reply meets RFC 2131's SHOULDs on it (`Dhcp.ServerRunSendShould`). -/
scoped notation "srvSendRfc " receive:max => srvRunRule Dhcp.ServerRunSendShould receive

/-- Every DHCPOFFER, and every DHCPACK to a DHCPREQUEST, carries T1 and T2
wherever a reply can (`Dhcp.ServerRunTimersBoth`). -/
scoped notation "srvBothRfc " receive:max => srvRunRule Dhcp.ServerRunTimersBoth receive

/-- Every reply gives a client's vendor-specific information in option 43 alone
(RFC 2132 section 9.13), encapsulated when the settings say that the option holds
several items (section 8.4). An option carries such information when RFC 2132
does not define it and the settings have a value of it for the client's class. -/
scoped notation "srvVendorRfc " receive:max =>
  srvRuns server.Server.step receive
    | c inst n st ticks done payload iface out outcome out' =>
    List.Forall (fun r : Dhcp.ServerRunStep =>
        match r.ev with
        | Dhcp.ServerRunEvent.recv _ req (some x) =>
          Dhcp.VendorReplyShould (fun code => (Dhcp.kindOf code).isNone &&
              (req.opts 60).any (fun cls => ((srvCfg c).perClass cls code).isSome)) x.2.1 ∧
            Dhcp.VendorEncapsulationShould (c).several_vendor_items x.2.1
        | _ => True)
      (srvTrace c inst n st ticks done payload iface outcome out')

end DhcpEngineRfc
