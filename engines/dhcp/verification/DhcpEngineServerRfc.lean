import DhcpEngineServerTop

/-! # The DHCP server's top theorem, as the RFC spec states it

`server_meets_rfc_rfc` is `DhcpServerTop.server_meets_rfc` with every view
of `DhcpEngineServerView` written out through the notations below, so that
its statement names only the translation (`FictionetEngineDhcp`), the RFC
spec (`rfc/dhcp`: `DhcpBehavior`, `DhcpProtoSpec`, `HostDefaults`), Aeneas,
Lean core and `core/verification` (`Machines.Storage.SliceLawful`). A run
is given as sequences indexed by the step: the state before each call, its
kind (`ticks i`: `tick`, else `receive`), its arguments (`ms`; `payload`,
`iface`, `out`) and its results (`done`; `outcome`, `out'`).

The notations are scoped (`open DhcpEngineRfc`), so that
`DhcpEngineServerCheck`'s refutation states the same statement
(`srvRunsRfc`) over the mutant `tick`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-! ## Octets and addresses (`DhcpServerView.oct`, `octs`, `ip`, `spanOf`, `durOf`) -/

scoped notation "srvOct " x:max => (⟨UScalar.bv x⟩ : UInt8)
scoped notation "srvOcts " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l
scoped notation "srvIp " x:max => (UInt32.ofNat (x).val : Dhcp.IPv4)
scoped notation "srvSpan " vs:max sp:max =>
  (srvOcts (((vs).drop (sp).start.val).take (sp).length.val))
scoped notation "srvDur " d:max =>
  ((fun x : fictionet_engine_dhcp.Duration =>
    match x with
    | fictionet_engine_dhcp.Duration.Seconds n => Dhcp.Duration.seconds n.val
    | fictionet_engine_dhcp.Duration.Infinity => Dhcp.Duration.infinity) d)

scoped notation "srvDurBytes " d:max =>
  ((fun x : fictionet_engine_dhcp.Duration =>
    match x with
    | fictionet_engine_dhcp.Duration.Seconds n => DhcpHostDefaults.wordBytes (srvIp n)
    | fictionet_engine_dhcp.Duration.Infinity => ([255, 255, 255, 255] : Dhcp.Bytes)) d)

/-! ## Configuration (`poolAt`, `subnetOf`, `networkOf`, `keySpanOf`, `codesHas`,
`ctxOf`, `poolTimerOf`, `specCfg`, `selfOf`) -/

scoped notation "srvPoolTimer " ps:max s:max code:max =>
  (match List.find? (fun p : server.config.Pool => srvIp p.network == (s)) (ps) with
   | some p =>
     if (code) = (58 : UInt8) then p.renewal_time.map (fun d => srvDurBytes d)
     else if (code) = (59 : UInt8) then p.rebinding_time.map (fun d => srvDurBytes d)
     else none
   | none => (none : Option Dhcp.Bytes))

scoped notation "srvPoolAt " ps:max a:max =>
  (List.find? (fun p : server.config.Pool => ((a) &&& srvIp p.mask) == srvIp p.network) (ps))
scoped notation "srvNetworkOf " ps:max i:max =>
  (((ps)[(i).val]?).map (fun p : server.config.Pool => srvIp p.network))
scoped notation "srvKeySpan " vs:max k:max =>
  ((fun ks : server.config.KeySpan =>
    match ks.kind with
    | server.config.KeyKind.ClientId => Dhcp.ClientKey.clientId (srvSpan vs ks.octets)
    | server.config.KeyKind.Hardware => Dhcp.ClientKey.hw (srvOct ks.htype) (srvSpan vs ks.octets)) k)
scoped notation "srvCodesHas " c:max code:max =>
  ((((c).val.getD ((code).toNat / 64) 0#u64).val >>> ((code).toNat % 64)) % 2 == 1)
scoped notation "srvCtx " h:max =>
  ({ ethernet := (h).ethernet
     tcpKeepalive := (h).tcp_keepalive
     routerDiscovery := (h).router_discovery
     multicast := (h).multicast
     keepaliveInterval :=
       if hk : 7200 ≤ (UInt32.ofNat (h).keepalive_interval_seconds.val).toNat
       then ⟨UInt32.ofNat (h).keepalive_interval_seconds.val, hk⟩ else ⟨7200, by decide⟩ } :
    DhcpHostDefaults.Context)

scoped notation "srvCfg " c:max =>
  ({ explicit := fun code =>
       ((c).explicit.val.find? (fun r : server.config.Param => srvOct r.code == code)).map
         (fun r : server.config.Param => srvSpan (c).values.val r.value)
     recognizesHostParameter := fun code => srvCodesHas (c).recognized code
     hostContext := srvCtx (c).host
     perClient := fun k code =>
       match k with
       | Dhcp.ClientKey.scoped s key =>
         ((c).clients.val.find? (fun r : server.config.ClientParam =>
             srvNetworkOf (c).pools.val r.pool == some s &&
             srvKeySpan (c).values.val r.key == key && srvOct r.code == code)).map
           (fun r : server.config.ClientParam => srvSpan (c).values.val r.value)
       | _ => none
     perClass := fun cls code =>
       ((c).classes.val.find? (fun r : server.config.ClassParam =>
           srvSpan (c).values.val r.class == cls && srvOct r.code == code)).map
         (fun r : server.config.ClassParam => srvSpan (c).values.val r.value)
     perSubnet := fun s code =>
       (((c).subnets.val.find? (fun r : server.config.SubnetParam =>
           srvNetworkOf (c).pools.val r.pool == some s && srvOct r.code == code)).map
         (fun r : server.config.SubnetParam => srvSpan (c).values.val r.value)) <|>
         srvPoolTimer (c).pools.val s code
     pool := fun net a => ∃ p ∈ (c).pools.val, srvIp p.network = net ∧ p.first.val ≤ a.toNat ∧
       a.toNat ≤ p.last.val
     subnetOf := fun a =>
       match srvPoolAt (c).pools.val a with
       | some p => srvIp p.network
       | none => a
     subnetMask := fun n =>
       match (c).pools.val.find? (fun p : server.config.Pool => srvIp p.network == n) with
       | some p => srvIp p.mask
       | none => 0xFFFFFFFF
     reachable := fun net a => ∃ p ∈ (c).pools.val, srvIp p.network = net ∧ srvIp p.server_address = a
     understandsClass := fun cls =>
       (c).classes.val.any (fun r : server.config.ClassParam => srvSpan (c).values.val r.class == cls)
     understandsVendor := fun _ => false
     canUnicast := fun _ hw =>
       match (c).unicast with
       | server.config.Unicast.Possible => hw.length == 6
       | server.config.Unicast.Impossible => false
     defaultLease := srvDur (c).default_lease
     authority := fun a => ∃ p, srvPoolAt (c).pools.val a = some p ∧
       p.authority = server.config.Authority.Extends
     declineProbation := (c).decline_probation_s.map (fun t : U64 => t.val) } : Dhcp.ServerConfig)

scoped notation "srvSelf " c:max =>
  (fun a : Dhcp.IPv4 => ∃ p ∈ (c).pools.val, srvIp p.server_address = a)

/-! ## State (`viewOf`, `keyOf`, `scopedOf`, `paramsOf`, `bindingOf`, `dbOf`, `nowOf`) -/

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
  ({ addr := srvIp (b).address
     expiry := (b).expires_s.map (fun t : U64 => t.val)
     t1 := none
     t2 := none
     params := srvParams (b).params
     released := match (b).state with
       | server.LeaseState.Released => true
       | server.LeaseState.Live => false } : Dhcp.Binding)

scoped notation "srvDb " inst:max s:max =>
  ({ binding := fun k =>
       (((srvView (inst).coreconvertAsRefSelf_BindingsSliceBindingInst (s).arenas.bindings).take
           (s).bindings_len.val).find? (fun b : server.Binding =>
             srvScoped (s).config.pools.val b.pool b.key == k)).map
         (fun b : server.Binding => srvBinding b)
     unavailable := fun a =>
       ∃ d ∈ (srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst (s).arenas.declined).take
           (s).declined_len.val, srvIp d.address = a
     offered := fun a =>
       (((srvView (inst).coreconvertAsRefSelf_OffersSliceOfferInst (s).arenas.offers).take
           (s).offers_len.val).find? (fun o : server.Offer => srvIp o.address == a)).map
         (fun o : server.Offer => srvScoped (s).config.pools.val o.pool o.key)
     declinedAt := fun a =>
       (((srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst (s).arenas.declined).take
           (s).declined_len.val).find? (fun d : server.Declined => srvIp d.address == a)).map
         (fun d : server.Declined => d.at_s.val) } : Dhcp.ServerDb)

scoped notation "srvNow " s:max => ((s).now_ms.val / 1000)

/-! ## Messages (`msgOf`, `sendOf`, `destOf`, `replyOf`) -/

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
  ({ srcIp := some (srvIp (d).source)
     dstIp := srvIp (d).destination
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

/-! ## Refusals (`outside`, `poolCount`, `Refusal`) -/

scoped notation "srvOutside " ps:max a:max =>
  (!(ps).any (fun p : server.config.Pool =>
    decide (p.first.val ≤ (a).toNat ∧ (a).toNat ≤ p.last.val)))
scoped notation "srvPoolCount " ps:max =>
  (min (((ps).map (fun p : server.config.Pool => p.last.val + 1 - p.first.val)).sum) (2 ^ 32))

/-- Why `receive` may refuse a datagram: a reply buffer under 548 octets; a
payload the spec does not read as a DHCP message, or reads with 'op' against
its type (RFC 2131 section 3); a DHCPINFORM whose client identifier is
longer than `client_id_bytes_max`; or a DHCPDECLINE naming this server of an
address no pool leases and not marked yet, when the declined arena has no
more rows than one per pool address and one per such address marked. -/
scoped notation "srvRefusal " inst:max config:max s:max payload:max out:max =>
  ((out).val.length < 548 ∨
    (∃ e, Dhcp.decode (srvOcts (payload).val) = .error e) ∨
    (∃ rd, Dhcp.decode (srvOcts (payload).val) = .ok rd ∧
      Dhcp.Deviation.opMismatch ∈ rd.deviations) ∨
    ((srvMsg (srvOcts (payload).val)).op = .bootRequest ∧
      (srvMsg (srvOcts (payload).val)).msgType = some .inform ∧
      ∃ id, (srvMsg (srvOcts (payload).val)).opts 61 = some id ∧
        (config).client_id_bytes_max.val < id.length) ∨
    ((srvMsg (srvOcts (payload).val)).op = .bootRequest ∧
      (srvMsg (srvOcts (payload).val)).msgType = some .decline ∧
      (∃ sid, (srvMsg (srvOcts (payload).val)).serverId = some sid ∧ (srvSelf config) sid) ∧
      ∃ a, (srvMsg (srvOcts (payload).val)).requestedIp = some a ∧
        srvOutside (config).pools.val a = true ∧
        ¬ (srvDb inst s).unavailable a ∧
        (srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst (s).arenas.declined).length ≤
          srvPoolCount (config).pools.val +
            ((srvView (inst).coreconvertAsRefSelf_DeclinedSliceDeclinedInst
                (s).arenas.declined).take (s).declined_len.val).countP
              (fun d : server.Declined => srvOutside (config).pools.val (srvIp d.address))))

/-! ## The statement -/

/-- Every run of the server whose `tick` is `tick`, from `Server::new`, on
every configuration and every lawful memory, is a trace `Dhcp.ServerRunOk`
allows, and it refuses a datagram (no step of the trace) only for a
`srvRefusal`. -/
scoped notation "srvRunsRfc " tick:max =>
  ∀ {M B O D J : Type} (inst : server.Memory M B O D J),
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
        inst.coreconvertAsMutSelf_OffersSliceOfferInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        inst.coreconvertAsMutSelf_JoinedSliceU8Inst →
    ∀ (config : server.config.Config) (arenas : server.Arenas M B O D J) (now : U64)
      (restored : server.Restored) (s0 : server.Server M B O D J),
      server.Server.new inst config arenas now restored = ok (some s0) →
      ∀ (n : Nat) (st : Nat → server.Server M B O D J) (ticks : Nat → Bool) (ms : Nat → U64)
        (done : Nat → Bool) (payload : Nat → Slice U8) (iface : Nat → U32)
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
                  Dhcp.ServerRunEvent.recv (srvIp (iface i)) (srvMsg (srvOcts (payload i).val))
                    (srvReply (srvMsg (srvOcts (payload i).val)) o (out' i)),
                  srvDb inst (st (i + 1))⟩ : Dhcp.ServerRunStep)))

/-- `viewOf` is `srvView`. -/
theorem view_eq {X T : Type} (r : core.convert.AsRef X (Slice T)) (x : X) :
    DhcpServerView.viewOf r x = srvView r x := rfl

/-- `dbOf` is `srvDb`. -/
theorem db_eq {M B O D J : Type} (inst : server.Memory M B O D J) (s : server.Server M B O D J) :
    DhcpServerView.dbOf inst s = srvDb inst s := by
  rfl

/-- `MeetsRfc` for every memory is the written-out statement. -/
theorem rfc_of_meets (h : ∀ {M B O D J : Type} (inst : server.Memory M B O D J),
    DhcpServerView.MeetsRfc inst) : srvRunsRfc server.Server.tick := by
  intro M B O D J inst hb ho hd hj config arenas now restored s0 hs0 n st ticks ms done payload
    iface out outcome out' h0 hcalls
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  obtain ⟨hrun, hrefs⟩ := h inst hb ho hd hj config arenas now restored s0 hs0 n st _ _ h0 hc
  refine ⟨fun i hi hk ho => ?_, ?_⟩
  · have hr := hrefs i hi (payload i) (iface i) (out i) (out' i) (by simp [hk]) (by simp [hk, ho])
    exact hr
  unfold DhcpServerView.traceOf at hrun
  refine (congrArg (Dhcp.ServerRunOk _ _) ?_).mp hrun
  congr 1
  funext i
  dsimp only
  cases ticks i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases outcome i <;> (simp only [DhcpServerView.stepOf, db_eq]; try rfl)
  · simp only [↓reduceIte]
    cases done i <;> rfl

/-- The server's top theorem, stated against the RFC spec alone: every run
of the translated server from `Server::new`, on every configuration it
accepts and every lawful memory, is a trace `Dhcp.ServerRunOk` allows. -/
theorem server_meets_rfc_rfc : srvRunsRfc server.Server.tick :=
  rfc_of_meets (fun inst => DhcpServerTop.server_meets_rfc inst)

#print axioms server_meets_rfc_rfc

end DhcpEngineRfc
