import UdpLayer.Inv.Sim
/-! # The UDP layer in the call form

The top theorem of `layers/udp` (`udp_meets_rfc`): the translated UDP layer
(`FictionetLayerUdp`) meets `rfc/udp` (`Udp.Host.form`) in the call form
(`Machines.Calls.MeetsRfc`), from any state built by the translated constructor
`Udp.new`, for every lawful storage instance (`Machines.Storage.SliceLawful`,
`Machines.Storage.RowsLawful`), with an API admitting every call
(`admits := fun _ _ => True`), the shared reading `Udp.Host.udpReading`,
and `backUp := fun _ _ => True` (any upper-layer refusal of an asynchronous
upcall is handled by `Takes.refused`).

* `pads_nothing`: UDP's header answers no least length beyond its own, in
  every state (`Calls.PadsNothing`), which the joins need of every layer
  above the link. UDP takes no unit from above through the trait (its
  request is core's `NoUnit`, which has no value), so it never answers a
  header at all.
* `udp_meets_rfc`: `Machines.Calls.MeetsRfc` against `Udp.Host.form` with
  bound `Udp.maxLength`, passing both `#rfc_acceptance` and `#stack_shape`
  (Checks B and C). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerTop

/-- UDP pads nothing behind it: no request reaches its `header`. -/
theorem pads_nothing {X M P R AD : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap) (Pr : Udp X M P R AD → Prop) :
    PadsNothing
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩) Pr :=
  fun _ rq _ _ _ => nomatch rq

#print axioms pads_nothing

/-! ## Bridge lemmas between `RfcFormUdpReading` and `UdpLayerSim` -/

private theorem udpOcts_eq (l : List U8) : Udp.Host.udpOcts l = octs l := rfl

private theorem udpAddrOcts_eq (a : fictionet_core.addresses.Address) :
    Udp.Host.udpAddrOcts a = addrOcts a := by cases a <;> rfl

private theorem udpToAddress_eq (a : fictionet_core.addresses.Address) :
    Udp.Host.udpToAddress a = toAddress a := by cases a <;> rfl

private theorem udpRemoteOf_eq (r : Option (fictionet_core.addresses.Address × U16)) :
    Udp.Host.udpRemoteOf r = remoteOf r := by rcases r with _ | ⟨_ | _, _⟩ <;> rfl

private theorem udpPortOfRec_eq (p : fictionet_interface_datagrams_with_ports.ReceivePort) :
    Udp.Host.udpPortOfRec p = portOfRec p := by
  rcases p with ⟨_ | ⟨_⟩ | ⟨_⟩, _, _ | ⟨_ | _, _⟩⟩ <;> rfl

private theorem udpHandlePort_eq (ups : List Up') (hd : Usize) :
    Udp.Host.udpHandlePort ups hd = handlePort ups hd := by
  unfold Udp.Host.udpHandlePort handlePort
  have hfn : ∀ (acc : Udp.Host.ReceivePort) (t : Up'),
      (match t with
        | .answer (some (.Bound (.Bound p) (some h')), _) =>
            if h' = hd then Udp.Host.udpPortOfRec p else acc
        | .answer (some (.Closed h'), _) =>
            if h' = hd then Udp.Host.udpNullPort else acc
        | _ => acc) =
      (match t with
        | .answer (some (.Bound (.Bound p) (some h')), _) =>
            if h' = hd then portOfRec p else acc
        | .answer (some (.Closed h'), _) =>
            if h' = hd then nullPort else acc
        | _ => acc) := by
    intro acc t
    cases t with
    | answer a =>
      rcases a with ⟨_ | x, _⟩
      · rfl
      · cases x with
        | Bound o h =>
          cases o with
          | Bound p =>
            cases h with
            | none => rfl
            | some h' => simp only [udpPortOfRec_eq]
          | Refused _ => rfl
        | Closed _ => rfl
        | _ => rfl
    | _ => rfl
  have hfold : ∀ (init : Udp.Host.ReceivePort) (l : List Up'),
      l.foldl (fun acc t =>
        match t with
        | .answer (some (.Bound (.Bound p) (some h')), _) =>
            if h' = hd then Udp.Host.udpPortOfRec p else acc
        | .answer (some (.Closed h'), _) =>
            if h' = hd then Udp.Host.udpNullPort else acc
        | _ => acc) init =
      l.foldl (fun acc t =>
        match t with
        | .answer (some (.Bound (.Bound p) (some h')), _) =>
            if h' = hd then portOfRec p else acc
        | .answer (some (.Closed h'), _) =>
            if h' = hd then nullPort else acc
        | _ => acc) init := by
    intro init l
    induction l generalizing init with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.foldl_cons, hfn]
  exact hfold Udp.Host.udpNullPort ups

private theorem udpIpPair_eq (s d : fictionet_core.addresses.Address) :
    Udp.Host.udpIpPair s d = ipPair s d := by cases s <;> cases d <;> rfl

private theorem udpIcmpOf_eq (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    Udp.Host.udpIcmpOf e = icmpOf e := by
  rcases e with ⟨⟨s, d, hl, fh, hdr, sd, bs⟩, pr, oh, q, m⟩
  cases s <;> cases d <;> (rcases sd with _ | ⟨_⟩ | ⟨_⟩ <;> rfl)

private theorem udpErroredOf_eq (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Udp.Host.udpErroredOf e = erroredOf e := rfl

private theorem udpArrivalOf_eq (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    Udp.Host.udpArrivalOf dg = arrivalOf dg := rfl

private theorem udpPathNoticeOf_eq (pn : fictionet_interface_datagrams.PathNotice) :
    Udp.Host.udpPathNoticeOf pn = pathNoticeOf pn := by
  rcases pn with ⟨_ | _, _ | _, _, _⟩ <;> rfl

private theorem udpIpRefusalOf_eq (f : Nr) :
    Udp.Host.udpIpRefusalOf f = ipSendRefusalOf f := by cases f <;> rfl

private theorem udpSendRefusalOf_eq (r : fictionet_interface_datagrams_with_ports.SendRefusal) :
    Udp.Host.udpSendRefusalOf r = udpSendRefusalOf r := by cases r <;> rfl

private theorem udpReading_below_eq (ds : List (Item Rd Rf)) (b : Took Bl Nr) :
    Udp.Host.udpReading.below ds b = belowOf b := by
  cases b with
  | never f => exact congrArg Udp.Host.FromIp.sendError (udpIpRefusalOf_eq f)
  | record r =>
    cases r with
    | Upward u =>
      cases u with
      | Transport _ dg =>
        rcases hh : dg.specific <;> simp [Udp.Host.udpReading, belowOf, hh, udpArrivalOf_eq dg]
      | Error _ e => exact congrArg Udp.Host.FromIp.icmp (udpErroredOf_eq e)
    | ProbeDue _ pn => exact congrArg Udp.Host.FromIp.probeDue (udpPathNoticeOf_eq pn)

private theorem udpReading_above_call_eq (ups : List Up') (qy : Qy) :
    Udp.Host.udpReading.above ups (.call qy) = callOf ups qy := by
  rcases qy with ⟨c, out⟩
  cases c with
  | Bind r =>
    rcases r with ⟨_ | ⟨_⟩ | ⟨_⟩, _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  | Close hd =>
    exact congrArg Udp.Host.Call.close (udpHandlePort_eq ups hd)
  | Receive hd =>
    exact congrArg (fun p => Udp.Host.Call.receive p (some out.length)) (udpHandlePort_eq ups hd)
  | Send r =>
    rcases r with ⟨sp, _ | ⟨_⟩ | ⟨_⟩, _ | _, dp, dt, opt, ttl, tos, df, co⟩ <;> rfl
  | Query q =>
    cases q with
    | SrcAddr r t => cases r <;> rfl
    | MaxSizes l r t => cases l <;> cases r <;> rfl
    | Advise p l r t => cases l <;> cases r <;> rfl
  | PermitBootstrap hd =>
    exact congrArg Udp.Host.Call.permitBootstrap (udpHandlePort_eq ups hd)
  | EndBootstrap hd =>
    exact congrArg Udp.Host.Call.endBootstrap (udpHandlePort_eq ups hd)

private theorem udpReading_up_iff (t : Up') (u : Udp.Host.Up Msg) :
    Udp.Host.udpReading.up t u ↔ upRel t u := by
  cases t with
  | record x =>
    cases x with
    | Icmp _ rp e => simp only [Udp.Host.udpReading, upRel, udpPortOfRec_eq, udpIcmpOf_eq]
    | IpResult _ sr =>
      cases sr with
      | Sent => simp [Udp.Host.udpReading, upRel]
      | Refused f => cases f <;> simp [Udp.Host.udpReading, upRel, Udp.Host.udpIpRefusalOf, ipSendRefusalOf]
    | Sent so =>
      cases so with
      | Sent _ _ => simp [Udp.Host.udpReading, upRel]
      | Refused r => simp only [Udp.Host.udpReading, upRel, udpSendRefusalOf_eq]
    | _ => simp [Udp.Host.udpReading, upRel]
  | never _ => simp [Udp.Host.udpReading, upRel]
  | answer a =>
    rcases a with ⟨_ | x, out⟩
    · simp [Udp.Host.udpReading, upRel, answerUp]
    · cases x with
      | Bound o h =>
        cases o with
        | Bound p => simp only [Udp.Host.udpReading, upRel, answerUp, outcomeOf, udpPortOfRec_eq]
        | Refused r => cases r <;> simp [Udp.Host.udpReading, upRel, answerUp, outcomeOf, Udp.Host.udpBindRefusalOf]
      | Closed _ => simp [Udp.Host.udpReading, upRel, answerUp]
      | Sent so =>
        cases so with
        | Sent o rep =>
          simp only [Udp.Host.udpReading, upRel, answerUp]
          cases o.destination <;> (rcases rep with _ | ⟨_⟩ | ⟨_⟩ <;> rfl)
        | Refused r => simp only [Udp.Host.udpReading, upRel, answerUp, udpSendRefusalOf_eq]
      | Reply r =>
        cases r with
        | SrcAddr l => rcases l with _ | ⟨_⟩ | ⟨_⟩ <;> simp [Udp.Host.udpReading, upRel, answerUp, replyOf, Udp.Host.udpToAddress, Udp.Host.udpOcts, toAddress]
        | MaxSizes _ _ => simp [Udp.Host.udpReading, upRel, answerUp, replyOf]
        | Advise _ l r _ => cases l <;> cases r <;> simp [Udp.Host.udpReading, upRel, answerUp, replyOf, Udp.Host.udpToAddress, Udp.Host.udpOcts, toAddress]
      | Received _ hl =>
        cases hl with
        | none => simp [Udp.Host.udpReading, upRel, answerUp]
        | some h =>
          simp only [Udp.Host.udpReading, upRel, answerUp, heldOf, udpPortOfRec_eq, udpIpPair_eq]
          rcases h.datagram.specific_destination with _ | ⟨_⟩ | ⟨_⟩ <;> rfl
      | ReceiveTooSmall _ _ => simp [Udp.Host.udpReading, upRel, answerUp]
      | Icmp _ _ _ => simp [Udp.Host.udpReading, upRel, answerUp]
      | IpResult _ _ => simp [Udp.Host.udpReading, upRel, answerUp]
      | Bootstrap _ o => cases o <;> simp [Udp.Host.udpReading, upRel, answerUp, bootstrapOf,
          Udp.Host.udpBootstrapOf]

private theorem udpReading_down_iff (d : Item Rd Rf) (o : Udp.Host.ToIp) :
    Udp.Host.udpReading.down d o ↔ downRel d o := by
  cases d with
  | unit rq oct =>
    cases o with
    | send s =>
      simp only [Udp.Host.udpReading, downRel]
      cases rq.source <;> cases rq.destination <;> rfl
    | _ => simp [Udp.Host.udpReading, downRel]
  | request rq =>
    cases o with
    | send s =>
      simp only [Udp.Host.udpReading, downRel]
      cases rq.source <;> cases rq.destination <;> rfl
    | _ => simp [Udp.Host.udpReading, downRel]
  | refusal pu =>
    cases o with
    | portUnreachable a => simp only [Udp.Host.udpReading, downRel, udpArrivalOf_eq]
    | _ => simp [Udp.Host.udpReading, downRel]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

private theorem kept_step {facts : Udp.Host.Facts}
    {l es : List (Udp.Host.Ev Msg)} {q q' : Udp.Host.Run}
    {h xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    (hr : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (k : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading l h)
    (hsteps : RunSteps facts q es q')
    (hb : es.flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading h xs)
    (ha : es.flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading h xs)
    (hu : List.Forall₂ Udp.Host.udpReading.up (ups xs) (es.flatMap Udp.Host.Ev.up))
    (hd : List.Forall₂ Udp.Host.udpReading.down (downs xs) (es.flatMap Udp.Host.Ev.down)) :
    Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ es) (h ++ xs) where
  allowed := ⟨q', runs_of_runSteps hr hsteps⟩
  below := by
    have kb : l.flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading [] h := k.below
    show (l ++ es).flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading [] (h ++ xs)
    rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hb]
  above := by
    have ka : l.flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading [] h := k.above
    show (l ++ es).flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading [] (h ++ xs)
    rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, ha]
  up := by
    show List.Forall₂ Udp.Host.udpReading.up (ups (h ++ xs)) ((l ++ es).flatMap Udp.Host.Ev.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append k.up hu
  down := by
    show List.Forall₂ Udp.Host.udpReading.down (downs (h ++ xs)) ((l ++ es).flatMap Udp.Host.Ev.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append k.down hd

private theorem udpLayerFacts_eq {X M P R AD : Type}
    (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s4 : U32) (ad : memory.Addresses) (b : Bootstrap) :
    let c : Cfg :=
      ⟨s4, host.source6, host.size4_max, host.size6_max,
        config.payload_bytes.val, host.ephemeral_seed, Udp.Host.udpSlotCount rowsI arenas.rows, ad, b⟩
    let facts := Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max
      config.payload_bytes host.ephemeral_seed (Udp.Host.udpSlotCount rowsI arenas.rows)
      ephemeral_draw
    facts.settings = { receiveBuffer := some c.cap } ∧
    facts.sendBuffer = some c.cap ∧
    facts.maxSendOptions = some 0 ∧
    facts.maxPorts = some c.slotCount ∧
    facts.hostAddresses = hostAddressesOf c ∧
    facts.sendTunnelPorts = Udp.noTunnelPorts ∧
    facts.localFragmentation = false ∧
    facts.sendFacts = sendFactsOf c ∧
    facts.host = hostViewOf c ∧
    facts.ephemeral = ephemeralFacts ∧
    facts.ephemeralDraw = ephemeralDrawOf c.ephemeralSeed := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  funext k ports req
  unfold Udp.Host.udpLayerFacts ephemeralDrawOf
  rfl

private theorem ephemeralFacts_permitted : ephemeralFacts.Permitted := by
  intro h _
  rcases h with h | h
  · cases h
  · exact absurd (h 1024 ⟨by omega, by omega⟩) (by simp [ephemeralFacts])

private theorem ephemeralDrawOf_valid (seed : U32) (k : Nat) (ports : List Udp.Host.ReceivePort)
    (req : Udp.Host.BindRequest) :
    (ephemeralDrawOf seed k ports req).Valid ephemeralFacts := by
  classical
  unfold ephemeralDrawOf Udp.Ephemeral.Draw.Valid ephemeralFacts
  dsimp only
  split
  · rename_i h
    exact (Classical.choose h).hBounds
  · show (0 : Nat) < 2 ^ 32
    omega

/-! ## The top theorem -/

unseal memory.ADDRESSES in
/-- The translated UDP layer (`FictionetLayerUdp`) meets `rfc/udp`
(`Udp.Host.form`) in the call form (`Machines.Calls.MeetsRfc`) from any state
built by `Udp.new`, for every lawful storage instance. The RFC spec's facts
read the host's other addresses from the configured arena, as `Udp::new` reads
them through `AsRef` (`ad`), each family's `memory::ADDRESSES` places, and the
interface's IPv4 source as `Udp::new` takes it (`s4`, `source4_of`): the
configured one, or while that is 0 the first held IPv4 address. -/
theorem udp_meets_rfc {X M P R AD : Type}
    (mem : memory.Memory X M P R AD)
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let ad := Udp.Host.readOr (mem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref arenas.addresses)
      memory.Addresses.NONE
    let s4 := Udp.Host.readOr (source4_of host.source4 ad) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.form fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 (@Std.Array.val U32 memory.ADDRESSES ad.v4)
            (@Std.Array.val U128 memory.ADDRESSES ad.v6) host.size4_max host.size6_max
            config.payload_bytes host.ephemeral_seed
            (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
            ephemeral_draw))
        Udp.Host.udpReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel := by
  have captured := new_configures_bootstrap mem config host arenas s₀ start
  rcases mem with ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩
  set b := s₀.bootstrap.mode
  have hb : BOOT = ok b := captured
  intro ad s4
  have hv4eq : (@Std.Array.val U32 memory.ADDRESSES ad.v4) = ad.v4.val := rfl
  have hv6eq : (@Std.Array.val U128 memory.ADDRESSES ad.v6) = ad.v6.val := rfl
  rw [hv4eq, hv6eq]
  set c : Cfg :=
    ⟨s4, host.source6, host.size4_max, host.size6_max,
      config.payload_bytes.val, host.ephemeral_seed, Udp.Host.udpSlotCount rowsI arenas.rows, ad, b⟩
    with hcdef
  set facts : Udp.Host.Facts :=
    Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max
      config.payload_bytes host.ephemeral_seed (Udp.Host.udpSlotCount rowsI arenas.rows)
      ephemeral_draw with hfactsdef
  obtain ⟨hf_set, hf_sbuf, hf_mopt, hf_maxp, hf_hosts, hf_tp, hf_frag, hf_send, hf_view,
      hf_ef, hf_draw⟩ := udpLayerFacts_eq rowsI config host arenas s4 ad b
  have hM' : Lawful refM mutM := hM
  have hP' : Lawful refP mutP := hP
  have hRows' : RowsOk rowsI := ⟨⟨hRows.1, hRows.2.1⟩, hRows.2.2.1, hRows.2.2.2⟩
  obtain ⟨n, hcfg, hsim0⟩ := new_sim refM mutM refP mutP rowsI refA BOOT hRows' config host arenas s₀ hb start
  have hcoh : facts.Coherent :=
    factsCoherent_of_cfg hcfg facts hf_set hf_sbuf hf_mopt hf_hosts hf_tp hf_frag
      hf_send hf_view (by rw [hf_ef]; exact ephemeralFacts_permitted)
      (fun k ports req => by rw [hf_ef, hf_draw]; exact ephemeralDrawOf_valid c.ephemeralSeed k ports req)
  set Rel : Udp X M P R AD → List (Udp.Host.Ev Msg) →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) → Prop :=
    fun s l h => ∃ q,
      Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
        (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q ∧
      Kept (Udp.Host.form Msg facts) Udp.Host.udpReading l h ∧
      Sim refM refP rowsI refA BOOT c s q (ups h) n with hReldef
  refine ⟨Rel, ?_, ?_⟩
  · refine ⟨{ host := { ports := [] }, sending := [], errors := [] },
      Rfc.Runs.nil ⟨hcoh, rfl⟩,
      ⟨⟨_, Rfc.Runs.nil ⟨hcoh, rfl⟩⟩, rfl, rfl, .nil, .nil⟩,
      hsim0⟩
  · refine
      { kept := fun ⟨_, _, k, _⟩ => k
        arrive := ?_
        call := ?_
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        unblocked := fun ⟨q, hrun, hk, hsim⟩ => by
          obtain ⟨s', hunb, hsim'⟩ := unblocked_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim
          exact ⟨s', hunb, ⟨q, hrun, hk, hsim'⟩⟩
        wake := ?_
        progress := ?_ }
    · -- arrive
      intro s l h now b ⟨q, hrun, hk, hsim⟩
      obtain ⟨a, s', harr, hneHeld, hhands, ev, q', hfact, hstep, hbel, habv, hup, hdn, hsim'⟩ :=
        arrive_sim refM mutM refP mutP rowsI refA BOOT hM' hP' hRows' hcfg hsim now b facts hf_set hf_hosts hf_tp
      have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hstep⟩
      let xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) :=
        .below b :: answer a
      have htb : [ev].flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading h xs := by
        have hta : tookBelow Udp.Host.udpReading (h ++ [.below b]) (answer a) = [] := by
          cases a <;> rfl
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbel, tookBelow,
          hta, udpReading_below_eq]
      have hta : [ev].flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading h xs := by
        have hta' : tookAbove Udp.Host.udpReading (h ++ [.below b]) (answer a) = [] := by
          cases a <;> rfl
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, habv, tookAbove, hta']
      have hup' : List.Forall₂ Udp.Host.udpReading.up (ups xs) ([ev].flatMap Udp.Host.Ev.up) := by
        have hu1 : ups xs = (match (generalizing := false) a with | .Up x => [.record x] | _ => []) := by
          cases a <;> rfl
        rw [hu1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hup.imp (fun x y hxy => (udpReading_up_iff x y).2 hxy)
      have hdn' : List.Forall₂ Udp.Host.udpReading.down (downs xs) ([ev].flatMap Udp.Host.Ev.down) := by
        have hd1 : downs xs = (match (generalizing := false) a with | .Refused f => [.refusal f] | _ => []) := by
          cases a <;> rfl
        rw [hd1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hdn.imp (fun x y hxy => (udpReading_down_iff x y).2 hxy)
      have hups_eq : ups (h ++ xs) =
          ups h ++ (match (generalizing := false) a with | .Up x => [.record x] | _ => []) := by
        rw [ups_append]; congr 1; cases a <;> rfl
      have hk' := kept_step hrun hk (RunSteps.cons hfact hstep .nil) htb hta hup' hdn'
      have hsim'' : Sim refM refP rowsI refA BOOT c s' q' (ups (h ++ xs)) n := by
        rw [hups_eq]; exact hsim'
      have hhands' : Hands Udp.Host.udpBack b a := hhands
      refine ⟨a, s', harr, hhands', Or.inl ⟨[ev], fun _ => ⟨q', hrun', hk', hsim''⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _),
        (fun hH => absurd hH hneHeld),
        fun x _ why _ => ?_⟩⟩
      have hfact_ref : (Udp.Host.Ev.upperRefusal : Udp.Host.Ev Msg).Factual facts q' := trivial
      have hrstep_ref : Udp.Host.RunStep (Message := Msg) q' .upperRefusal q' := rfl
      have hrun'' := Rfc.Runs.snoc hrun' ⟨hfact_ref, hrstep_ref⟩
      have hk'' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading
          ((l ++ [ev]) ++ [.upperRefusal]) ((h ++ xs) ++ [.above (.refusal why)]) :=
        kept_step hrun' hk' (RunSteps.cons hfact_ref hrstep_ref .nil)
          rfl rfl .nil .nil
      have hsim''' : Sim refM refP rowsI refA BOOT c s' q' (ups ((h ++ xs) ++ [.above (.refusal why)])) n := by
        rw [ups_append, show ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
            (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr) [.above (.refusal why)] = [] from rfl,
          List.append_nil]
        exact hsim''
      exact ⟨s', [.upperRefusal], rfl, ⟨q', hrun'', hk'', hsim'''⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun'' hsim''' _)⟩
    · -- call
      intro s l h now qy _ ⟨q, hrun, hk, hsim⟩
      rcases qy with ⟨cmd, out⟩
      have hups_call : ∀ x out',
          ups (h ++ [.above (.call (cmd, out)), .up (.answer (x, out'))]) =
            ups h ++ [.answer (x, out')] := fun x out' => by
        rw [ups_append]; rfl
      cases cmd with
      | Bind req =>
        set d0 : Udp.Ephemeral.Draw := ephemeralDrawOf c.ephemeralSeed q.ephemeralBinds q.host.ports (bindOf req)
        obtain ⟨x, s', hcall, r, host', hstep, hans, hsim'⟩ :=
          bind_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hcfg hsim now req out
        set ev : Udp.Host.Ev Msg :=
          .step (.bind (hostAddressesOf c) ephemeralFacts d0 (bindOf req) (some c.slotCount)) (.bind r)
        set q' : Udp.Host.Run :=
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d0 (bindOf req) (some c.slotCount)) (.bind r) }
        have hfact : ev.Factual facts q :=
          ⟨hf_hosts.symm, hf_ef.symm, by rw [hf_draw], hf_maxp.symm⟩
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev q' :=
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Bind req, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI refA BOOT c s' q'
            (ups (h ++ [.above (.call (.Bind req, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q', hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Close hd =>
        obtain ⟨x, s', hcall, host', hstep, hans, hsim'⟩ :=
          close_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim now hd out
        set ev : Udp.Host.Ev Msg := .step (.close (handlePort (ups h) hd)) .closed
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI refA BOOT c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | PermitBootstrap hd =>
        obtain ⟨x, s', hcall, r, host', hstep, hans, hsim'⟩ :=
          permit_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim now hd out
        set ev : Udp.Host.Ev Msg := .step (.permitBootstrap (handlePort (ups h) hd)) (.bootstrap r)
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI refA BOOT c s' { q with host := host' }
            (ups (h ++ [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | EndBootstrap hd =>
        obtain ⟨x, s', hcall, host', hstep, hans, hsim'⟩ :=
          end_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim now hd out
        set ev : Udp.Host.Ev Msg := .step (.endBootstrap (handlePort (ups h) hd)) (.bootstrap .ended)
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.EndBootstrap hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI refA BOOT c s' { q with host := host' }
            (ups (h ++ [.above (.call (.EndBootstrap hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Receive hd =>
        obtain ⟨x, s', out', hcall, r, host', hstep, hans, hsim'⟩ :=
          receive_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim now hd out
        set ev : Udp.Host.Ev Msg := .step (.receive (handlePort (ups h) hd) (some out.length)) r
        have hfact : ev.Factual facts q := trivial
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev { q with host := host' } :=
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI refA BOOT c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out'), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Query qy =>
        obtain ⟨x, s', hcall, r, hstep, hans, hsim'⟩ :=
          query_sim refM mutM refP mutP rowsI refA BOOT hcfg hsim now qy out
        set ev : Udp.Host.Ev Msg := .step (.query (hostViewOf c) (queryOf qy)) (.reply r)
        have hfact : ev.Factual facts q := hf_view.symm
        have hrstep : Udp.Host.RunStep (Message := Msg) q ev q :=
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hrstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Query qy, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hrstep .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, udpReading_above_call_eq, callOf])
            (.cons ((udpReading_up_iff _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI refA BOOT c s' q
            (ups (h ++ [.above (.call (.Query qy, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Send req =>
        obtain ⟨x, s', ev, q', hcall, hfact, hstep, hbel, habv, hup, hdn, hsim'⟩ :=
          send_sim refM mutM refP mutP rowsI refA BOOT hM' hP' hRows' hcfg hsim now req out facts hf_send hf_maxp
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [ev])
            (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hstep .nil)
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hbel, tookBelow])
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, habv, tookAbove,
              udpReading_above_call_eq, callOf])
            (by
              have hup0 : ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
                  (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr)
                  [.above (.call (.Send req, out)), .up (.answer (x, out))] =
                [(x, out)].map Told.answer := rfl
              rw [hup0, List.forall₂_map_left_iff]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              exact hup.imp (fun a u h => (udpReading_up_iff (.answer a) u).2 h))
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hdn, downs]; exact .nil)
        have hsim'' : Sim refM refP rowsI refA BOOT c s' q'
            (ups (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q', hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
    · -- pull
      intro s l h now ⟨q, hrun, hk, hsim⟩
      obtain ⟨p, s', es, q', hpull, hfacts, hstep, hbel, habv, hup, hdn, hsim'⟩ :=
        pull_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim now facts hf_send
      have hsteps : RunSteps facts q es q' := by
        rcases hstep with ⟨rfl, rfl⟩ | ⟨e, rfl, hs1⟩
        · exact .nil
        · exact .cons (hfacts e List.mem_cons_self) hs1 .nil
      have hrun' := runs_of_runSteps hrun hsteps
      let px : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) := pulled p
      have htb : es.flatMap Udp.Host.Ev.below = tookBelow Udp.Host.udpReading h px := by
        rw [hbel]; cases p <;> rfl
      have hta : es.flatMap Udp.Host.Ev.above = tookAbove Udp.Host.udpReading h px := by
        rw [habv]; cases p <;> rfl
      have hup' : List.Forall₂ Udp.Host.udpReading.up (ups px) (es.flatMap Udp.Host.Ev.up) := by
        have hu1 : ups px = (match (generalizing := false) p with | .Up x => [.record x] | _ => []) := by
          cases p <;> rfl
        rw [hu1]
        exact hup.imp (fun x y hxy => (udpReading_up_iff x y).2 hxy)
      have hdn' : List.Forall₂ Udp.Host.udpReading.down (downs px) (es.flatMap Udp.Host.Ev.down) := by
        have hd1 : downs px = [] := by cases p <;> rfl
        rw [hd1, hdn]; exact .nil
      have hk' := kept_step hrun hk hsteps htb hta hup' hdn'
      have hups_eq : ups (h ++ px) =
          ups h ++ (match (generalizing := false) p with | .Up x => [.record x] | _ => []) := by
        rw [ups_append]; congr 1; cases p <;> rfl
      have hsim'' : Sim refM refP rowsI refA BOOT c s' q' (ups (h ++ px)) n := by
        rw [hups_eq]; exact hsim'.1
      refine ⟨p, s', es, hpull, ⟨q', hrun', hk', hsim''⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _),
        fun x hp why _ => ?_⟩
      subst hp
      have hfact_ref : (Udp.Host.Ev.upperRefusal : Udp.Host.Ev Msg).Factual facts q' := trivial
      have hrstep_ref : Udp.Host.RunStep (Message := Msg) q' .upperRefusal q' := rfl
      have hrun'' := Rfc.Runs.snoc hrun' ⟨hfact_ref, hrstep_ref⟩
      have hpx_eq : h ++ [.up (.record x), .above (.refusal why)] =
          (h ++ px) ++ [.above (.refusal why)] := by
        simp [px, pulled, List.append_assoc]
      have hk'' : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading
          ((l ++ es) ++ [.upperRefusal]) (h ++ [.up (.record x), .above (.refusal why)]) := by
        rw [hpx_eq]
        exact kept_step hrun' hk' (RunSteps.cons hfact_ref hrstep_ref .nil)
          rfl rfl .nil .nil
      have hsim''' : Sim refM refP rowsI refA BOOT c s' q'
          (ups (h ++ [.up (.record x), .above (.refusal why)])) n := by
        rw [hpx_eq, ups_append,
          show ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
            (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr) [.above (.refusal why)] = [] from rfl,
          List.append_nil]
        exact hsim''
      exact ⟨s', [.upperRefusal], rfl, ⟨q', hrun'', hk'', hsim'''⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun'' hsim''' _)⟩
    · -- prepare
      intro s l h now ⟨q, hrun, hk, hsim⟩
      obtain ⟨o, s1, hprep, hsim1, -, hnone, hsome⟩ :=
        prepare_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim now
      have hrun1 : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
          (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ []) q := by
        rw [List.append_nil]; exact hrun
      have hk1 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ []) h := by
        rw [List.append_nil]; exact hk
      refine ⟨o, s1, [], hprep, ⟨q, hrun1, hk1, hsim1⟩,
        (fun _ _ _ ht => nomatch ht),
        fun hdh ho => ?_,
        fun ho => ⟨fun _ => recoverable_udp hRows' facts hf_send hrun1 hsim1 _,
          fun hpullN => ⟨fun _ _ _ hdue => hdue, fun w hwake hwmax _ => ?_⟩⟩⟩
      · obtain ⟨hle, hready⟩ := hsome hdh ho
        refine ⟨hle, trivial, (fun _ => recoverable_udp hRows' facts hf_send hrun1 hsim1 _),
          ?_, ?_, ?_⟩
        · -- emit
          intro out hout
          obtain ⟨s2, out', ev, q2, hemit, hout', hfact, hstep, hbe, hae, hue, hde, hsim2⟩ :=
            emit_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1 hready now out hout facts hf_send
          have hrun2 := Rfc.Runs.snoc hrun1 ⟨hfact, hstep⟩
          have hk2 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [] ++ [ev])
              (h ++ [.down (.unit hdh.requested out'.val)]) :=
            kept_step hrun1 hk1 (RunSteps.cons hfact hstep .nil)
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe, tookBelow])
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hae, tookAbove])
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hue, ups]; exact .nil)
              (by
                simp only [downs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                exact hde.imp (fun x y hxy => (udpReading_down_iff x y).2 hxy))
          have hsim2' : Sim refM refP rowsI refA BOOT c s2 q2
              (ups (h ++ [.down (.unit hdh.requested out'.val)])) n := by
            rw [ups_append, show ups [.down (.unit hdh.requested out'.val)] = [] from rfl,
              List.append_nil]
            exact hsim2.1
          refine ⟨s2, out', [ev], hemit, hout',
            ⟨q2, hrun2, hk2, hsim2'⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2' _)⟩
        · -- unsent
          intro f
          obtain ⟨s2, es', q2, hunsent, hsteps', hbu, hau, huu, hdu, hsim2⟩ :=
            unsent_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1 hready now f facts hf_send
          have hrun2 := runs_of_runSteps hrun1 hsteps'
          have hk2 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [] ++ es')
              (h ++ [.down (.request hdh.requested), .unsent f]) :=
            kept_step hrun1 hk1 hsteps'
              (by simp only [hbu, tookBelow, udpReading_below_eq, List.nil_append, List.append_nil])
              (by simp only [hau, tookAbove, List.nil_append, List.append_nil])
              (by simp only [huu, ups]; exact .nil)
              (by
                simp only [downs]
                exact hdu.imp (fun x y hxy => (udpReading_down_iff x y).2 hxy))
          have hsim2' : Sim refM refP rowsI refA BOOT c s2 q2
              (ups (h ++ [.down (.request hdh.requested), .unsent f])) n := by
            rw [ups_append, show ups [.down (.request hdh.requested), .unsent f] = [] from rfl,
              List.append_nil]
            exact hsim2.1
          refine ⟨s2, es', hunsent,
            ⟨q2, hrun2, hk2, hsim2'⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2' _)⟩
        · -- deferred: marks the chosen row deferred at `now`, preserving `Sim`
          obtain ⟨s2, hdef, hsim2⟩ :=
            deferred_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1 now
          have hrun2 : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
              (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
              (l ++ [] ++ []) q := by
            simp only [List.append_nil]; exact hrun
          have hk2 : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading (l ++ [] ++ []) h := by
            simp only [List.append_nil]; exact hk
          exact ⟨s2, [], hdef, ⟨q, hrun2, hk2, hsim2⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2 _)⟩
      · -- o = none, pull = Nothing, wake = U64.max ⇒ Finished
        obtain ⟨s'', hpullN⟩ := hpullN
        obtain ⟨-, herrs, -⟩ := hnone ho s'' hpullN
        obtain ⟨w', hw', hiff, -⟩ := wake_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1
        have hw0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s1 = ok w := hwake
        rw [hw0, Result.ok.injEq] at hw'
        subst hw'
        have hw_eq : w = core.num.U64.MAX :=
          UScalar.eq_of_val_eq (by rw [hwmax]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
        exact ⟨q, hrun1, hiff.2 hw_eq, herrs⟩
    · -- wake
      intro s l h ⟨q, hrun, _, hsim⟩
      obtain ⟨w, hw⟩ := wake_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim
      exact ⟨w, hw.1, fun _ t hnot => absurd (recoverable_udp hRows' facts hf_send hrun hsim t) hnot⟩
    · -- progress
      classical
      let rowTxLen (s : Udp X M P R AD) (j : Nat) : Nat :=
        if hj : j < n.val then
          let ji : Usize := UScalar.ofNatCore j (Nat.lt_trans hj n.hBounds)
          if h : ∃ sock, rowsI.row s.rows ji = ok (some sock) then
            (Classical.choose h).tx.len.val
          else 0
        else 0
      let burst (s : Udp X M P R AD) : Nat := ((List.range n.val).map (rowTxLen s)).sum
      have hburst_eq : ∀ {s q ups}, Sim refM refP rowsI refA BOOT c s q ups n →
          burst s = q.sending.length := by
        intro s q ups hs
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        have hlen : q.sending.length = ((List.range n.val).flatMap g).length :=
          hperm.length_eq.symm
        rw [hlen, List.length_flatMap]
        dsimp only [burst]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hjlt : j < n.val := List.mem_range.mp hj
        let ji : Usize := UScalar.ofNatCore j (Nat.lt_trans hjlt n.hBounds)
        have hjiv : ji.val = j := UScalar.ofNatCore_val_eq (Nat.lt_trans hjlt n.hBounds)
        obtain ⟨o, -, hro, -⟩ := hRows'.1.1 s.rows ji
        dsimp only [rowTxLen]
        simp only [hjlt, ↓reduceDIte]
        cases o with
        | none =>
          split
          · rename_i hex
            exfalso
            obtain ⟨sock, hsock⟩ := hex
            change rowsI.row s.rows ji = ok (some sock) at hsock
            rw [hro] at hsock
            simp only [Result.ok.injEq] at hsock
            cases hsock
          · have hnil := (hgn ji (by omega) hro).1
            rw [hjiv] at hnil
            simp [hnil]
        | some sock =>
          split
          · rename_i hex
            have hspec : rowsI.row s.rows ji = ok (some (Classical.choose hex)) :=
              Classical.choose_spec hex
            have hchoose : Classical.choose hex = sock :=
              Option.some.inj ((Result.ok.injEq ..).mp (hspec.symm.trans hro))
            rw [hchoose]
            obtain ⟨es, met, pay, hv, hfa⟩ := (hg ji sock (by omega) hro).tx
            rw [hjiv] at hfa
            exact hv.len.trans hfa.2.length_eq
          · rename_i hno
            exact absurd ⟨sock, hro⟩ hno
      refine ⟨fun _ => 0, burst, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- pull = .Taken is impossible for UDP
        intro s l h now s' ⟨q, _, _, hsim⟩ hpull
        obtain ⟨p, _, _, _, hpull', -, -, -, -, -, -, -, hne⟩ :=
          pull_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim now facts hf_send
        rw [hpull] at hpull'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hpull'
        exact absurd hpull'.1.symm hne
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · -- prepare = none ∧ pull = Nothing ∧ wake ≠ U64.max ⇒ deferred rows unblock at w = U64.max - 1
        intro s l h now s' s'' w ⟨q, _, _, hsim⟩ hprep hpull hwake hne hclk
        obtain ⟨o, s1, hprep', hsim1, -, hnone, -⟩ :=
          prepare_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim now
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s now = ok (none, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨hse', -, hall⟩ := hnone rfl s'' hpull
        obtain ⟨w', hwake', hiff, hdefw⟩ := wake_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1
        have hwake0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s' = ok w := hwake
        rw [hwake0] at hwake'
        simp only [Result.ok.injEq] at hwake'
        subst hwake'
        have hwne : w ≠ core.num.U64.MAX := fun e => by
          apply hne; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
        obtain ⟨hwval, hsdef_ne, i0, sock0, hi0, hsi0, htx0⟩ :=
          hdefw (fun i sock hi hsi => (hall i sock hi hsi).imp id (fun h => ⟨h.2.1, h.2.2⟩)) hwne
        have hdef_eq_now : s'.deferred_at = now := by
          rcases hall i0 sock0 hi0 hsi0 with h0 | ⟨heq, -, -⟩
          · exact absurd h0 htx0
          · exact heq
        have hlatest0 : ∀ xs : List (Udp.Host.Ev Msg), (Udp.Host.form Msg facts).latest xs = 0 := by
          intro xs
          induction xs with
          | nil => rfl
          | cons _ _ ih => exact ih
        have hclk_eq : (Udp.Host.form Msg facts).clock l now = now.val := by
          have h0 := hclk
          unfold Machines.Rfc.clock Machines.callTime at h0 ⊢
          rw [hlatest0 l] at h0 ⊢
          have hm : 2 ≤ U64.max := by simp [U64.max_eq, U64.rMax]
          omega
        have hnow_lt : now.val < w.val := by
          rw [hclk_eq] at hclk
          have hm : 2 ≤ U64.max := by simp [U64.max_eq, U64.rMax]
          omega
        have hw_ne_def : w ≠ s'.deferred_at := by
          rw [hdef_eq_now]
          intro e; rw [e] at hnow_lt; omega
        refine ⟨by rw [hclk_eq]; exact hnow_lt, ?_⟩
        obtain ⟨o'', s3, hprep3, hsim3, hclr3, hnone3, -⟩ :=
          prepare_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim1 w
        have hs3_def : s3.deferred_at = core.num.U64.MAX := hclr3 hse' hsdef_ne hw_ne_def
        refine ⟨o'', s3, hprep3, ?_⟩
        cases o'' with
        | some hd'' => exact Or.inl rfl
        | none =>
          obtain ⟨p3, s4, -, -, hpull3, -, -, -, -, -, -, -, hpne3⟩ :=
            pull_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim3 w facts hf_send
          cases p3 with
          | Up x => exact Or.inr (Or.inl ⟨x, s4, hpull3⟩)
          | Taken => exact absurd rfl hpne3
          | Nothing =>
            exfalso
            obtain ⟨-, -, hall3⟩ := hnone3 rfl s4 hpull3
            have hall3_0 : ∀ i sock, i.val < n.val → rowsI.row s3.rows i = ok (some sock) →
                sock.tx.len = 0#usize := fun i sock hi hsi => by
              rcases hall3 i sock hi hsi with h0 | ⟨-, hne_max, -⟩
              · exact h0
              · exact absurd hs3_def hne_max
            obtain ⟨w3, -, hiff3, -⟩ := wake_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim3
            have hqnil : q.sending = [] := by
              obtain ⟨g, hg, hgn, hperm⟩ := hsim3.rows
              have hflat : (List.range n.val).flatMap g = [] := by
                rw [List.flatMap_eq_nil_iff]
                intro j hj
                rw [List.mem_range] at hj
                have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
                let ji : Usize := UScalar.ofNatCore j hjb
                have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
                obtain ⟨o, -, ho, -⟩ := hRows'.1.1 s3.rows ji
                rcases o with _ | sock
                · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
                · have htx0' := hall3_0 ji sock (by omega) ho
                  obtain ⟨es, met, pay, hv, -, hfa⟩ := (hg ji sock (by omega) ho).tx
                  have hes0 : es = [] := List.eq_nil_of_length_eq_zero
                    (by have := hv.len; rw [htx0'] at this; simpa using this.symm)
                  subst hes0
                  rw [List.forall₂_nil_left_iff] at hfa
                  rwa [hjv] at hfa
              rw [hflat] at hperm
              exact List.perm_nil.1 hperm.symm
            exact hwne (hiff.1 hqnil)
      · -- emit strictly decreases burst
        intro s l h now hd s' out s'' out' ⟨q, _, _, hsim⟩ hprep hout hemit
        obtain ⟨o, s1, hprep', hsim1, -, -, hsome⟩ :=
          prepare_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim now
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s now = ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, out2, _, q2, hemit', -, -, -, -, -, -, -, hsim2, hlt⟩ :=
          emit_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1 hready now out hout facts hf_send
        have hemit0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s' now out = ok (s'', out') := hemit
        rw [hemit0] at hemit'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hemit'
        obtain ⟨rfl, -⟩ := hemit'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt
      · -- unsent strictly decreases burst
        intro s l h now hd s' f s'' ⟨q, _, _, hsim⟩ hprep hunsent
        obtain ⟨o, s1, hprep', hsim1, -, -, hsome⟩ :=
          prepare_sim refM mutM refP mutP rowsI refA BOOT hM' hRows' hsim now
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s now = ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, _, q2, hunsent', -, -, -, -, -, hsim2, hlt⟩ :=
          unsent_sim refM mutM refP mutP rowsI refA BOOT hRows' hsim1 hready now f facts hf_send
        have hunsent0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              { BOOTSTRAP := BOOT, coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI,
                coreconvertAsRefSelf_AddressesAddressesInst := refA } s' now f = ok s'' := hunsent
        rw [hunsent0] at hunsent'
        simp only [Result.ok.injEq] at hunsent'
        subst hunsent'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt

#print axioms udp_meets_rfc

end UdpLayerTop
