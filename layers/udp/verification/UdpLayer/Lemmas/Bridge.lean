import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.Rel
import UdpLayer.Lemmas.Rfc.Find

/-! # Bridge lemmas between `RfcFormUdpReading` and `UdpLayerSim`

The shared reading `Udp.Host.udpReading` (`rfc-form/RfcFormUdpReading.lean`)
written through the maps of `Inv/Sim.lean` (`udp*_eq`, `udpReading_*`), and
the facts `udp_meets_rfc` reads of the configuration (`udpLayerFacts_eq`,
`ephemeralFacts_permitted`, `ephemeralDrawOf_valid`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerTop

variable {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))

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
  have ha : Udp.Host.udpAddrOcts = addrOcts := funext udpAddrOcts_eq
  unfold Udp.Host.udpIcmpOf icmpOf
  rw [ha]
  rfl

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

theorem udpReading_below_eq (ds : List (Item Rd Rf)) (b : Took Bl Nr) :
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

theorem udpReading_above_call_eq (ups : List Up') (qy : Qy) :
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
    rcases r with ⟨-, _ | ⟨_⟩ | ⟨_⟩, _ | _⟩ <;> rfl
  | Query q =>
    cases q with
    | SrcAddr r t => cases r <;> rfl
    | MaxSizes l r t => cases l <;> cases r <;> rfl
    | Advise p l r t => cases l <;> cases r <;> rfl
  | PermitBootstrap hd =>
    exact congrArg Udp.Host.Call.permitBootstrap (udpHandlePort_eq ups hd)
  | EndBootstrap hd =>
    exact congrArg Udp.Host.Call.endBootstrap (udpHandlePort_eq ups hd)

theorem udpReading_up_iff (t : Up') (u : Udp.Host.Up Msg) :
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
          rw [show Udp.Host.udpToAddress = toAddress from funext udpToAddress_eq]
          exact ⟨fun ⟨req, h1, h2, h3, h4, h5⟩ => ⟨req, ⟨h1, h2, h3, h4, h5⟩⟩,
            fun ⟨req, h⟩ => ⟨req, h.taken, h.destination, h.tos, h.ttl, h.dont_fragment⟩⟩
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

theorem udpReading_down_iff (d : Item Rd Rf) (o : Udp.Host.ToIp) :
    Udp.Host.udpReading.down d o ↔ downRel d o := by
  cases d with
  | unit rq oct =>
    cases o with
    | send s =>
      simp only [Udp.Host.udpReading, downRel]
      rw [udpAddrOcts_eq, udpAddrOcts_eq]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩,
          fun h => ⟨h.ipv6, h.source, h.destination, h.protocol, h.tos, h.hop_limit, h.dont_fragment,
            h.initializing, h.receiver_limit, h.options, h.payload, h.length⟩⟩
    | _ => simp [Udp.Host.udpReading, downRel]
  | request rq =>
    cases o with
    | send s =>
      simp only [Udp.Host.udpReading, downRel]
      rw [udpAddrOcts_eq, udpAddrOcts_eq]
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
          fun h => ⟨h.ipv6, h.source, h.destination, h.protocol, h.tos, h.hop_limit, h.dont_fragment,
            h.initializing, h.receiver_limit, h.options, h.length⟩⟩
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

theorem kept_step {facts : Udp.Host.Facts}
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

/-- The facts `facts` of the layer, read through its configuration `c`. -/
structure LayerFactsOf (c : Cfg) (facts : Udp.Host.Facts) : Prop where
  /-- The receive buffer is the configured capacity. -/
  settings : facts.settings = { receiveBuffer := some c.cap }
  /-- So is the send buffer. -/
  send_buffer : facts.sendBuffer = some c.cap
  /-- No IP options on a send. -/
  max_send_options : facts.maxSendOptions = some 0
  /-- As many ports as rows. -/
  max_ports : facts.maxPorts = some c.slotCount
  /-- The host's addresses are the configuration's. -/
  host_addresses : facts.hostAddresses = hostAddressesOf c
  /-- No zero-checksum tunnel port. -/
  send_tunnel_ports : facts.sendTunnelPorts = Udp.noTunnelPorts
  /-- No local fragmentation. -/
  local_fragmentation : facts.localFragmentation = false
  /-- The send facts are the configuration's. -/
  send_facts : facts.sendFacts = sendFactsOf c
  /-- So is the host's view. -/
  host : facts.host = hostViewOf c
  /-- The ephemeral-port facts are the layer's. -/
  ephemeral : facts.ephemeral = ephemeralFacts
  /-- So is the ephemeral-port draw, from the configured seed. -/
  ephemeral_draw : facts.ephemeralDraw = ephemeralDrawOf c.ephemeralSeed

theorem udpLayerFacts_eq {X AD : Type}
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s4 : U32) (ad : memory.Addresses) (b : Bootstrap) :
    let c : Cfg :=
      { s4 := s4, s6 := host.source6, z4 := host.size4_max, z6 := host.size6_max,
        cap := config.payload_bytes.val, ephemeralSeed := host.ephemeral_seed,
        slotCount := Udp.Host.udpSlotCount rowsI arenas.rows, addrs := ad, boot := b }
    let facts := Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max
      config.payload_bytes host.ephemeral_seed (Udp.Host.udpSlotCount rowsI arenas.rows)
      ephemeral_draw
    LayerFactsOf c facts := by
  refine {
    settings := rfl, send_buffer := rfl, max_send_options := rfl, max_ports := rfl,
    host_addresses := rfl, send_tunnel_ports := rfl, local_fragmentation := rfl, send_facts := rfl,
    host := rfl, ephemeral := rfl, ephemeral_draw := ?_ }
  funext k ports req
  unfold Udp.Host.udpLayerFacts ephemeralDrawOf
  rfl

theorem ephemeralFacts_permitted : ephemeralFacts.Permitted := by
  intro h _
  rcases h with h | h
  · cases h
  · exact absurd (h 1024 ⟨by omega, by omega⟩) (by simp [ephemeralFacts])

theorem ephemeralDrawOf_valid (seed : U32) (k : Nat) (ports : List Udp.Host.ReceivePort)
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

end UdpLayerTop
