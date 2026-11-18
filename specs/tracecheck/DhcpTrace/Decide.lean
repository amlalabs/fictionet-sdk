module

public import DhcpTrace.Relation
import all DhcpProtoSpec

public section

namespace DhcpTrace
open Dhcp

private instance forSome {α : Type} (x : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ y, x = some y → P y) :=
  match x with
  | none => isTrue (fun _ h => by cases h)
  | some y =>
    if h : P y then isTrue (fun _ hy => by cases hy; exact h)
    else isFalse (fun h' => h (h' y rfl))

/-- Every possible option code is represented in the finite enumeration. -/
theorem forallOctet_iff (test : UInt8 → Bool) :
    (∀ c, test c = true) ↔ (List.range 256).all (fun i => test (UInt8.ofNat i)) = true := by
  simp only [List.all_eq_true]
  refine ⟨fun h i _ => h _, fun h c => ?_⟩
  simpa only [UInt8.ofNat_toNat] using h c.toNat (List.mem_range.mpr c.toNat_lt)

private def optionMust (rule : UInt8 → Req) (m : Message) (c : UInt8) : Bool :=
  match rule c with
  | .must => m.has c
  | .mustNot => !m.has c
  | _ => true

private theorem optionMust_iff (rule : UInt8 → Req) (m : Message) (c : UInt8) :
    (rule c).mustHold (m.has c) ↔ optionMust rule m c = true := by
  cases hr : rule c <;> simp [Req.mustHold, optionMust, hr]

private instance (rule : UInt8 → Req) (m : Message) :
    Decidable (∀ c, (rule c).mustHold (m.has c)) :=
  decidable_of_iff _ ((forallOctet_iff (optionMust rule m)).symm.trans (by
    simp only [optionMust_iff]))

private theorem clientOutside (s : ClientSend) (h : s.declineOrRelease = false)
    (c : UInt8) (outside : c.toNat < 50 ∨ 61 < c.toNat) (b : Bool) :
    (clientOptionRule s c).mustHold b := by
  unfold clientOptionRule
  dsimp only
  rw [h]
  split <;> (first | exact trivial | omega)

private def isNak : ServerSend → Bool
  | .nak _ => true
  | _ => false

private theorem serverOutside (s : ServerSend) (h : isNak s = false)
    (c : UInt8) (outside : c.toNat < 50 ∨ 61 < c.toNat) (b : Bool) :
    (serverOptionRule s c).mustHold b := by
  cases s <;> simp only [isNak, Bool.true_eq_false] at h
  all_goals unfold serverOptionRule; dsimp only
  all_goals split <;> (first | exact trivial | omega)

private theorem boundedOptions_iff (test : UInt8 → Bool)
    (outside : ∀ c, c.toNat < 50 ∨ 61 < c.toNat → test c = true) :
    (∀ c, test c = true) ↔
      (List.range 12).all (fun i => test (UInt8.ofNat (50 + i))) = true := by
  simp only [List.all_eq_true]
  refine ⟨fun h i _ => h _, fun h c => ?_⟩
  by_cases hlo : c.toNat < 50
  · exact outside c (.inl hlo)
  by_cases hhi : 61 < c.toNat
  · exact outside c (.inr hhi)
  have hm : c.toNat - 50 ∈ List.range 12 := List.mem_range.mpr (by omega)
  have hi : 50 + (c.toNat - 50) = c.toNat := by omega
  simpa only [hi, UInt8.ofNat_toNat] using h _ hm

/-- On ordinary exchanges only options 50 through 61 have MUST clauses.
DECLINE, RELEASE, and NAK still decide all 256 codes. -/
private def restrictedOptions (rule : UInt8 → Req) (m : Message)
    (outside : ∀ c, c.toNat < 50 ∨ 61 < c.toNat → (rule c).mustHold (m.has c)) :
    Decidable (∀ c, (rule c).mustHold (m.has c)) :=
  decidable_of_iff _ ((boundedOptions_iff (optionMust rule m)
    (fun c h => (optionMust_iff rule m c).mp (outside c h))).symm.trans (by
      simp only [optionMust_iff]))

private def ifRead (P : Reading → Prop) [DecidablePred P] :
    (result : Except Reject Reading) →
      Decidable (match result with | .ok rd => P rd | .error _ => False)
  | .ok rd => inferInstanceAs (Decidable (P rd))
  | .error _ => isFalse id

/-- The client sender proposition with its option decision passed explicitly. -/
private def ClientMustParts (htype : UInt8) (hw : Bytes) (s : ClientSend) (m : Message)
    (options : Prop) : Prop :=
  m.op = .bootRequest ∧
  m.htype = htype ∧ m.hlen.toNat = hw.length ∧ m.hwAddr = hw ∧
  m.hops = 0 ∧
  m.yiaddr = 0 ∧ m.siaddr = 0 ∧ m.giaddr = 0 ∧
  m.reservedFlags = 0 ∧
  m.ciaddr = s.ciaddr ∧
  m.msgType = some s.type ∧
  options ∧
  (match s with
   | .requestSelecting offer secs _ retry =>
     m.serverId = offer.serverId ∧ m.serverId.isSome ∧
     m.requestedIp = some offer.yiaddr ∧ (retry = false → m.xid = offer.xid) ∧ m.secs = secs
   | .requestInitReboot a => m.requestedIp = some a
   | .decline a srv =>
     m.requestedIp = some a ∧ m.serverId = some srv ∧ m.secs = 0 ∧ m.broadcast = false
   | .release _ srv =>
     m.serverId = some srv ∧ m.secs = 0 ∧ m.broadcast = false
   | _ => True)

private def decideClientMustParts (htype : UInt8) (mac : Bytes) (s : ClientSend)
    (m : Message) (options : Prop) [Decidable options] :
    Decidable (ClientMustParts htype mac s m options) := by
  cases s <;> unfold ClientMustParts <;> infer_instance

@[no_expose] instance (htype : UInt8) (mac : Bytes) (s : ClientSend) (m : Message) :
    Decidable (ClientSendMust htype mac s m) :=
  @decideClientMustParts htype mac s m (∀ c, (clientOptionRule s c).mustHold (m.has c))
    (if h : s.declineOrRelease = false then
      restrictedOptions (clientOptionRule s) m (fun c hc => clientOutside s h c hc (m.has c))
    else inferInstance)

/-- The destination is the only possible witness for a known server. -/
private def ClientDestination (s : ClientSend) (known : Option IPv4) (d : Dest) : Prop :=
  let bcast := d.dstIp = limitedBroadcast ∧ d.linkBroadcast = true
  let toKnown := known = some d.dstIp
  d.dstPort = serverPort ∧
  match s with
  | .discover dst =>
    d.dstIp = dst ∧ (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestSelecting _ _ dst _ =>
    d.dstIp = dst ∧ (dst = limitedBroadcast → d.linkBroadcast = true) ∧ d.srcIp = some 0
  | .requestInitReboot _ => (bcast ∨ toKnown) ∧ d.srcIp = some 0
  | .requestRenewing a srv => d.dstIp = srv ∧ d.srcIp = some a
  | .requestRebinding a => bcast ∧ d.srcIp = some a
  | .decline .. => bcast ∧ d.srcIp = some 0
  | .release a srv => d.dstIp = srv ∧ d.srcIp = some a
  | .inform a => (bcast ∨ toKnown) ∧ d.srcIp = some a

private theorem clientDestination_iff (s : ClientSend) (known : Option IPv4) (d : Dest) :
    ClientDestOk s known d ↔ ClientDestination s known d := by
  have h : (∃ a, known = some a ∧ d.dstIp = a) ↔ known = some d.dstIp := by
    exact ⟨fun ⟨_, ha, hd⟩ => hd.symm ▸ ha, fun ha => ⟨d.dstIp, ha, rfl⟩⟩
  unfold ClientDestOk ClientDestination
  dsimp only
  rw [h]
  cases s <;> rfl

private instance (s : ClientSend) (known : Option IPv4) (d : Dest) :
    Decidable (ClientDestination s known d) := by
  cases s <;> unfold ClientDestination <;> infer_instance

@[no_expose] instance (s : ClientSend) (known : Option IPv4) (d : Dest) :
    Decidable (ClientDestOk s known d) :=
  decidable_of_iff _ (clientDestination_iff s known d).symm

/-- At this link the server identifier witness is the configured server IP. -/
private def ServerMustParts (ip : IPv4) (s : ServerSend) (m : Message)
    (options : Prop) : Prop :=
  let req := s.req
  req.msgType = some s.reqType ∧
  m.op = .bootReply ∧
  m.htype = req.htype ∧ m.hlen = req.hlen ∧
  m.hops = 0 ∧ m.xid = req.xid ∧ m.secs = 0 ∧
  (match s with
   | .offer _ => m.ciaddr = 0
   | .ackRequest _ | .ackInform _ => m.ciaddr = req.ciaddr ∨ m.ciaddr = 0
   | .nak _ => m.ciaddr = 0) ∧
  (match s with
   | .nak _ => m.yiaddr = 0 ∧ m.siaddr = 0
   | .ackRequest _ => req.requestAddr = some m.yiaddr
   | _ => True) ∧
  m.reservedFlags = req.reservedFlags ∧
  (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0 && req.isInitRebootRequest
   then m.broadcast = true
   else m.broadcast = req.broadcast) ∧
  m.giaddr = req.giaddr ∧ m.chaddr = req.chaddr ∧
  m.msgType = some s.type ∧
  options ∧
  (∀ id, req.opts 61 = some id → m.opts 61 = some id) ∧
  m.serverId = some ip ∧
  (match s with
   | .offer _ | .ackRequest _ => (m.durationOpt 51).isSome
   | _ => True)

private theorem serverMustParts_iff (ip : IPv4) (s : ServerSend) (m : Message) :
    ServerSendMust (· = ip) s m ↔
      ServerMustParts ip s m (∀ c, (serverOptionRule s c).mustHold (m.has c)) := by
  have h : (∃ a, m.serverId = some a ∧ a = ip) ↔ m.serverId = some ip := by
    exact ⟨fun ⟨_, ha, rfl⟩ => ha, fun ha => ⟨ip, ha, rfl⟩⟩
  unfold ServerSendMust ServerMustParts
  dsimp only
  rw [h]
  cases s <;> rfl

private def decideServerMustParts (ip : IPv4) (s : ServerSend) (m : Message)
    (options : Prop) [Decidable options] : Decidable (ServerMustParts ip s m options) := by
  cases s <;> unfold ServerMustParts <;> infer_instance

@[no_expose] instance (ip : IPv4) (s : ServerSend) (m : Message) :
    Decidable (ServerSendMust (· = ip) s m) :=
  letI := @decideServerMustParts ip s m (∀ c, (serverOptionRule s c).mustHold (m.has c))
    (if h : isNak s = false then
      restrictedOptions (serverOptionRule s) m (fun c hc => serverOutside s h c hc (m.has c))
    else inferInstance)
  decidable_of_iff _ (serverMustParts_iff ip s m).symm

@[no_expose] instance (s : ServerSend) (m : Message) (d : Dest) :
    Decidable (ReplyDestOk (fun _ _ => true) s m d) := by
  cases s <;> unfold ReplyDestOk <;> dsimp only
  all_goals (repeat' split) <;> infer_instance

private def decideTimes (t1 t2 : Option Duration) :
    (l : Option Duration) → Decidable (match l with
      | some lease =>
        let e1 := t1.getD (lease.scale 4)
        let e2 := t2.getD (lease.scale 7)
        (durBefore e1 e2 = true ∧ durBefore e2 (lease.scale 8) = true) ∨
          (lease = .infinity ∧ e1 = .infinity ∧ e2 = .infinity)
      | none => ∀ a b, t1 = some a → t2 = some b → durBefore a b = true)
  | some lease => inferInstanceAs (Decidable (
      let e1 := t1.getD (lease.scale 4)
      let e2 := t2.getD (lease.scale 7)
      (durBefore e1 e2 = true ∧ durBefore e2 (lease.scale 8) = true) ∨
        (lease = .infinity ∧ e1 = .infinity ∧ e2 = .infinity)))
  | none =>
    decidable_of_iff (∀ a, t1 = some a → ∀ b, t2 = some b → durBefore a b = true)
      ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

@[no_expose] instance (m : Message) : Decidable (ServerTimesMust m) :=
  decideTimes ((m.durationOpt 58).map (Duration.scale 8)) ((m.durationOpt 59).map (Duration.scale 8))
    (m.durationOpt 51)

def replySize (wire : Bytes) : Option UInt16 → Prop
  | some n => wire.length + ipUdpHeaders ≤ n.toNat
  | none => wire.length + ipUdpHeaders ≤ 576

private instance (wire : Bytes) (limit : Option UInt16) : Decidable (replySize wire limit) := by
  cases limit <;> unfold replySize <;> infer_instance

private def MaskBeforeRouter (rd : Reading) : Prop :=
  rd.msg.has 1 = true → rd.msg.has 3 = true →
    rd.instances.findIdx (fun p => p.1 == 1) < rd.instances.findIdx (fun p => p.1 == 3)

def orderAfterReading : Except Reject Reading → Prop
  | .ok rd => MaskBeforeRouter rd
  | .error _ => True

private instance (result : Except Reject Reading) : Decidable (orderAfterReading result) := by
  cases result <;> unfold orderAfterReading MaskBeforeRouter <;> infer_instance

theorem serverBytes_iff (s : ServerSend) (wire : Bytes) :
    ServerBytesMust s wire ↔
      orderAfterReading (decode wire) ∧ replySize wire (s.req.u16Opt 57) := by
  unfold ServerBytesMust
  generalize decode wire = result
  cases result <;> simp only [orderAfterReading, MaskBeforeRouter, reduceCtorEq, false_implies,
    implies_true, Except.ok.injEq, forall_eq']
  all_goals rfl

@[no_expose] instance (s : ServerSend) (wire : Bytes) : Decidable (ServerBytesMust s wire) :=
  decidable_of_iff _ (serverBytes_iff s wire).symm

theorem wireReading_iff (wire : Bytes) :
    (∃ m, Dhcp.Conforms wire m) ↔
      (match decode wire with | .ok rd => rd.deviations = [] | .error _ => False) := by
  cases h : decode wire <;> simp [Dhcp.Conforms, h]

private instance (wire : Bytes) : Decidable (∃ m, Dhcp.Conforms wire m) :=
  @decidable_of_iff _ _ (wireReading_iff wire).symm
    (ifRead (fun rd => rd.deviations = []) (decode wire))

@[no_expose] instance (wire : Bytes) (dest : Dest) : Decidable (DatagramSizeOk wire dest) := by
  unfold DatagramSizeOk
  infer_instance

@[no_expose] instance (d : Datagram) : Decidable (WireConforms d) := by
  unfold WireConforms
  infer_instance

@[no_expose] instance (l : Link) (s : ClientSend) (d : Datagram) : Decidable (FromClient l s d) := by
  unfold FromClient
  dsimp only
  generalize decode d.wire = result
  split <;> infer_instance

@[no_expose] instance (l : Link) (s : ServerSend) (d : Datagram) : Decidable (FromServer l s d) := by
  unfold FromServer
  generalize decode d.wire = result
  cases result <;> infer_instance

def SessionPair (a b : Message) : Prop :=
  (∀ id, a.opts 61 = some id → b.opts 61 = some id) ∧
  (a.msgType = some .discover → ∀ l, a.opts 55 = some l →
    b.msgType = some .discover ∨ b.msgType = some .request ∨ b.msgType = some .inform →
    b.opts 55 = some l)

private instance (a b : Message) : Decidable (SessionPair a b) := by
  unfold SessionPair
  infer_instance

theorem clientSession_iff (ms : List Message) :
    ClientSessionMust ms ↔ ms.Pairwise SessionPair := by
  unfold ClientSessionMust
  rw [List.pairwise_iff_getElem]
  exact ⟨fun h i j hi hj lt => h i j lt hi hj, fun h i j lt hi hj => h i j hi hj lt⟩

@[no_expose] instance (ms : List Message) : Decidable (ClientSessionMust ms) :=
  decidable_of_iff _ (clientSession_iff ms).symm

@[no_expose] instance (d : Datagram) (P : Message → Prop) [DecidablePred P] : Decidable (WithMessage d P) :=
  ifRead (fun rd => P rd.msg) (decode d.wire)

@[no_expose] instance (l : Link) (c : LeaseCapture) : Decidable (LeaseExchange l c) := by
  unfold LeaseExchange
  infer_instance

@[no_expose] instance (l : Link) (c : LeaseCapture) : Decidable (LeaseConforms l c) := by
  unfold LeaseConforms
  infer_instance

@[no_expose] instance (l : Link) (ip : IPv4) (q r : Datagram) : Decidable (NakConforms l ip q r) := by
  unfold NakConforms
  infer_instance

def checkLease (l : Link) (c : LeaseCapture) : Bool := decide (LeaseConforms l c)

theorem checkLease_sound {l : Link} {c : LeaseCapture} (h : checkLease l c = true) :
    LeaseConforms l c := of_decide_eq_true h

theorem checkLease_complete {l : Link} {c : LeaseCapture} (h : LeaseConforms l c) :
    checkLease l c = true := decide_eq_true h

def checkNak (l : Link) (ip : IPv4) (q r : Datagram) : Bool := decide (NakConforms l ip q r)

theorem checkNak_sound {l : Link} {ip : IPv4} {q r : Datagram} (h : checkNak l ip q r = true) :
    NakConforms l ip q r := of_decide_eq_true h

theorem checkNak_complete {l : Link} {ip : IPv4} {q r : Datagram} (h : NakConforms l ip q r) :
    checkNak l ip q r = true := decide_eq_true h

end DhcpTrace
