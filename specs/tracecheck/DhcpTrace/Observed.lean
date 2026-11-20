module

public import DhcpTrace.Session
public import DhcpObserved
import all DhcpTrace.Decide
import all DhcpTrace.Session
import all DhcpProtoSpec
import all DhcpObserved

/-! A captured session against the Observed layer (`Dhcp.Observed`):
`SessionConforms` with the sender rules replaced by their observed forms
under the allowed relaxations. `sessionObserved_nil` shows that with no
relaxation it is `SessionConforms`, and `sessionObserved_mono` that allowing
more relaxations accepts more. A rejected session's relaxations are its
least set (`least_of_needs`) when the session is accepted with them and
rejected with all the others but any one of them. -/

@[expose] public section

namespace DhcpTrace
open Dhcp Dhcp.Observed

def FromClientObserved (allowed : List Relaxation) (link : Link) (send : ClientSend)
    (d : Datagram) : Prop :=
  let known := match send with
    | .discover _ | .requestInitReboot _ => none
    | _ => some link.serverIp
  match decode d.wire with
  | .ok rd =>
    ClientSendObserved allowed 1 link.clientMac send rd.msg ∧
    ClientDestOk send known d.destination
  | .error _ => False

def FromServerObserved (allowed : List Relaxation) (link : Link) (send : ServerSend)
    (d : Datagram) : Prop :=
  match decode d.wire with
  | .ok rd =>
    ServerSendObserved allowed (· = link.serverIp) send rd.msg ∧ ServerTimesMust rd.msg ∧
    ServerBytesMust send d.wire ∧
    ReplyDestObserved allowed (fun _ _ => true) send rd.msg d.destination
  | .error _ => False

def RoleObserved (allowed : List Relaxation) (link : Link) (steps : List Step) (d : Datagram) :
    Role → Prop
  | .discover => FromClientObserved allowed link (.discover d.destination.dstIp) d
  | .selecting o q =>
    withStep steps q fun disc => withMsgAt steps q fun dm => withMsgAt steps o fun off =>
      FromClientObserved allowed link
        (.requestSelecting off dm.secs disc.datagram.destination.dstIp false) d
  | .initReboot a => FromClientObserved allowed link (.requestInitReboot a) d
  | .renewing k => withMsgAt steps k fun ack =>
      FromClientObserved allowed link (.requestRenewing ack.yiaddr link.serverIp) d
  | .rebinding k => withMsgAt steps k fun ack =>
      FromClientObserved allowed link (.requestRebinding ack.yiaddr) d
  | .decline k => withMsgAt steps k fun ack =>
      FromClientObserved allowed link (.decline ack.yiaddr link.serverIp) d
  | .release k => withMsgAt steps k fun ack =>
      FromClientObserved allowed link (.release ack.yiaddr link.serverIp) d
  | .inform a => FromClientObserved allowed link (.inform a) d
  | .offer r => withMsgAt steps r fun req => FromServerObserved allowed link (.offer req) d
  | .ackRequest r => withMsgAt steps r fun req =>
      FromServerObserved allowed link (.ackRequest req) d
  | .ackInform r => withMsgAt steps r fun req =>
      FromServerObserved allowed link (.ackInform req) d
  | .nak r => withMsgAt steps r fun req => FromServerObserved allowed link (.nak req) d

/-- `SessionConforms` with the observed sender rules. -/
def SessionObserved (allowed : List Relaxation) (link : Link) (steps : List Step) : Prop :=
  (∀ s ∈ steps, WireConforms s.datagram) ∧
  ClientSessionMust (clientMessages (clientDatagrams steps)) ∧
  ∀ i (h : i < steps.length), RoleObserved allowed link steps steps[i].datagram steps[i].role

/-! ### No relaxation is the RFC relation -/

theorem fromClientObserved_nil (link : Link) (send : ClientSend) (d : Datagram) :
    FromClientObserved [] link send d ↔ FromClient link send d := by
  unfold FromClientObserved FromClient
  dsimp only
  generalize decode d.wire = result
  cases result with
  | error => exact Iff.rfl
  | ok rd => exact and_congr_left fun _ => clientSendObserved_nil _ _ _ _

theorem fromServerObserved_nil (link : Link) (send : ServerSend) (d : Datagram) :
    FromServerObserved [] link send d ↔ FromServer link send d := by
  unfold FromServerObserved FromServer
  generalize decode d.wire = result
  cases result with
  | error => exact Iff.rfl
  | ok rd =>
    exact and_congr (serverSendObserved_nil _ _ _) (and_congr Iff.rfl (and_congr Iff.rfl
      (replyDestObserved_nil _ _ _ _)))

theorem roleObserved_nil (link : Link) (steps : List Step) (d : Datagram) (r : Role) :
    RoleObserved [] link steps d r ↔ RoleOk link steps d r := by
  cases r <;> simp only [RoleObserved, RoleOk, fromClientObserved_nil, fromServerObserved_nil]

theorem sessionObserved_nil (link : Link) (steps : List Step) :
    SessionObserved [] link steps ↔ SessionConforms link steps := by
  simp only [SessionObserved, SessionConforms, roleObserved_nil]

/-! ### More relaxations accept more -/

private theorem withStep_imp {steps : List Step} {i : Nat} {P Q : Step → Prop}
    (h : ∀ s, P s → Q s) : withStep steps i P → withStep steps i Q := by
  unfold withStep
  split
  · exact h _
  · exact id

private theorem withMsgAt_imp {steps : List Step} {i : Nat} {P Q : Message → Prop}
    (h : ∀ m, P m → Q m) : withMsgAt steps i P → withMsgAt steps i Q := by
  unfold withMsgAt
  split
  · exact h _
  · exact id

theorem fromClientObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {link : Link} {send : ClientSend} {d : Datagram} :
    FromClientObserved a link send d → FromClientObserved b link send d := by
  unfold FromClientObserved
  dsimp only
  generalize decode d.wire = result
  cases result with
  | error => exact id
  | ok rd => exact fun ⟨h1, h2⟩ => ⟨clientSendObserved_mono hab h1, h2⟩

theorem fromServerObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {link : Link} {send : ServerSend} {d : Datagram} :
    FromServerObserved a link send d → FromServerObserved b link send d := by
  unfold FromServerObserved
  generalize decode d.wire = result
  cases result with
  | error => exact id
  | ok rd =>
    exact fun ⟨h1, h2, h3, h4⟩ =>
      ⟨serverSendObserved_mono hab h1, h2, h3, replyDestObserved_mono hab h4⟩

theorem roleObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {link : Link} {steps : List Step} {d : Datagram} (r : Role) :
    RoleObserved a link steps d r → RoleObserved b link steps d r := by
  have c := fun {s} => @fromClientObserved_mono a b hab link s d
  have v := fun {s} => @fromServerObserved_mono a b hab link s d
  cases r with
  | discover | initReboot | inform => exact c
  | selecting o q =>
    exact withStep_imp fun _ => withMsgAt_imp fun _ => withMsgAt_imp fun _ => c
  | renewing | rebinding | decline | release => exact withMsgAt_imp fun _ => c
  | offer | ackRequest | ackInform | nak => exact withMsgAt_imp fun _ => v

theorem sessionObserved_mono {a b : List Relaxation} (hab : ∀ x, x ∈ a → x ∈ b)
    {link : Link} {steps : List Step} :
    SessionObserved a link steps → SessionObserved b link steps :=
  fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i h => roleObserved_mono hab _ (h3 i h)⟩

/-- A session accepted with `need`, and rejected with all relaxations but
any one of `need`, is accepted only by lists that hold all of `need`: `need`
is the least set of relaxations that accepts it. -/
theorem least_of_needs {need : List Relaxation} {link : Link} {steps : List Step}
    (hneed : ∀ r ∈ need, ¬ SessionObserved (Relaxation.all.erase r) link steps) :
    ∀ allowed, SessionObserved allowed link steps → ∀ r ∈ need, r ∈ allowed := by
  intro allowed h r hr
  refine Classical.byContradiction fun hn => hneed r hr (sessionObserved_mono ?_ h)
  intro x hx
  have hne : x ≠ r := fun e => hn (e ▸ hx)
  exact (List.mem_erase_of_ne hne).mpr (Relaxation.mem_all x)

/-! ### Deciding it -/

private def ClientObservedParts (allowed : List Relaxation) (htype : UInt8) (hw : Bytes)
    (s : ClientSend) (m : Message) (options : Prop) : Prop :=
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
     m.requestedIp = some offer.yiaddr ∧ (retry = false → m.xid = offer.xid) ∧
     Relaxed allowed .requestSecsDiffers (m.secs = secs) True
   | .requestInitReboot a => m.requestedIp = some a
   | .decline a srv =>
     m.requestedIp = some a ∧ m.serverId = some srv ∧
     Relaxed allowed .releaseDeclineSecs (m.secs = 0) True ∧ m.broadcast = false
   | .release _ srv =>
     m.serverId = some srv ∧ Relaxed allowed .releaseDeclineSecs (m.secs = 0) True ∧
     m.broadcast = false
   | _ => True)

private def decideClientObservedParts (allowed : List Relaxation) (htype : UInt8) (mac : Bytes)
    (s : ClientSend) (m : Message) (options : Prop) [Decidable options] :
    Decidable (ClientObservedParts allowed htype mac s m options) := by
  cases s <;> unfold ClientObservedParts <;> infer_instance

@[no_expose] instance (allowed : List Relaxation) (htype : UInt8) (mac : Bytes) (s : ClientSend)
    (m : Message) : Decidable (ClientSendObserved allowed htype mac s m) :=
  @decideClientObservedParts allowed htype mac s m (∀ c, (clientOptionRule s c).mustHold (m.has c))
    (if h : s.declineOrRelease = false then
      restrictedOptions (clientOptionRule s) m (fun c hc => clientOutside s h c hc (m.has c))
    else inferInstance)

/-- The relaxed option rule of `ServerSendObserved` at one code, as a test. -/
private def observedOption (allowed : List Relaxation) (s : ServerSend) (m : Message)
    (c : UInt8) : Bool :=
  optionMust (serverOptionRule s) m c ||
    (decide (Relaxation.clientIdNotEchoed ∈ allowed) && c == 61 && !m.has 61)

private theorem observedOption_iff (allowed : List Relaxation) (s : ServerSend) (m : Message)
    (c : UInt8) :
    Relaxed allowed .clientIdNotEchoed ((serverOptionRule s c).mustHold (m.has c))
        (c = 61 ∧ m.has 61 = false) ↔ observedOption allowed s m c = true := by
  simp only [Relaxed, observedOption, optionMust_iff, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', and_assoc]

private def observedOptions (allowed : List Relaxation) (s : ServerSend) (m : Message) :
    Decidable (∀ c, Relaxed allowed .clientIdNotEchoed ((serverOptionRule s c).mustHold (m.has c))
      (c = 61 ∧ m.has 61 = false)) :=
  if h : isNak s = false then
    decidable_of_iff _ ((boundedOptions_iff (observedOption allowed s m) (fun c hc => by
        simp only [observedOption, Bool.or_eq_true]
        exact .inl ((optionMust_iff _ m c).mp (serverOutside s h c hc (m.has c))))).symm.trans
      (by simp only [observedOption_iff]))
  else
    decidable_of_iff _ ((forallOctet_iff (observedOption allowed s m)).symm.trans
      (by simp only [observedOption_iff]))

/-- At this link the server identifier witness is the configured server IP. -/
private def ServerObservedParts (allowed : List Relaxation) (ip : IPv4) (s : ServerSend)
    (m : Message) (options : Prop) : Prop :=
  let req := s.req
  req.msgType = some s.reqType ∧
  m.op = .bootReply ∧
  m.htype = req.htype ∧ m.hlen = req.hlen ∧
  m.hops = 0 ∧ m.xid = req.xid ∧
  Relaxed allowed .secsCopied (m.secs = 0) (m.secs = req.secs) ∧
  (match s with
   | .offer _ => m.ciaddr = 0
   | .ackRequest _ | .ackInform _ => m.ciaddr = req.ciaddr ∨ m.ciaddr = 0
   | .nak _ => m.ciaddr = 0) ∧
  (match s with
   | .nak _ => m.yiaddr = 0 ∧ m.siaddr = 0
   | .ackRequest _ => req.requestAddr = some m.yiaddr
   | _ => True) ∧
  m.reservedFlags = req.reservedFlags ∧
  Relaxed allowed .nakBroadcastFlag
    (if (match s with | .nak _ => true | _ => false) && req.giaddr != 0 && req.isInitRebootRequest
     then m.broadcast = true
     else m.broadcast = req.broadcast)
    (s.type = .nak ∧ m.broadcast = true) ∧
  m.giaddr = req.giaddr ∧ m.chaddr = req.chaddr ∧
  m.msgType = some s.type ∧
  options ∧
  (∀ id, req.opts 61 = some id →
    Relaxed allowed .clientIdNotEchoed (m.opts 61 = some id) (m.has 61 = false)) ∧
  m.serverId = some ip ∧
  (match s with
   | .offer _ | .ackRequest _ => (m.durationOpt 51).isSome
   | _ => True)

private theorem serverObservedParts_iff (allowed : List Relaxation) (ip : IPv4) (s : ServerSend)
    (m : Message) :
    ServerSendObserved allowed (· = ip) s m ↔
      ServerObservedParts allowed ip s m (∀ c, Relaxed allowed .clientIdNotEchoed
        ((serverOptionRule s c).mustHold (m.has c)) (c = 61 ∧ m.has 61 = false)) := by
  have h : (∃ a, m.serverId = some a ∧ a = ip) ↔ m.serverId = some ip := by
    exact ⟨fun ⟨_, ha, rfl⟩ => ha, fun ha => ⟨ip, ha, rfl⟩⟩
  unfold ServerSendObserved ServerObservedParts
  dsimp only
  rw [h]
  cases s <;> rfl

private def decideServerObservedParts (allowed : List Relaxation) (ip : IPv4) (s : ServerSend)
    (m : Message) (options : Prop) [Decidable options] :
    Decidable (ServerObservedParts allowed ip s m options) := by
  cases s <;> unfold ServerObservedParts <;> infer_instance

@[no_expose] instance (allowed : List Relaxation) (ip : IPv4) (s : ServerSend) (m : Message) :
    Decidable (ServerSendObserved allowed (· = ip) s m) :=
  letI := @decideServerObservedParts allowed ip s m _ (observedOptions allowed s m)
  decidable_of_iff _ (serverObservedParts_iff allowed ip s m).symm

@[no_expose] instance (allowed : List Relaxation) (s : ServerSend) (m : Message) (d : Dest) :
    Decidable (ReplyDestObserved allowed (fun _ _ => true) s m d) := by
  unfold ReplyDestObserved
  have : Decidable (ReplyDestOk (fun _ _ => false) s m d) := by
    cases s <;> unfold ReplyDestOk <;> dsimp only
    all_goals (repeat' split) <;> infer_instance
  infer_instance

@[no_expose] instance (allowed : List Relaxation) (l : Link) (s : ClientSend) (d : Datagram) :
    Decidable (FromClientObserved allowed l s d) := by
  unfold FromClientObserved
  dsimp only
  generalize decode d.wire = result
  split <;> infer_instance

@[no_expose] instance (allowed : List Relaxation) (l : Link) (s : ServerSend) (d : Datagram) :
    Decidable (FromServerObserved allowed l s d) := by
  unfold FromServerObserved
  generalize decode d.wire = result
  cases result <;> infer_instance

@[no_expose] instance (allowed : List Relaxation) (link : Link) (steps : List Step) (d : Datagram)
    (r : Role) : Decidable (RoleObserved allowed link steps d r) := by
  cases r <;> dsimp only [RoleObserved] <;> infer_instance

@[no_expose] instance (allowed : List Relaxation) (link : Link) (steps : List Step) :
    Decidable (SessionObserved allowed link steps) := by
  unfold SessionObserved
  infer_instance

end DhcpTrace
