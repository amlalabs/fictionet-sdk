import DhcpBehavior

/-!
# The DHCP server rules, proved about themselves

Properties of the server step of `DhcpBehavior` (RFC 2131 §3.1, §3.2, §3.4,
§4.2, §4.3), from the rules alone.

* Never stuck. On every request, from every database, some reply (or
  silence) and some new database meet every server rule
  (`server_step_total`). The step this builds does the work the rules require
  of it: it marks a declined address not available, releases a released lease,
  and answers a DHCPINFORM whenever a reply exists that meets every rule.
* Doing nothing does not meet the rules. A server that leaves its database as
  it was on a DHCPDECLINE breaks RFC 2131 §4.3.3 (`decline_marks`,
  `idle_fails_decline`), and one that stays silent on a DHCPINFORM it can
  answer breaks §4.3.5 (`inform_answers`). Silence on DHCPDISCOVER and
  DHCPREQUEST is allowed by §4.2 ("DHCP servers are not required to respond
  to every DHCPDISCOVER and DHCPREQUEST message they receive";
  `discover_silence_allowed`, `request_silence_allowed`), and §4.3.2 requires
  it for an INIT-REBOOT request from a client the server has no record of
  (`initReboot_unknown_silent`).
-/

namespace Dhcp

theorem ServerSendMust.option_rules {self : IPv4 → Prop} {s : ServerSend} {m : Message}
    (send : ServerSendMust self s m) : ∀ c, (serverOptionRule s c).mustHold (m.has c) := by
  unfold ServerSendMust at send
  iterate 14 (replace send := send.2)
  exact send.1

theorem ServerSendMust.transaction_id {self : IPv4 → Prop} {s : ServerSend} {m : Message}
    (send : ServerSendMust self s m) : m.xid = s.req.xid := by
  obtain ⟨_, _, _, _, _, xid, _⟩ := send
  exact xid

/-- The database after a DHCPDECLINE: if the message names this server
(option 54) and an address that is the client's (`ServerDb.holds`), mark
the declined address not available (§4.3.3) with timestamp `now` and mark
any matching binding released; otherwise leave the database unchanged. -/
noncomputable def declined (self : IPv4 → Prop) (now : Nat) (db : ServerDb) (k : ClientKey)
    (req : Message) : ServerDb :=
  open Classical in
  match req.serverId with
  | some sid =>
    if self sid ∧ (∃ a, req.requestedIp = some a ∧ db.holds now k a) then
      { db with
        unavailable := fun a => db.unavailable a ∨ req.requestedIp = some a
        declinedAt := fun a => if req.requestedIp = some a then some now else db.declinedAt a
        binding := fun k' =>
          if k' = k then
            match db.binding k with
            | some b => if req.requestedIp = some b.addr then some { b with released := true } else some b
            | none => none
          else db.binding k' }
    else db
  | none => db

/-- The database after a DHCPRELEASE: if the message names this server
(option 54), mark the client's binding for the released address released
(§4.3.4); otherwise leave the database unchanged. -/
noncomputable def released (self : IPv4 → Prop) (db : ServerDb) (k : ClientKey) (req : Message) :
    ServerDb :=
  open Classical in
  match req.serverId with
  | some sid =>
    if self sid then
      { db with binding := fun k' =>
          if k' = k then
            match db.binding k with
            | some b => if b.addr = req.ciaddr then some { b with released := true } else some b
            | none => none
          else db.binding k' }
    else db
  | none => db

/-- `declined` is a step the rules allow on a DHCPDECLINE. -/
theorem declined_step (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (iface : IPv4)
    (db : ServerDb) (req : Message) (hop : req.op = .bootRequest)
    (hmt : req.msgType = some .decline) :
    ServerStep self cfg now iface db req none (declined self now db (cfg.key req iface) req) := by
  classical
  have same : db.sameLeases db := ⟨rfl, rfl, rfl⟩
  unfold ServerStep; rw [hop, hmt]
  refine ⟨rfl, ?_⟩
  cases hs : req.serverId with
  | none => simp only [declined, hs]; exact same
  | some sid =>
    refine ⟨fun hself => ⟨fun hown => ?_, fun hn => ?_⟩,
      fun hn => by simp only [declined, hs]; rw [ite_eq_right (fun h => hn h.1)]; exact same⟩
    · simp only [declined, hs]; rw [ite_eq_left ⟨hself, hown⟩]
      refine ⟨fun _ => Iff.rfl, fun _ => rfl, ?_, fun k' hk => by simp [hk]⟩
      cases hb : db.binding (cfg.key req iface) with
      | none => simp
      | some b =>
        dsimp only
        split
        · right; simp
        · simp
    · simp only [declined, hs]; rw [ite_eq_right (fun h => hn h.2)]; exact same

/-- On every request, from every database, some reply and new database meet
every server rule. -/
theorem server_step_total (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (iface : IPv4)
    (db : ServerDb) (req : Message) :
    ∃ reply db', ServerStepOk self cfg now iface db req reply db' := by
  classical
  have silent : ∀ db', ServerStep self cfg now iface db req none db' →
      ∃ reply db'', ServerStepOk self cfg now iface db req reply db'' :=
    fun db' h => ⟨none, db', h, fun _ hx => by cases hx⟩
  have same : db.sameLeases db := ⟨rfl, rfl, rfl⟩
  cases hop : req.op with
  | bootReply =>
    apply silent db
    unfold ServerStep; rw [hop]
    cases hmt : req.msgType with
    | none => exact ⟨rfl, same⟩
    | some t => cases t <;> exact ⟨rfl, same⟩
  | bootRequest =>
    cases hmt : req.msgType with
    | none =>
      apply silent db
      unfold ServerStep; rw [hop, hmt]
      exact ⟨rfl, same⟩
    | some t =>
      cases t with
      | discover =>
        apply silent db
        unfold ServerStep; rw [hop, hmt]
        exact ⟨same, Or.inl rfl⟩
      | request =>
        apply silent db
        unfold ServerStep; rw [hop, hmt]
        dsimp only
        cases h54 : req.has 54
        · simp [same]
        · cases hs : req.serverId <;> simp [same]
      | decline =>
        exact silent _ (declined_step self cfg now iface db req hop hmt)
      | release =>
        apply silent (released self db (cfg.key req iface) req)
        unfold ServerStep; rw [hop, hmt]
        refine ⟨rfl, ?_⟩
        cases hs : req.serverId with
        | none => unfold released; rw [hs]; exact same
        | some sid =>
          refine ⟨fun hself => ?_, fun hn => by unfold released; rw [hs]; simp [hn, same]⟩
          unfold released; rw [hs]
          simp only [hself, ↓reduceIte]
          refine ⟨trivial, trivial, ?_, fun k' hk => by simp [hk]⟩
          cases hb : db.binding (cfg.key req iface) with
          | none => simp
          | some b =>
            dsimp only
            split
            · right; simp
            · simp
      | inform =>
        by_cases hx : ∃ x : ServerSend × Message × Bytes × Dest, x.1 = .ackInform req ∧
            ServerReplyOk self cfg iface db req x
        · obtain ⟨x, hx1, hx2⟩ := hx
          refine ⟨some x, db, ?_, fun y hy => by cases hy; exact hx2⟩
          unfold ServerStep; rw [hop, hmt]
          refine ⟨same, Or.inr ⟨x.2.1, ?_⟩⟩
          simp [hx1]
        · apply silent db
          unfold ServerStep; rw [hop, hmt]
          exact ⟨same, Or.inl ⟨rfl, hx⟩⟩
      | offer | ack | nak =>
        apply silent db
        unfold ServerStep; rw [hop, hmt]
        exact ⟨rfl, same⟩

/-! ## Doing nothing does not meet the rules -/

/-- A DHCPDECLINE naming this server and an address that is the client's
marks that address not available (§4.3.3: "The server MUST mark the network
address as not available"). -/
theorem decline_marks {self : IPv4 → Prop} {cfg : ServerConfig} {now : Nat} {iface : IPv4}
    {db db' : ServerDb} {req : Message} {reply : Option (ServerSend × Message)} {a sid : IPv4}
    (hop : req.op = .bootRequest) (ht : req.msgType = some .decline)
    (hs : req.serverId = some sid) (hself : self sid)
    (ha : req.requestedIp = some a) (hown : db.holds now (cfg.key req iface) a)
    (h : ServerStep self cfg now iface db req reply db') :
    db'.unavailable a := by
  unfold ServerStep at h
  rw [hop, ht] at h
  dsimp only at h
  rw [hs] at h
  exact (((h.2.1 hself).1 ⟨a, ha, hown⟩).1 a).2 (Or.inr ha)

/-- A DHCPDECLINE naming this server and an address that is not the
client's leaves the leases as they were (§3.1 step 4: such a message refers
to no lease of the client's). -/
theorem decline_of_another_keeps {self : IPv4 → Prop} {cfg : ServerConfig} {now : Nat}
    {iface : IPv4} {db db' : ServerDb} {req : Message} {reply : Option (ServerSend × Message)}
    {sid : IPv4} (hop : req.op = .bootRequest) (ht : req.msgType = some .decline)
    (hs : req.serverId = some sid) (hself : self sid)
    (hn : ¬ ∃ a, req.requestedIp = some a ∧ db.holds now (cfg.key req iface) a)
    (h : ServerStep self cfg now iface db req reply db') : db.sameLeases db' := by
  unfold ServerStep at h
  rw [hop, ht] at h
  dsimp only at h
  rw [hs] at h
  exact (h.2.1 hself).2 hn

/-- A server that leaves its database as it was fails the rules on a
DHCPDECLINE addressed to it of an address of the client's it had not
marked. -/
theorem idle_fails_decline (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (iface : IPv4)
    (db : ServerDb) (req : Message) (a sid : IPv4) (hop : req.op = .bootRequest)
    (ht : req.msgType = some .decline) (hs : req.serverId = some sid) (hself : self sid)
    (ha : req.requestedIp = some a) (hown : db.holds now (cfg.key req iface) a)
    (hn : ¬ db.unavailable a)
    (reply : Option (ServerSend × Message)) : ¬ ServerStep self cfg now iface db req reply db :=
  fun h => hn (decline_marks hop ht hs hself ha hown h)

/-- A DHCPDECLINE of 192.0.2.10, as RFC 2131 Table 5 has a client send it
('requested IP address' MUST, 'server identifier' MUST). -/
def exDecline : Message :=
  { Examples.discoverMessage with
    opts := collect [(53, [4]), (50, [192, 0, 2, 10]), (54, [192, 0, 2, 1])] }

/-- A database whose only record is 192.0.2.10 offered to client `k`. -/
def offeredTo (k : ClientKey) : ServerDb :=
  { binding := fun _ => none, unavailable := fun _ => False,
    offered := fun a => if a = 0xC000020A then some k else none }

/-- The premises of `idle_fails_decline` hold: the worked DHCPDECLINE, from
the client 192.0.2.10 is offered to. -/
theorem idle_fails_decline_premise (cfg : ServerConfig) (now : Nat) (iface : IPv4) :
    exDecline.op = .bootRequest ∧ exDecline.msgType = some .decline ∧
      exDecline.serverId = some 0xC0000201 ∧ exDecline.requestedIp = some 0xC000020A ∧
      (offeredTo (cfg.key exDecline iface)).holds now (cfg.key exDecline iface) 0xC000020A ∧
      ¬ (offeredTo (cfg.key exDecline iface)).unavailable 0xC000020A :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    Or.inr (by simp [offeredTo]), id⟩

/-- The premises of `decline_of_another_keeps` hold: the worked
DHCPDECLINE, from a client other than the one 192.0.2.10 is offered to,
names nothing of its own. -/
theorem decline_of_another_premise (cfg : ServerConfig) (now : Nat) (iface : IPv4)
    (other : ClientKey) (hk : other ≠ cfg.key exDecline iface) :
    ¬ ∃ a, exDecline.requestedIp = some a ∧
      (offeredTo other).holds now (cfg.key exDecline iface) a := by
  rintro ⟨a, ha, hb | hb⟩
  · obtain ⟨b, hb, -⟩ := hb
    simp [ServerDb.active, offeredTo] at hb
  · simp only [offeredTo] at hb
    split at hb
    · exact hk (Option.some.inj hb)
    · cases hb

/-- A server that can answer a DHCPINFORM with a reply that meets every rule
answers it: silence is not allowed (§4.3.5: "The server responds to a
DHCPINFORM message by sending a DHCPACK message"). -/
theorem inform_answers {self : IPv4 → Prop} {cfg : ServerConfig} {now : Nat} {iface : IPv4}
    {db db' : ServerDb} {req : Message} (hop : req.op = .bootRequest)
    (ht : req.msgType = some .inform)
    (hx : ∃ x, x.1 = .ackInform req ∧ ServerReplyOk self cfg iface db req x) :
    ¬ ServerStep self cfg now iface db req none db' := by
  intro h
  unfold ServerStep at h
  rw [hop, ht] at h
  rcases h.2 with ⟨_, hn⟩ | ⟨_, hs⟩
  · exact hn hx
  · cases hs

/-- §4.2: silence on a DHCPDISCOVER meets the rules. -/
theorem discover_silence_allowed (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat)
    (iface : IPv4) (db : ServerDb) (req : Message) (hop : req.op = .bootRequest)
    (ht : req.msgType = some .discover) : ServerStepOk self cfg now iface db req none db := by
  refine ⟨?_, fun _ hx => by cases hx⟩
  unfold ServerStep; rw [hop, ht]
  exact ⟨⟨rfl, rfl, rfl⟩, Or.inl rfl⟩

/-- §4.2: silence on a DHCPREQUEST meets the rules. -/
theorem request_silence_allowed (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat)
    (iface : IPv4) (db : ServerDb) (req : Message) (hop : req.op = .bootRequest)
    (ht : req.msgType = some .request) : ServerStepOk self cfg now iface db req none db := by
  refine ⟨?_, fun _ hx => by cases hx⟩
  unfold ServerStep; rw [hop, ht]
  dsimp only
  cases h54 : req.has 54
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ _ _ => rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp only [↓reduceIte]
    cases hs : req.serverId with
    | some sid => exact ⟨fun _ => Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | none => exact ⟨rfl, rfl, rfl, rfl⟩

/-- §4.3.2: "If the DHCP server has no record of this client, then it MUST
remain silent": an INIT-REBOOT DHCPREQUEST from a client with no binding, for
an address on the right network, gets no reply. -/
theorem initReboot_unknown_silent {self : IPv4 → Prop} {cfg : ServerConfig} {now : Nat}
    {iface : IPv4} {db db' : ServerDb} {req : Message} {reply : Option (ServerSend × Message)}
    (hop : req.op = .bootRequest) (ht : req.msgType = some .request)
    (hi : req.isInitRebootRequest = true)
    (hb : db.binding (cfg.key req iface) = none)
    (hn : ∀ r, req.requestedIp = some r → cfg.onSubnet (netOf req iface) r)
    (h : ServerStep self cfg now iface db req reply db') : reply = none := by
  unfold ServerStep at h
  rw [hop, ht] at h
  dsimp only at h
  have h54 : req.has 54 = false := by
    simp [Message.isInitRebootRequest] at hi
    exact hi.2.1
  simp only [h54, Bool.false_eq_true, ↓reduceIte] at h
  exact h.1 hi hb hn

/-- A run that meets `ServerRunSendShould` returns both timers wherever a
reply can carry them. -/
theorem run_send_should_timers_both {self : IPv4 → Prop} {cfg : ServerConfig}
    {run : List ServerRunStep} (h : ServerRunSendShould self cfg run) :
    ServerRunTimersBoth self cfg run := by
  intro i hi
  have hs := h i hi
  revert hs
  split
  next rxIface req x _ =>
    intro hs want hsel hp
    obtain ⟨_, h', -⟩ := hs want hsel
    rcases x with ⟨s, m, rest⟩
    cases s with
    | offer _ => exact send_should_timers_both h' (Or.inl rfl) hp
    | ackRequest _ => exact send_should_timers_both h' (Or.inr rfl) hp
    | ackInform _ => trivial
    | nak _ => trivial
  · intro _
    trivial

#print axioms run_send_should_timers_both
#print axioms server_step_total
#print axioms decline_marks
#print axioms idle_fails_decline
#print axioms idle_fails_decline_premise
#print axioms inform_answers
#print axioms discover_silence_allowed
#print axioms request_silence_allowed
#print axioms initReboot_unknown_silent

end Dhcp
