import DhcpEngine.Lemmas.Client.Stage.Renew.Step

/-! # Facts every one-step stage of the lease timers and retransmission uses

The 'xid' a picked identifier gives (`xidMust_of_pick`), a step in a state
waiting for no answer (`retry_free`), the link of a step to the run before
it (`link_of_inv`) and the first step of a run (`head_of_inv`), the message
the client builds (`message_eq`) and the session options of a DHCPREQUEST
(`session_of_request`). `SendsOk` is what the encoder proves of every send
(`Conforms` and `DatagramSizeOk` of its octets). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section Facts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- Every send the client builds from `config` is a `Conforms` encoding of
its spec message that fits its datagram (the encoder's theorem, for the
octets `bytesOf` reads). -/
def SendsOk (config : ClientConfig) (vals : Slice U8) : Prop :=
  ∀ (c : Client B M V D W S OFFERS OUT) (kind : Kind) (send : Send),
    Client.message asRef cl inst c kind = ok send → c.config = config →
    Dhcp.Conforms (bytesOf config vals send) (DhcpEngineSend.sendToMessage config vals.val send) ∧
      Dhcp.DatagramSizeOk (bytesOf config vals send) (DhcpEngineSend.sendToDest send)

/-- `SendsOk` of a configuration `Client.new` accepted (`Inv.accepted`): the
encoder's `send_conforms_view` for every `Client.message` send. -/
theorem sendsOk_of_accepted (config : ClientConfig) (vals : Slice U8)
    (h : DhcpClientEncode.Accepted config vals.val) :
    SendsOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst config vals := by
  intro c kind send hm hc
  have hsh := DhcpClientEncode.message_shaped asRef cl inst c kind send hm
  rw [hc] at hsh
  exact DhcpClientEncode.send_conforms_view config vals h send hsh

/-- The message the client builds is `expectedSend` with its elapsed
seconds. -/
theorem message_eq (c : Client B M V D W S OFFERS OUT) (kind : Kind) (send : Send)
    (h : Client.message asRef cl inst c kind = ok send) :
    ∃ secs : U16, send = DhcpEngineSend.expectedSend c secs send kind ∧
      (secs.val = 0 ∨ secs.val = (c.now.val - c.started_at.val) / 1000) := by
  obtain ⟨secs, send', -, ⟨hm, hs, he⟩⟩ := DhcpEngineSend.message_spec asRef cl inst c kind
  rw [hm] at h
  obtain rfl := ok_inj h
  exact ⟨secs, he, hs⟩

/-- A picked 'xid' meets `Dhcp.XidMust` in a step that is not a start. -/
theorem xidMust_of_pick (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32)
    (hx : XidPick EInst entropy c x) (r : Dhcp.ClientRunStep) (hstart : r.e.isStart = false)
    (hout : ∀ y ∈ r.out, y.1.picksXid = true → y.2.1.xid = ofU32 x) :
    Dhcp.XidMust id (wordAt EInst entropy c.entropy_index) (c.last_xid.map ofU32) r := by
  intro y hy hpick
  rw [hout y hy hpick]
  unfold XidPick at hx
  split at hx
  · rename_i p _ hlast
    right; left
    refine ⟨hstart, ofU32 p, by rw [hlast]; rfl, ?_⟩
    rw [hx]
    exact DhcpEngineSend.u32Of_wrapping_add_one p
  · left
    unfold wordAt
    rw [hx, Result.match.ok]
    rfl

/-- A step from a state that waits for no answer meets
`Dhcp.ClientRetryDeadlineMust`. -/
theorem retry_free (src : Dhcp.RandomSource) (pre : List Dhcp.ClientRunStep)
    (r : Dhcp.ClientRunStep) (h : r.s.retryWaiting = false) :
    Dhcp.ClientRetryDeadlineMust src pol pre r := by
  unfold Dhcp.ClientRetryDeadlineMust
  split
  · trivial
  · intro _ hw
    rw [h] at hw
    cases hw

/-- A step from the client's state at its clock starts where the run's last
step ended, no earlier, and meets `Dhcp.ClientDeadlineMust`. -/
theorem link_of_inv (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T) (r : Dhcp.ClientRunStep)
    (hrs : r.s = stateOf asRef inst c g) (hrt : r.e.time = c.now.val) :
    ∀ p, (T.map (·.1)).getLast? = some p →
      p.s' = r.s ∧ Dhcp.ClientDeadlineMust p.e.time r ∧ p.e.time ≤ r.e.time := by
  intro p hp
  have hmem : p ∈ (T.map (·.1)).getLast? := hp
  obtain ⟨hps, hpt⟩ := hinv.last_state p hmem
  obtain ⟨hlease, -, -⟩ := hinv.due p hmem
  refine ⟨hps.trans hrs.symm, ?_, by rw [hrt]; exact hpt⟩
  intro l hl
  rw [hrs, ← hps] at hl
  obtain ⟨h1, h2, h3⟩ := hlease l hl
  refine ⟨fun t hb ht => ?_, fun t hb ht => ?_, fun t hb ht => ?_⟩
  · rw [hrt]; rw [hrs, ← hps] at hb; exact h1 hb t ht
  · rw [hrt]; rw [hrs, ← hps] at hb; exact h2 hb t ht
  · rw [hrt]; rw [hrs, ← hps] at hb; exact h3 hb t ht

/-- A client that has started makes no first step of a run. -/
theorem head_of_inv (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hph : c.phase ≠ .Stopped)
    (P : Prop) : T = [] → P := fun h => absurd (hinv.start h).1 hph

/-- A DHCPREQUEST with the configured parameter request list carries the
run's session options. -/
theorem session_of_request (config : ClientConfig) (vals : Slice U8) (send : Send)
    (hprl : send.prl = .Configured) :
    SessionFacts (sessionCid config vals) (sessionPrl config vals)
      (DhcpEngineSend.sendToMessage config vals.val send) := by
  refine ⟨by simp [DhcpEngineSend.sendToMessage, sessionCid],
    fun _ => by simp [DhcpEngineSend.sendToMessage, sessionPrl, hprl]⟩


theorem expiry_must_of (s : Dhcp.ClientState) (e : Dhcp.ClientEvent) (l : Lease B) (now : U64)
    (hsl : s.lease = some (leaseOf l)) (hexp : reachedB now l.expires = false)
    (ht : e.time = now.val) : Dhcp.ClientExpiryMust s e := by
  intro l' x _ hl' hx hle
  rw [hsl] at hl'
  obtain rfl := Option.some.inj hl'
  cases hle' : l.expires with
  | none => simp [leaseOf, hle'] at hx
  | some t =>
    simp only [leaseOf, hle', Option.map_some, Option.some.injEq] at hx
    rw [hle'] at hexp
    have := reachedB_false now t hexp
    omega

/-- A lease the client holds, under check or remembered, with its server a
host address, is not to the broadcast address. -/
theorem server_ne (c : Client B M V D W S OFFERS OUT) (l : Lease B) (hl : c.lease = some l)
    (hs : ∀ l, c.lease = some l ∨ c.remembered = some l ∨ c.candidate = some l →
      Dhcp.hostAddress (ofU32 l.server) = true) : l.server ≠ BROADCAST :=
  host_ne_broadcast l.server (hs l (Or.inl hl))


end Facts

end DhcpClientStageRenew
