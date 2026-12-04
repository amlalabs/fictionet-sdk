import DhcpEngine.Lemmas.Client.Stage.Recv.Read
import DhcpEngine.Lemmas.Client.Run.Step

/-! # A received message, as `Received::new` built it

`Received`'s fields are private: the only way to make one is
`Received::new`, which keeps a payload that decodes and whose 'op' agrees
with its message type. `Built` says a message was made that way; under it
the codec's reading of the message and the spec's (`DhcpClientView.msgOf`)
agree on the fields the client acts on (`built_facts`), and the start of
`Client.input` (the transaction test, the index, `Client.identified`) has
the spec's meaning: it goes on exactly when the message matches the
client's state (`input_prefix_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

/-- The spec's message type of a codec message type. -/
def typeOf : dhcp.MessageType → Dhcp.MessageType
  | .Discover => .discover
  | .Offer => .offer
  | .Request => .request
  | .Decline => .decline
  | .Ack => .ack
  | .Nak => .nak
  | .Release => .release
  | .Inform => .inform

/-- A message type a server sends. -/
def fromServer : dhcp.MessageType → Bool
  | .Offer | .Ack | .Nak => true
  | _ => false

section Built

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- What a built message is: its payload decodes to its reading, and the
spec's message has the reading's type, 'xid' and 'yiaddr', and is a
BOOTREPLY when its type is one a server sends. -/
theorem built_facts {m : Received B} (h : Built asRef m) :
    ∃ sl, asRef.as_ref m.payload = ok sl ∧ dhcp.decode sl = ok (.Ok m.reading) ∧
      (msgOf asRef m).msgType = some (typeOf m.reading.kind) ∧
      (msgOf asRef m).xid = ofU32 m.reading.header.xid ∧
      (msgOf asRef m).yiaddr = ofU32 m.reading.header.yiaddr ∧
      (fromServer m.reading.kind = true → (msgOf asRef m).op = .bootReply) := by
  obtain ⟨p, hp⟩ := h
  have hp0 := hp
  unfold Received.new at hp
  obtain ⟨sl, hsl, hp⟩ := bind_eq_ok _ _ _ hp
  obtain ⟨r, -, hp⟩ := bind_eq_ok _ _ _ hp
  cases r with
  | Err e =>
    have : (none : Option (Received B)) = some m := Eq.mp Result.ok.injEq hp
    cases this
  | Ok rd0 =>
    obtain ⟨b, hb, hp⟩ := bind_eq_ok _ _ _ hp
    cases b with
    | false => simp at hp
    | true =>
      have hm : (some { payload := p, reading := rd0 } : Option (Received B)) = some m :=
        Eq.mp Result.ok.injEq (by simpa using hp)
      cases hm
      obtain ⟨r', hr', hv⟩ := DhcpEngineValues.received_new_spec asRef p sl hsl
      rw [hp0, Result.ok.injEq] at hr'
      subst hr'
      obtain ⟨-, hdec, rd, hrd, -, -, hmt, hop, -, -, -, hxid, -, -, -, -, hyi, -, -⟩ := hv
      have hrd' : Dhcp.decode (ofBytes sl.val) = .ok rd := hrd
      have hmsg : msgOf asRef ({ payload := p, reading := rd0 } : Received B) = rd.msg := by
        unfold msgOf
        rw [hsl]
        simp only [Result.match.ok, hrd']
      refine ⟨sl, hsl, hdec, ?_, ?_, ?_, ?_⟩
      · rw [hmsg, hmt]
        cases rd0.kind <;> rfl
      · rw [hmsg, hxid]
      · rw [hmsg, hyi]
      · intro hk
        rw [hmsg, hop]
        unfold dhcp.Message.direction_ok at hb
        have hfc : dhcp.MessageType.from_client rd0.kind = ok false := by
          revert hk
          cases rd0.kind <;> simp [fromServer, dhcp.MessageType.from_client]
        rw [hfc, bind_ok, Result.ok.injEq] at hb
        have hne : ¬ rd0.header.op = 1#u8 := by simpa using hb
        simp [hne]

end Built

end DhcpClientRecv
