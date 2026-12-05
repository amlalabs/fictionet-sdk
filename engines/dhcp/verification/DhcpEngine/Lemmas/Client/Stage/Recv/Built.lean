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

/-- Facts about a message accepted by `Received.new`. -/
structure BuiltFacts (m : Received B) where
  payload_slice : Slice U8
  as_ref : asRef.as_ref m.payload = ok payload_slice
  decode : dhcp.decode payload_slice = ok (.Ok m.reading)
  msg_type : (msgOf asRef m).msgType = some (typeOf m.reading.kind)
  xid : (msgOf asRef m).xid = ofU32 m.reading.header.xid
  yiaddr : (msgOf asRef m).yiaddr = ofU32 m.reading.header.yiaddr
  server_op : fromServer m.reading.kind = true → (msgOf asRef m).op = .bootReply

/-- What a built message is: its payload decodes to its reading, and the
spec's message has the reading's type, 'xid' and 'yiaddr', and is a
BOOTREPLY when its type is one a server sends. -/
theorem built_facts {m : Received B} (h : Built asRef m) :
    Nonempty (BuiltFacts asRef m) := by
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
      simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hp
      have hpay : m.payload = p := by subst hp; rfl
      have hread : m.reading = rd0 := by subst hp; rfl
      subst hpay hread
      obtain ⟨r', hr', hv⟩ := DhcpEngineValues.received_new_spec asRef m.payload sl hsl
      rw [hp0, Result.ok.injEq] at hr'
      subst hr'
      obtain ⟨-, hdec, rd, ⟨hrd, -, -, ⟨hmt, hop, -, ⟨-, -, hxid, ⟨-, -, -, ⟨-, hyi, -, -⟩⟩⟩⟩⟩⟩ := hv
      have hrd' : Dhcp.decode (ofBytes sl.val) = .ok rd := hrd
      have hmsg : msgOf asRef m = rd.msg := by
        unfold msgOf
        rw [hsl]
        simp only [Result.match.ok, hrd']
      exact ⟨{
        payload_slice := sl
        as_ref := hsl
        decode := hdec
        msg_type := by rw [hmsg, hmt]; cases m.reading.kind <;> rfl
        xid := by rw [hmsg, hxid]
        yiaddr := by rw [hmsg, hyi]
        server_op := fun hk => by
          rw [hmsg, hop]
          unfold dhcp.Message.direction_ok at hb
          have hfc : dhcp.MessageType.from_client m.reading.kind = ok false := by
            revert hk
            cases m.reading.kind <;> simp [fromServer, dhcp.MessageType.from_client]
          rw [hfc, bind_ok, Result.ok.injEq] at hb
          have hne : ¬ m.reading.header.op = 1#u8 := by simpa using hb
          simp [hne]
      }⟩

end Built

end DhcpClientRecv
