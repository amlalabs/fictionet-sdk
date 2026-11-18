import DhcpClientRead

/-! # The messages the engine takes

`Received::new` is the only way to make a `Received`. `received_new_spec`:
it gives a message exactly when the payload is `Deliverable` (it decodes,
and its 'op' agrees with its message type, RFC 2131 section 3.1), and the
message it gives holds the payload with the translated decoder's reading
of it (`Decoded`). So every stored message meets `Decoded` and
`Deliverable` by construction. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

theorem from_client_spec (k : fictionet_proto_dhcp.dhcp.MessageType) :
    fictionet_proto_dhcp.dhcp.MessageType.from_client k =
      ok (DhcpDecode.typeOf k).fromClient := by
  cases k <;> rfl

theorem direction_ok_spec (b : Dhcp.Bytes) (m : fictionet_proto_dhcp.dhcp.Message) :
    fictionet_proto_dhcp.dhcp.Message.direction_ok m =
      ok (((DhcpDecode.messageOf b m).op == .bootRequest) == (DhcpDecode.typeOf m.kind).fromClient) := by
  unfold fictionet_proto_dhcp.dhcp.Message.direction_ok
  rw [from_client_spec, bind_ok]
  simp only [DhcpDecode.messageOf]
  by_cases h : m.header.op = 1#u8
  · simp [h]
  · simp [h]
    cases (DhcpDecode.typeOf m.kind).fromClient <;> rfl

/-- The direction check on the translated reading is the spec's. -/
theorem direction_ok_reading {b : Dhcp.Bytes} {m : fictionet_proto_dhcp.dhcp.Message}
    {rd : Dhcp.Reading} (hmsg : rd.msg = DhcpDecode.messageOf b m)
    (htype : rd.msg.msgType = some (DhcpDecode.typeOf m.kind)) :
    fictionet_proto_dhcp.dhcp.Message.direction_ok m = ok (DhcpDirection.directionOk rd.msg) := by
  rw [direction_ok_spec b, DhcpDirection.directionOk, htype, hmsg]

variable {B : Type} {inst : core.convert.AsRef B (Slice U8)} {bytes : B → Slice U8}

/-- `Received::new` gives a message exactly for a deliverable payload, and
the message holds the payload with its decoded reading. -/
theorem received_new_spec (hb : AsBytes inst bytes) (p : B) :
    ∃ r, Received.new inst p = ok r ∧
      match r with
      | some m => m.payload = p ∧ Decoded bytes m ∧
          DhcpEngineSpec.Interface.Deliverable (DhcpDecode.wire (bytes p)) (wireOf bytes m)
      | none => ∀ w, ¬ DhcpEngineSpec.Interface.Deliverable (DhcpDecode.wire (bytes p)) w := by
  unfold Received.new
  rw [hb p, bind_ok]
  obtain ⟨r, hr, hv⟩ := DhcpDecode.decode_spec (bytes p)
  rw [hr, bind_ok]
  cases r with
  | Err e =>
    refine ⟨none, rfl, ?_⟩
    rintro w ⟨rd, hd, -, -⟩
    rw [hv] at hd
    cases hd
  | Ok m =>
    obtain ⟨rd, hd, hmsg, htype⟩ := hv
    dsimp only
    rw [direction_ok_reading hmsg htype, bind_ok]
    have hdir := DhcpDirection.decode_direction hd
    by_cases hok : DhcpDirection.directionOk rd.msg = true
    · simp only [hok, ↓reduceIte]
      refine ⟨_, rfl, rfl, hr, rd, hd, hmsg, hdir.mpr hok⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      rintro w ⟨rd', hd', -, hnot⟩
      rw [hd] at hd'
      cases hd'
      exact hok (hdir.mp hnot)

end DhcpClient

#print axioms DhcpClient.received_new_spec
