import ModbusServerWitness

set_option autoImplicit false

/-!
# The server over TCP, and the uniqueness of the wire forms

* Never stuck at the MBAP layer: every well-formed server has an allowed
  step for every ADU (`serverAdu_total`) and for everything `decodeFrame`
  finds at the head of its stream (`serverFrame_total`). A response ADU is
  sent whenever the server's step answers ([TCP] 4.4.2.5).
* Do-nothing: the server that sends no response ADU does not meet the rules
  for a read request (`silent_adu_fails`).
* Wire format, one meaning: a PDU encodes one request
  (`encodesRequest_unique`), a valid request has one canonical encoding
  (`encodeRequest_injective`), a response PDU has one meaning for the
  request it answers (`encodesResponse_unique`), and a well-formed ADU has
  one encoding (`encodeAdu_injective`). Encoding then decoding gives back
  the message, and the decoder accepts exactly the well-formed messages:
  `decodeRequest_encode`, `decodeRequest_valid` (`ModbusRoundTrip`),
  `encodes_reply`, `encodes_exception` (`ModbusReplyRoundTrip`),
  `decodeFrame_encodeAdu`, `decodeFrame_adu` (`ModbusProtoSpec`).
-/

namespace Modbus.Witness

open Modbus Modbus.RoundTrip

/-- A normal response the server rules allow has bytes that the client's
reader accepts as that response to the decoded request ([APP] 4.1, 6;
[TCP] 4.4.2.5). -/
theorem execStep_normal {s s' : Server} {req : Request} {r : NormalResponse}
    (h : ExecStep s req s' (.normal r)) : ∃ b, EncodesResponse req (.normal r) b := by
  unfold ExecStep at h
  cases req
  case other => exact h.2.2.2.1
  case canopenGeneralReference => exact h.2.2.2.1
  case diagnostics d =>
    cases d
    all_goals
      rcases h with ⟨r', hr, -, -, b, hb⟩ | ⟨-, ho, -⟩ | ⟨ho, -⟩ | ⟨ho, -⟩ | ⟨-, ho, -⟩
      · cases hr; exact ⟨b, hb⟩
      all_goals cases ho
  all_goals
    rcases h with ⟨r', hr, -, -, b, hb⟩ | ⟨-, ho, -⟩ | ⟨ho, -⟩ | ⟨ho, -⟩ | ⟨-, ho, -⟩
    · cases hr; exact ⟨b, hb⟩
    all_goals cases ho

theorem serverStep_normal {s s' : Server} {pdu : Bytes} {r : NormalResponse}
    (h : ServerStep s pdu s' (.normal r)) :
    ∃ q b, decodeRequest pdu = .ok q ∧ EncodesResponse q (.normal r) b := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  split_ifs at h with hlo hb
  · exact absurd h.1 (fun e => nomatch e)
  · cases h.1
  rcases h with ⟨-, -, -, hg, -⟩ | h
  · rcases hg with hg | hg <;> cases hg
  cases pdu with
  | nil => cases h.1
  | cons fcb rest =>
    unfold RegularStep at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · cases h.1
    · cases h.1
    · cases h.1
    · cases h.1
    · cases hdec : decodeRequest (fcb :: rest) with
      | error e =>
        rw [hdec] at h
        obtain ⟨-, h⟩ := h
        split_ifs at h
        simp at h
      | ok req =>
        rw [hdec] at h
        rcases h with ⟨-, hx, -⟩ | ⟨-, -, hx, -⟩ | ⟨-, -, -, hx, -⟩ | ⟨-, -, -, he⟩
        · cases hx
        · cases hx
        · cases hx
        · obtain ⟨b, hb⟩ := execStep_normal he
          exact ⟨req, b, rfl, hb⟩

/-- The response ADU for an outcome, given the response PDU bytes. -/
def responseAdu (req : Adu) (out : Outcome) (b : Bytes) : Option Adu :=
  match out, req.pdu with
  | .silent, _ => none
  | .exception c, fcb :: _ =>
      some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
             pdu := [exceptionFcByte fcb, c.toByte] }
  | .exception _, [] => none
  | .normal _, _ =>
      some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId, pdu := b }

/-- Every well-formed server has an allowed step for every request ADU,
with a response ADU whenever its step answers ([TCP] 4.4.2.2, 4.4.2.5). -/
theorem serverAdu_total (s : Server) (a : Adu) (hw : s.WellFormed) :
    ∃ s' rsp, ServerAduStep s a s' rsp := by
  by_cases hd : ¬ a.WellFormed ∨ a.protocolId ≠ 0 ∨ (s.caps.isGateway = true ∧ a.unitId = 0xFF)
  · exact ⟨s, none, hw, hw, by simp [hd]⟩
  · have hstep := serve_step s a.pdu hw
    have haw : a.WellFormed := by by_contra h; exact hd (Or.inl h)
    refine ⟨(serve s a.pdu).1, ?_⟩
    generalize hout : (serve s a.pdu).2 = out at hstep
    cases out with
    | silent =>
      exact ⟨none, hw, hstep.2.1, by simp only [hd, ↓reduceIte]; exact ⟨_, hstep, by simp [ResponseAdu, haw]⟩⟩
    | exception c =>
      obtain ⟨fcb, rest, hp⟩ : ∃ fcb rest, a.pdu = fcb :: rest := by
        cases hq : a.pdu with
        | nil => have := haw.2.2.1; rw [hq] at this; simp at this
        | cons fcb rest => exact ⟨fcb, rest, rfl⟩
      exact ⟨_, hw, hstep.2.1, by
        simp only [hd, ↓reduceIte]
        exact ⟨_, hstep, haw, fcb, rest, hp, rfl⟩⟩
    | normal r =>
      obtain ⟨q, b, hq, hb⟩ := serverStep_normal hstep
      exact ⟨_, hw, hstep.2.1, by
        simp only [hd, ↓reduceIte]
        exact ⟨_, hstep, haw, q, b, hq, hb, rfl⟩⟩

/-- Every well-formed server has an allowed step for whatever is at the
head of its receive stream ([TCP] 3.1.2, figure 16). -/
theorem serverFrame_total (s : Server) (bs : Bytes) (hw : s.WellFormed) :
    ∃ s' rsp, ServerFrameStep s (decodeFrame bs) s' rsp := by
  cases hf : decodeFrame bs with
  | needMore => exact ⟨s, none, hw, hw, rfl, rfl⟩
  | error e => exact ⟨s, none, hw, hw, rfl, rfl⟩
  | adu a rest =>
    obtain ⟨s', rsp, h⟩ := serverAdu_total s a hw
    exact ⟨s', rsp, hw, h.2.1, h⟩

/-- The server that sends no response ADU does not meet the rules for a
read request ([APP] 7, [TCP] 4.4.2.5). -/
theorem silent_adu_fails (s' : Server) :
    ¬ ServerAduStep demoServer ⟨1, 0, 0xFF, [0x03, 0x00, 0x00, 0x00, 0x01]⟩ s' none := by
  intro h
  obtain ⟨-, -, h⟩ := h
  obtain ⟨out, hstep, -, hr⟩ := h
  cases out with
  | silent => exact silent_server_fails s' hstep
  | exception c => obtain ⟨_, _, _, hc⟩ := hr; cases hc
  | normal r => obtain ⟨_, _, _, _, hc⟩ := hr; cases hc

/-! ## Wire forms have one meaning -/

/-- A PDU encodes at most one request ([APP] 4.1, 6). -/
theorem encodesRequest_unique {q q' : Request} {pdu : Bytes} (h : EncodesRequest q pdu)
    (h' : EncodesRequest q' pdu) : q = q' := by
  unfold EncodesRequest at h h'
  rw [h] at h'
  cases h'
  rfl

/-- Distinct valid requests have distinct canonical encodings. -/
theorem encodeRequest_injective {q q' : Request} (hq : q.Valid) (hq' : q'.Valid)
    (h : encodeRequest q = encodeRequest q') : q = q' :=
  encodesRequest_unique (decodeRequest_encode q hq) (h ▸ decodeRequest_encode q' hq')

/-- A response PDU has one meaning as an answer to a request ([APP] 4.1, 6,
7). -/
theorem encodesResponse_unique {q : Request} {r r' : Response} {pdu : Bytes}
    (h : EncodesResponse q r pdu) (h' : EncodesResponse q r' pdu) : r = r' := by
  unfold EncodesResponse at h h'
  rw [h] at h'
  cases h'
  rfl

/-- A well-formed ADU has one encoding, and its bytes one ADU ([TCP] 3.1.3). -/
theorem encodeAdu_injective {a b : Adu} (ha : a.WellFormed) (hb : b.WellFormed)
    (h : encodeAdu a = encodeAdu b) : a = b := by
  have h1 := decodeFrame_encodeAdu a [] ha
  have h2 := decodeFrame_encodeAdu b [] hb
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

#print axioms serverAdu_total
#print axioms serverFrame_total
#print axioms silent_adu_fails

end Modbus.Witness
