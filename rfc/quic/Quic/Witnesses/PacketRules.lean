import Quic.Witnesses.Fixtures

section

namespace QuicSpec
/-- RFC 9000 19.4 and 3.3: resetting a stream forbids even retransmission
of an empty STREAM frame on that stream. -/
example (c : SendCtx) (ss : SendState) (s error size off : Nat) (fin : Bool) :
    ¬ FrameSendOk c (ss.advance c.path (.resetStream s error size)) (.stream s off [] fin) := by
  simp [FrameSendOk, SendState.advance]

/-- RFC 9000 4.5: accepting a conflicting reset instead of raising the
recommended error still cannot replace an already known final size. -/
example (st : RecvState) (sp : Space) (s error old new : Nat) (h : st.finalSize s = some old) :
    (st.advance sp (.resetStream s error new)).finalSize s = some old := by
  simp [RecvState.advance, RecvState.advanceFrame, Frame.streamId?, h]
/-- 12.3: the last packet number that can be sent is 2^62-2. -/
example : PnIncreasing [0, pnMax - 1] ∧ ¬ PnIncreasing [0, pnMax] := by
  simp [PnIncreasing, pnMax]

/-- 12.4 and 17.2.2: a first Initial whose CRYPTO frame at offset 17 comes
before the one at offset 0 (as curl with ngtcp2 sends it) is allowed; one
with no CRYPTO data at offset 0 is not. -/
example : ClientFirstInitialOk [.crypto 17 [1], .padding, .crypto 0 [2]] ∧
    ¬ ClientFirstInitialOk [.crypto 17 [1], .crypto 0 []] := by
  refine ⟨⟨[2], by simp, by simp⟩, ?_⟩
  rintro ⟨d, nonempty, mem⟩
  simp at mem
  exact nonempty mem

#print axioms decoded_number_bound

#print axioms vn_without_versions_discarded

#print axioms vn_single_version_abandons

#print axioms key_phase_cost_same

/-- 7.4.1: a server that raises a remembered limit keeps 0-RTT; one that
lowers any of them cannot accept it. -/
example :
    ZeroRttAcceptOk (some ⟨2, 100, 10, 10, 10, 4, 4⟩) ⟨2, 200, 10, 10, 10, 4, 4⟩ true ∧
    ¬ ZeroRttAcceptOk (some ⟨2, 100, 10, 10, 10, 4, 4⟩) ⟨2, 99, 10, 10, 10, 4, 4⟩ true ∧
    ¬ ZeroRttAcceptOk none ⟨2, 100, 10, 10, 10, 4, 4⟩ true := by
  refine ⟨fun _ => ⟨_, rfl, by simp [ZeroRttLimitsKept]⟩, ?_, ?_⟩
  · intro h
    obtain ⟨r, eq, kept⟩ := h rfl
    cases eq
    simp [ZeroRttLimitsKept] at kept
  · intro h
    obtain ⟨_, eq, _⟩ := h rfl
    cases eq

#print axioms short_trigger_gets_no_reset

end QuicSpec

end

section

namespace QuicSpec.ZeroRttSatisfiable
open QuicSpec QuicSpec.WireProofs QuicSpec.Satisfiable
theorem zero_rtt_sends :
    PayloadSendOk zeroCtx clientSend frames payload ∧ ZeroRttSendCtxOk remembered zeroCtx :=
  ⟨zero_rtt_payload, remembered_limits⟩

end QuicSpec.ZeroRttSatisfiable

end
