import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Queue.Marks
import TcpLayer.Lemmas.Tier1.RingAfterFlush
import TcpProtoSpec.Wire

/-! # An OPEN puts no SYN in the host's ring

An active OPEN moves the resets that leave before its SYN to the host's ring. So a pair that the ring owed no SYN,ACK is
owed none after it (`CookieQueued.of_flush`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}

/-- The host's ring holds a SYN,ACK with a cookie for `ends`. -/
def CookieQueued (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) : Prop :=
  CookieFor ((owedLaw laws).view s.owed).val ends s.owed_start.val s.owed_len.val

/-- Moving the resets that leave before a SYN to the ring puts no SYN there. -/
theorem CookieQueued.of_flush {at_ : Usize} {pair : conn.Ends} {opens : Bool}
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (run : Tcp.flush_resets_first mem s at_ pair opens = ok s') (queued : CookieQueued laws s' ends) :
    CookieQueued laws s ends := by
  refine (TcpEffect.flush_resets_first_induct (P := fun t =>
    t.owed_start.val < ((owedLaw laws).view t.owed).length ∧ ((owedLaw laws).view t.owed).length ≤ Usize.max / 2 ∧
      (CookieQueued laws t ends → CookieQueued laws s ends)) run ?_ ?_ ⟨startLt, capOk, id⟩).2.2 queued
  on_goal 2 =>
    rintro a b marked ⟨startLt, capOk, before⟩
    obtain ⟨_, rfl, ⟨same, -⟩⟩ := TcpEffect.owed_go_first_marks (owedLaw laws) marked
    refine ⟨same.length.symm ▸ startLt, same.length.symm ▸ capOk, fun ⟨k, inside, item, at_, syn, is⟩ => before ?_⟩
    obtain ⟨_, at_⟩ := same.ring at_
    exact ⟨k, inside, _, at_, syn, is⟩
  rintro a b i one ⟨startLt, capOk, before⟩
  have grown := TcpLayerTier1.ringGrown_of_flush laws startLt capOk one
  refine ⟨by rw [grown.start, grown.places]; exact startLt, grown.places ▸ capOk, fun queued => before ?_⟩
  obtain ⟨k, inside, item, at_, syn, is⟩ := queued
  have places := grown.places
  simp only [Slice.length] at places
  rw [grown.start, places] at at_
  rcases grown.held k item inside at_ with ⟨early, held⟩ | flags
  · exact ⟨k, early, item, held, syn, is⟩
  · rw [flags] at syn
    simp [TcpProtoSpec.Flags.ofNat, arrive.RST, Nat.testBit] at syn

#print axioms CookieQueued.of_flush

end TcpLayerAnswers
