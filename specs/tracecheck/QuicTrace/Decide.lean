import QuicPacketEngineSpec

namespace QuicTrace
open QuicSpec

instance (p : PacketType) (f : Frame) : Decidable (f.PermittedIn p) :=
  inferInstanceAs (Decidable (p ∈ f.pkts))

instance (r : Role) (id : Nat) : Decidable (RecvOnly r id) := by
  unfold RecvOnly
  infer_instance

instance (r : Role) (id : Nat) : Decidable (SendOnly r id) := by
  unfold SendOnly
  infer_instance

instance (n m : Nat) (rs : List AckRange) : Decidable (AckNegative n m rs) :=
  inferInstanceAs (Decidable (∃ iv ∈ ackIntervals n m rs, iv.1 < 0))

def varintsOk : List Nat → List Bytes → Bool
  | [], [] => true
  | v :: vs, b :: bs => decide (VarintEnc v b) && varintsOk vs bs
  | _, _ => false

theorem varintsOk_sound {vs : List Nat} {bs : List Bytes} (h : varintsOk vs bs = true) :
    VarintsEnc vs bs.flatten := by
  induction vs generalizing bs <;> cases bs <;> simp [varintsOk] at h
  · exact .nil
  · exact .cons h.1 (by rename_i ih _ _; exact ih h.2)

end QuicTrace
