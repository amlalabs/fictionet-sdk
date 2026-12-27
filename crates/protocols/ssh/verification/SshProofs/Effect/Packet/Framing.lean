import FictionetProtoSsh
import SshProofs.Lemmas.PacketFacts

/-! # Packet framing arithmetic and NoMac effects

Effect lemmas for `packet.align`, `packet.smallest`, `packet.floor`,
`packet.round_up`, `packet.packet_len`, `packet.received_len`, and `NoMac`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshPacket

open Ssh SshPacketFacts

theorem usize_bits : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x usize_bits

theorem header_len_eq : packet.HEADER_LEN = 5#usize := by
  simp [packet.HEADER_LEN]

theorem align_spec (fr : packet.Framing) :
    packet.align fr ⦃ a => a.val = max fr.block.val 8 ⦄ := by
  have hc := cast_u64 fr.block
  unfold packet.align
  simp only [lift, bind_ok, packet.MIN_ALIGN]
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem smallest_spec (fr : packet.Framing) :
    packet.smallest fr ⦃ a => a.val = max 16 fr.block.val ⦄ := by
  have hc := cast_u64 fr.block
  unfold packet.smallest
  simp only [lift, bind_ok, packet.MIN_PACKET]
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem floor_spec (fr : packet.Framing) (payload : U64) (h : payload.val < 2 ^ 32) :
    packet.floor fr payload ⦃ t => t.val = max (payload.val + 9) (max 16 fr.block.val) ⦄ := by
  have h5 : (UScalar.cast .U64 packet.HEADER_LEN).val = 5 := by
    rw [cast_u64]; simp [packet.HEADER_LEN]
  unfold packet.floor
  simp only [lift, bind_ok, packet.MIN_PADDING]
  step*
  step with smallest_spec
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem round_up_spec (total a : U64) (ha : 0 < a.val)
    (h : total.val % a.val = 0 ∨ total.val + a.val ≤ U64.max) :
    packet.round_up total a ⦃ t => t.val = roundUp a.val total.val ⦄ := by
  have hr := Nat.mod_lt total.val ha
  unfold packet.round_up
  step*
  · have : over.val = 0 := by simp [*]
    simp only [roundUp]
    split <;> omega
  · have hne : over.val ≠ 0 := fun hz => by simp_all
    rcases h with h | h
    · omega
    · scalar_tac
  · have hne : over.val ≠ 0 := fun hz => by simp_all
    simp only [roundUp]
    split <;> scalar_tac

/-- What `packet_len` returns: the length of the packet with the least
padding when some packet carries the payload, and `none` when none does. -/
def PacketLen (fr : packet.Framing) (pm L : Usize) : Option Usize → Prop
  | none => ¬ ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p
  | some t => t.val = leastTotal fr.block.val L.val ∧
      ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p

theorem packet_len_spec (fr : packet.Framing) (pm L : Usize) :
    packet.packet_len fr pm L ⦃ r => PacketLen fr pm L r ⦄ := by
  have hL := cast_u64 L
  have hpm := cast_u64 pm
  have hml := cast_u64 fr.mac_len
  have h5 : (UScalar.cast .U64 packet.HEADER_LEN).val = 5 := by
    rw [cast_u64]; simp [packet.HEADER_LEN]
  have hiff := fits_iff_least fr.block.val fr.mac_len.val pm.val L.val
  obtain ⟨_, hlow, _⟩ := leastTotal_spec fr.block.val L.val
  have hround := roundUp_spec (max fr.block.val 8) (max (L.val + 9) (max 16 fr.block.val))
    (by omega)
  unfold packet.packet_len
  simp only [lift, bind_ok, packet.LENGTH_LIMIT, packet.MAX_PADDING]
  split
  · rename_i hbig
    simp only [WP.spec_ok, PacketLen]
    rintro ⟨p, hf⟩
    have := hf.len_u32
    scalar_tac
  · rename_i hsmall
    have hlt : (UScalar.cast .U64 L).val < 2 ^ 32 := by scalar_tac
    step with floor_spec
    step with align_spec
    have hpos : 0 < i1.val := by omega
    have hcase : i.val % i1.val = 0 ∨ i.val + i1.val ≤ U64.max := by
      by_cases hb : 16 ≤ fr.block.val ∧ L.val + 9 ≤ fr.block.val
      · left
        have : i.val = i1.val := by omega
        rw [this, Nat.mod_self]
      · right
        scalar_tac
    step with round_up_spec
    have htot : total.val = leastTotal fr.block.val L.val := by
      rw [total_post, i_post, i1_post, hL]; rfl
    have hge : (UScalar.cast .U64 L).val + 9 ≤ total.val := by omega
    step*
    all_goals simp only [PacketLen]
    all_goals try (rw [hiff]; scalar_tac)
    have hc : (UScalar.cast .Usize total).val = total.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := pm.hBounds; scalar_tac
    refine ⟨by omega, hiff.mpr ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩⟩

def IncomingFits (fr : packet.Framing) (limit : Usize) (length : U32) : Prop :=
  5 ≤ length.val + 4 ∧ (length.val + 4) % max fr.block.val 8 = 0 ∧
    length.val + 4 + fr.mac_len.val ≤ limit.val

def ReceivedLen (fr : packet.Framing) (limit : Usize) (length : U32) : Option Usize → Prop
  | none => ¬ IncomingFits fr limit length
  | some total => total.val = length.val + 4 ∧ IncomingFits fr limit length

/-- The untrusted decrypted length is checked before body collection. No
MAC or payload validity is inferred from this allocation decision. -/
theorem received_len_spec (fr : packet.Framing) (limit : Usize) (length : U32) :
    packet.received_len fr limit length ⦃ result => ReceivedLen fr limit length result ⦄ := by
  have hl := cast_u64 limit
  have hm := cast_u64 fr.mac_len
  have bounded := length.hBounds
  unfold packet.received_len
  simp only [lift, bind_ok, packet.HEADER_LEN]
  step*
  · simp only [ReceivedLen, IncomingFits]
    scalar_tac
  · step with align_spec
    have positive : 0 < i2.val := by omega
    step*
    all_goals simp only [ReceivedLen, IncomingFits]
    all_goals try scalar_tac
    have castExact : (UScalar.cast .Usize total).val = total.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have bound := limit.hBounds
      scalar_tac
    scalar_tac

theorem framing_initial_block : packet.Framing.INITIAL.block = 8#usize := by
  unfold packet.Framing.INITIAL
  rfl

theorem framing_initial_mac_len : packet.Framing.INITIAL.mac_len = 0#usize := by
  unfold packet.Framing.INITIAL
  rfl

theorem nomac_sign_effect (m : packet.NoMac) (seq : U32) (p tag : Slice U8) :
    packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac.sign m seq p tag = ok tag := by
  simp [packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac.sign]

theorem nomac_check_effect (m : packet.NoMac) (seq : U32) (p tag : Slice U8) :
    packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac.check m seq p tag =
      ok (decide (tag.val = [])) := by
  simp [packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac.check]

#print axioms received_len_spec

end SshPacket
