import DhcpEngine.Lemmas.Client.Stage.One
import DhcpEngine.Effect.Client.OutputRoom
import DhcpEngine.Lemmas.Client.Encode.Send

/-! # Facts a start step uses

The configuration's known server is a host address (`sound`), output room
read back from `Client.output_room`, the retransmission delay `pol` before
the first retransmission, the draw `drawAt` names, the octets of a send
(`bytesOf`) and the phases in which the client holds no lease. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView
open DhcpAddress (num)

namespace DhcpClientStart

/-! ## Arithmetic -/

theorem room_lt (L O : Nat) (h : L + 6 ≤ O) : L < O := by omega
theorem room_one (L O : Nat) (h : L + 6 ≤ O) : L + 1 + 0 ≤ O := by omega
theorem room_four (L O : Nat) (h : L + 6 ≤ O) : L + 1 + 3 ≤ O := by omega
theorem sub_one_eq (a b n : Nat) (ha : a = n + 2) (hb : b = n + 1) : a - 1 = b := by omega
theorem grow_two (a n : Nat) (ha : a = n + 2) : a ≤ n + 4 := by omega
theorem grow_one (a n : Nat) (ha : a = n + 1) : a ≤ n + 4 := by omega

/-- A `U64` rebuilt from its value is itself. -/
theorem u64_of_val (u : U64) : (⟨BitVec.ofNat 64 u.val⟩ : U64) = u := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat 64 u.val).toNat = u.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt u.bv.isLt

/-- The delay before the first retransmission, with the draw `d`
(RFC 2131 §4.1: 4 s randomized by ±1 s). -/
theorem pol_zero (d : Nat) (hd : d ≤ 2000) : pol 0 (UInt32.ofNat d) = 3000 + d := by
  unfold pol retryCenter
  have h1 : (UInt32.ofNat d).toNat = d := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  simp

/-- The draw `srcOf` reads at an index whose bounded word is `x`. -/
theorem drawAt_eq {E : Type} (EInst : Entropy E) (entropy : E) (i : U64) (x : U64)
    (h : EInst.bounded entropy i 2000#u64 = ok x) :
    drawAt EInst entropy i.val = UInt32.ofNat (min x.val 2000) := by
  unfold drawAt
  rw [u64_of_val, h]
  rfl

/-- The limited broadcast address is no host address. -/
theorem broadcast_not_host : Dhcp.hostAddress Dhcp.limitedBroadcast = false := by decide

/-- The known server or broadcast destination is the limited broadcast
address exactly when no server is known. -/
theorem knownDest_broadcast (cfg : ClientConfig)
    (hk : ∀ a, cfg.known_server = some a → Dhcp.hostAddress (ofU32 (num a)) = true) :
    (ofU32 (num (DhcpEngineSend.knownDest false cfg.known_server)) == Dhcp.limitedBroadcast) =
      cfg.known_server.isNone := by
  unfold DhcpEngineSend.knownDest
  cases hs : cfg.known_server with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_none, beq_iff_eq]
    exact DhcpEngineSend.ipOf_broadcast
  | some a =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
    have hh := hk a hs
    cases hb : (ofU32 (num a) == Dhcp.limitedBroadcast)
    · rfl
    · have he : ofU32 (num a) = Dhcp.limitedBroadcast := by simpa using hb
      rw [he, broadcast_not_host] at hh
      cases hh

section Facts

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- `Client.output_room` answering true: room for six more outputs. -/
theorem output_room_true (c : Client B M O Q V W S)
    (h : Client.output_room asRef cl inst c = ok true) (xs : List (Output B))
    (hq : Queued inst OUT c.outputs xs) : xs.length + 6 ≤ OUT := by
  exact DhcpEffect.output_room_room asRef cl inst hq h

/-- INIT and INIT-REBOOT hold no lease. -/
theorem lease_none_init (c : Client B M O Q V W S) (hs : Shape asRef inst c)
    (hp : c.phase = .Init ∨ c.phase = .InitReboot) : c.lease = none := by
  cases hl : c.lease with
  | none => rfl
  | some l =>
    have := hs.lease_phase (by simp [hl])
    rcases hp with h | h <;> simp [h, usesLease] at this

/-- The values arena reads as `vals`. -/
theorem valsOf_eq (c : Client B M O Q V W S) (vals : Slice U8)
    (h : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals) :
    valsOf inst c = vals := by
  unfold valsOf; rw [h]; rfl

end Facts

end DhcpClientStart
