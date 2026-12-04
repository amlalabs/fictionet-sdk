import DhcpEngine.Lemmas.Client.Stage.One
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

/-- A configuration `sound` accepts names a known server only by a host
address (RFC 2131 §4.4.4). -/
theorem known_host (cfg : ClientConfig) (out : Usize) (h : sound cfg out = ok true) :
    ∀ a, cfg.known_server = some a → Dhcp.hostAddress (ofU32 a) = true := by
  intro a ha
  unfold sound at h
  obtain ⟨⟨o, known⟩, hk, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  rw [ha] at hk
  obtain ⟨k1, hk1, hk⟩ := DhcpClientView.bind_eq_ok _ _ _ hk
  rw [DhcpEngineValues.host_address_spec, Result.ok.injEq] at hk1
  rw [Result.ok.injEq, Prod.mk.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  subst hk1
  simp only [uncurry_apply_pair] at h
  obtain ⟨b, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨b1, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨b2, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨i, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  obtain ⟨b3, -, h⟩ := DhcpClientView.bind_eq_ok _ _ _ h
  rw [Result.ok.injEq] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.2

/-- The limited broadcast address is no host address. -/
theorem broadcast_not_host : Dhcp.hostAddress Dhcp.limitedBroadcast = false := by decide

/-- The known server or broadcast destination is the limited broadcast
address exactly when no server is known. -/
theorem knownDest_broadcast (cfg : ClientConfig)
    (hk : ∀ a, cfg.known_server = some a → Dhcp.hostAddress (ofU32 a) = true) :
    (ofU32 (DhcpEngineSend.knownDest false cfg.known_server) == Dhcp.limitedBroadcast) =
      cfg.known_server.isNone := by
  unfold DhcpEngineSend.knownDest
  cases hs : cfg.known_server with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_none, beq_iff_eq]
    exact DhcpEngineSend.u32Of_broadcast
  | some a =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
    have hh := hk a hs
    cases hb : (ofU32 a == Dhcp.limitedBroadcast)
    · rfl
    · have he : ofU32 a = Dhcp.limitedBroadcast := by simpa using hb
      rw [he, broadcast_not_host] at hh
      cases hh

section Facts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.output_room` answering true: room for six more outputs. -/
theorem output_room_true (c : Client B M V D W S OFFERS OUT)
    (h : Client.output_room asRef cl inst c = ok true) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) : xs.length + 6 ≤ OUT.val := by
  unfold Client.output_room at h
  split at h
  · rename_i hge
    have h6 : (6#usize).val ≤ OUT.val := (UScalar.le_equiv _ _).1 hge
    obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec c.outputs xs hq
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := OUT) (y := 6#usize) (by scalar_tac))
    rw [hn, bind_ok, hr, bind_ok, Result.ok.injEq, decide_eq_true_eq] at h
    have := (UScalar.le_equiv _ _).1 h
    have h6' : (6#usize).val = 6 := rfl
    omega
  · simp at h

/-- The octets of a message the client builds conform to its spec message
and fit its datagram (`DhcpClientEncode.message_conforms`). -/
theorem wire_ok (c : Client B M V D W S OFFERS OUT) (kind : Kind) (send : Send) (vals : Slice U8)
    (hacc : DhcpClientEncode.Accepted c.config vals.val)
    (hmsg : Client.message asRef cl inst c kind = ok send) :
    Dhcp.Conforms (bytesOf c.config vals send) (DhcpEngineSend.sendToMessage c.config vals.val send) ∧
      Dhcp.DatagramSizeOk (bytesOf c.config vals send) (DhcpEngineSend.sendToDest send) := by
  obtain ⟨n, out', henc, ⟨hconf, hsize⟩⟩ := DhcpClientEncode.message_conforms asRef cl inst c kind
    send vals sendBuffer hacc
    DhcpClientEncode.sendBuffer_length hmsg none
  unfold bytesOf
  rw [henc]
  exact ⟨hconf, hsize⟩

/-- INIT and INIT-REBOOT hold no lease. -/
theorem lease_none_init (c : Client B M V D W S OFFERS OUT) (hs : Shape asRef c)
    (hp : c.phase = .Init ∨ c.phase = .InitReboot) : c.lease = none := by
  cases hl : c.lease with
  | none => rfl
  | some l =>
    have := hs.lease_phase (by simp [hl])
    rcases hp with h | h <;> simp [h, usesLease] at this

/-- The values arena reads as `vals`. -/
theorem valsOf_eq (c : Client B M V D W S OFFERS OUT) (vals : Slice U8)
    (h : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok vals) :
    valsOf inst c = vals := by
  unfold valsOf; rw [h]; rfl

end Facts

end DhcpClientStart
