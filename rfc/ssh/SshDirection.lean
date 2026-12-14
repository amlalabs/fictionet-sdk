import SshConnection
import SshWire

import SshWire.Theorems
/-! # One direction's wire, by itself

Properties of `DirectionWire` (RFC 4253 §6, §6.3, §6.4, §7.3) proved from its
definition alone. No rule is stated here. -/

namespace Ssh
namespace DirectionProps

theorem epochIdxExcept_zero (ignored : List Nat) (payloads : List Bytes) :
    epochIdxExcept ignored payloads 0 = 0 := by
  simp [epochIdxExcept]

/-- No payloads, no bytes: the empty wire carries the empty list. -/
theorem directionWire_nil (pkt : PacketRule) (P : Prims) (dir : Dir) (kexes : List KexOutput)
    (L : Limits) (ignored : List Nat) (ae : Bool) (st : Strict) :
    DirectionWire pkt P dir kexes L [] [] ignored ae st := by
  refine ⟨[], [], [], rfl, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _), ?_⟩
  simp [epochIdxExcept, epochAt, pick, wireOf, interleave, EpochState.cipherOf,
    EpochState.initial, CipherAlg.cipher, Cipher.none]

theorem unencryptedPacket_ne_nil (payload padding : Bytes) : unencryptedPacket payload padding ≠ [] := by
  simp [unencryptedPacket]

/-- A packet a sender may emit is never empty. -/
theorem sendPacket_ne_nil {f : Framing} {peerMax seq : Nat} {payload unenc mac : Bytes}
    (h : SendPacket f peerMax seq payload unenc mac) : unenc ≠ [] := by
  obtain ⟨padding, -, -, -, -, -, rfl, -⟩ := h
  exact unencryptedPacket_ne_nil _ _

/-- So is a packet a receiver may accept. -/
theorem recvPacketForm_ne_nil {f : Framing} {limit seq : Nat} {payload unenc mac : Bytes}
    (h : RecvPacketForm f limit seq payload unenc mac) : unenc ≠ [] := by
  obtain ⟨padding, -, -, -, rfl, -⟩ := h
  exact unencryptedPacket_ne_nil _ _

theorem pick_cons (l : List Bytes) (i : Nat) (is : List Nat) (x : Bytes) (h : l[i]? = some x) :
    pick l (i :: is) = x :: pick l is := by
  simp [pick, h]

/-- The packets of epoch 0 start with packet 0. -/
theorem epochIdxsExcept_zero (ignored : List Nat) (p : Bytes) (ps : List Bytes) :
    ∃ rest, epochIdxsExcept ignored (p :: ps) 0 = 0 :: rest := by
  unfold epochIdxsExcept
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  simp [epochIdxExcept_zero]

/-- A direction whose wire is empty carries no packets, under either packet
rule (`SendPacket` for a sender, `RecvPacketForm` for a receiver). -/
theorem directionWire_empty (pkt : PacketRule)
    (hpkt : ∀ f l s p u m, pkt f l s p u m → u ≠ [])
    {P : Prims} {dir : Dir} {kexes : List KexOutput} {L : Limits} {payloads : List Bytes}
    {ignored : List Nat} {ae : Bool} {st : Strict}
    (h : DirectionWire pkt P dir kexes L payloads [] ignored ae st) : payloads = [] := by
  obtain ⟨comp, unencs, macs, hc, hu, hm, hall, hw⟩ := h
  cases payloads with
  | nil => rfl
  | cons p ps =>
    exfalso
    obtain ⟨s, hs, -, -, -, hp⟩ := hall 0 (by simp)
    rw [epochIdxExcept_zero] at hs
    simp only [epochAt, Option.some.injEq] at hs
    subst hs
    have hu0 : (unencs.getD 0 []) ≠ [] := hpkt _ _ _ _ _ _ hp
    obtain ⟨u0, us, rfl⟩ : ∃ u0 us, unencs = u0 :: us := by
      cases unencs with
      | nil => simp at hu
      | cons u0 us => exact ⟨u0, us, rfl⟩
    obtain ⟨m0, ms, rfl⟩ : ∃ m0 ms, macs = m0 :: ms := by
      cases macs with
      | nil => simp at hm
      | cons m0 ms => exact ⟨m0, ms, rfl⟩
    simp only [List.getD_cons_zero] at hu0
    obtain ⟨rest, hrest⟩ := epochIdxsExcept_zero ignored p ps
    have hrange : List.range (epochIdxExcept ignored (p :: ps) (p :: ps).length + 1) =
        0 :: (List.range (epochIdxExcept ignored (p :: ps) (p :: ps).length)).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.flatten_cons] at hw
    simp only [epochAt, hrest, pick_cons (u0 :: us) 0 rest u0 rfl, pick_cons (m0 :: ms) 0 rest m0 rfl,
      wireOf, EpochState.cipherOf, EpochState.initial, CipherAlg.cipher, Cipher.none,
      List.map_cons, List.flatten_cons, interleave, id] at hw
    have hl := congrArg List.length hw
    simp only [List.length_nil, List.length_append] at hl
    have : (List.take u0.length (u0 ++ (pick (u0 :: us) rest).flatten)).length = u0.length := by simp
    rw [this] at hl
    exact hu0 (List.length_eq_zero_iff.mp (by omega))

/-! ## Packets under cipher, MAC and compression "none" -/

/-- The framing of an epoch with cipher and MAC "none" (block 8, no MAC). -/
def noneFraming : Framing := ⟨8, 0, fun _ _ => []⟩

/-- A padding length that aligns a payload of `n` bytes to 8 (RFC 4253 §6). -/
def padLen (n : Nat) : Nat := 4 + (8 - (n + 9) % 8) % 8

/-- The packet that carries `payload` with zero padding of `padLen` bytes. -/
def packetOf (payload : Bytes) : Bytes :=
  unencryptedPacket payload (List.replicate (padLen payload.length) 0)

theorem packetOf_length (payload : Bytes) :
    (packetOf payload).length = 5 + payload.length + padLen payload.length := by
  simp [packetOf, unencryptedPacket, WireProps.beNat_length]
  omega

/-- A nonempty payload that fits is carried by `packetOf` under `noneFraming`. -/
theorem sendPacket_packetOf (peerMax seq : Nat) (payload : Bytes) (hne : payload ≠ [])
    (hfit : payload.length + 16 ≤ peerMax) (hcap : peerMax < 2 ^ 32) :
    SendPacket noneFraming peerMax seq payload (packetOf payload) [] := by
  have hpos : 0 < payload.length := List.length_pos_of_ne_nil hne
  refine ⟨List.replicate (padLen payload.length) 0, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  all_goals try simp only [List.length_replicate, padLen, Framing.align, noneFraming, max_self]
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := packetOf_length payload
    simp only [padLen] at this
    simp only [List.length_nil]
    omega

theorem recvPacketForm_of_sendPacket {f : Framing} {limit seq : Nat} {payload unenc mac : Bytes}
    (h : SendPacket f limit seq payload unenc mac) : RecvPacketForm f limit seq payload unenc mac := by
  obtain ⟨padding, -, h255, halign, -, hfit, hu, hm, hml, hmax⟩ := h
  exact ⟨padding, h255, halign, hfit, hu, hm, hml, hmax⟩

/-! ## A direction with one key exchange, under cipher, MAC and compression "none" -/

theorem filter_range_eq_count (m a : Nat) :
    ((List.range m).filter (fun j => decide (j = a))).length = if a < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : m = a
    · subst h; simp
    · simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, h, ite_false, List.length_nil]
      by_cases h2 : a < m
      · simp [h2, show a < m + 1 by omega]
      · simp [h2, show ¬ a < m + 1 by omega]

theorem filter_range_lt (n a : Nat) (h : a ≤ n) :
    (List.range n).filter (fun i => decide (i < a)) = List.range a := by
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases ha : a = n + 1
    · subst ha
      rw [List.filter_eq_self]; intro x hx; simp at hx ⊢; omega
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      have : ¬ n < a := by omega
      simp [this]

theorem filter_range_ge (n a : Nat) (h : a ≤ n) :
    (List.range n).filter (fun i => decide (a ≤ i)) = List.range' a (n - a) := by
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases ha : a = n + 1
    · subst ha
      rw [Nat.sub_self, List.range'_zero, List.filter_eq_nil_iff]
      intro x hx; simp at hx ⊢; omega
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      rw [show n + 1 - a = (n - a) + 1 by omega, List.range'_concat]
      have : a ≤ n := by omega
      simp [this, show a + (n - a) = n by omega]

theorem pick_range (l : List Bytes) (a : Nat) (h : a ≤ l.length) : pick l (List.range a) = l.take a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.range_succ, pick, List.filterMap_append, ← pick, ih (by omega)]
    rw [show List.take (a + 1) l = List.take a l ++ [l[a]'(by omega)] from
      (List.take_concat_get' l a (by omega)).symm]
    simp [List.getElem?_eq_getElem (show a < l.length by omega)]

theorem pick_range' (l : List Bytes) (a k : Nat) (h : a + k ≤ l.length) :
    pick l (List.range' a k) = (l.drop a).take k := by
  induction k with
  | zero => simp [pick]
  | succ k ih =>
    rw [List.range'_concat, pick, List.filterMap_append, ← pick, ih (by omega), List.take_add_one]
    simp only [Nat.one_mul, List.filterMap_cons, List.filterMap_nil, List.getElem?_drop]
    rw [List.getElem?_eq_getElem (show a + k < l.length by omega)]
    simp

theorem wireOf_none (pkts : List Bytes) :
    wireOf Cipher.none pkts (List.replicate pkts.length []) = pkts.flatten := by
  unfold wireOf
  simp only [Cipher.none, id]
  induction pkts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.flatten_cons, interleave,
      List.append_nil]
    rw [List.take_left' rfl, List.drop_left' rfl, ih]

/-- Before NEWKEYS of the one key exchange, epoch 0; from the packet after it,
epoch 1. -/
theorem epochIdx_oneKex (A B : List Bytes) (hA : ∀ p ∈ A, p ≠ [21]) (hB : ∀ p ∈ B, p ≠ [21])
    (i : Nat) (hi : i ≤ (A ++ [21] :: B).length) :
    epochIdxExcept [] (A ++ [21] :: B) i = if A.length + 1 ≤ i then 1 else 0 := by
  unfold epochIdxExcept
  rw [Nat.min_eq_left hi]
  have hpred : ∀ j ∈ List.range i,
      (!([] : List Nat).contains j && (A ++ [21] :: B)[j]? == some [21]) = decide (j = A.length) := by
    intro j hj
    simp only [List.mem_range] at hj
    simp only [List.contains_nil, Bool.not_false, Bool.true_and]
    by_cases hlt : j < A.length
    · rw [List.getElem?_append_left hlt]
      have hne := hA (A[j]) (List.getElem_mem hlt)
      rw [List.getElem?_eq_getElem hlt]
      simp [hne, show j ≠ A.length by omega]
    · rw [List.getElem?_append_right (by omega)]
      by_cases heq : j = A.length
      · subst heq; simp
      · have hj2 : j - A.length = (j - A.length - 1) + 1 := by omega
        rw [hj2, List.getElem?_cons_succ]
        simp only [heq, decide_false, beq_eq_false_iff_ne]
        intro hb
        exact hB _ (List.mem_of_getElem? hb) rfl
  rw [List.filter_congr hpred, filter_range_eq_count]
  by_cases h : A.length + 1 ≤ i
  · simp [h, show A.length < i by omega]
  · simp [h, show ¬ A.length < i by omega]

theorem initial_framing (P : Prims) : EpochState.initial.framing P = noneFraming := by
  simp [EpochState.framing, EpochState.initial, noneFraming, CipherAlg.framingBlock, MacAlg.len,
    MacAlg.compute]

/-- One direction that ran one key exchange with cipher, MAC and compression
"none" after it: the payloads before NEWKEYS, NEWKEYS, then the payloads after,
each carried by `packetOf`, are a `DirectionWire` under any packet rule that
accepts those packets. -/
theorem directionWire_oneKex (pkt : PacketRule) (P : Prims) (dir : Dir) (kexes : List KexOutput)
    (L : Limits) (A B : List Bytes) (ae : Bool) (s1 : EpochState)
    (h1 : epochAt dir kexes 1 = some s1) (hf1 : s1.framing P = noneFraming)
    (hc1 : s1.cipher = .none) (hz1 : s1.comp = .none)
    (hA : ∀ p ∈ A, p ≠ [21]) (hB : ∀ p ∈ B, p ≠ [21])
    (hp : ∀ p ∈ A ++ [21] :: B, (ae = true ∨ p ≠ []) ∧ p.length ≤ L.payload ∧
      ∀ seq, pkt noneFraming L.total seq p (packetOf p) []) :
    DirectionWire pkt P dir kexes L (A ++ [21] :: B) ((A ++ [21] :: B).map packetOf).flatten [] ae .off := by
  generalize hl : A ++ [21] :: B = l at hp
  have hn : l.length = A.length + 1 + B.length := by rw [← hl]; simp; omega
  refine ⟨l, l.map packetOf, List.replicate l.length [], rfl, by simp, by simp, ?_, ?_⟩
  · intro i hi
    have he := epochIdx_oneKex A B hA hB i (by rw [hl]; omega)
    rw [hl] at he
    have hmem : l[i] ∈ l := List.getElem_mem hi
    obtain ⟨hne, hlen, hpk⟩ := hp _ hmem
    have hgi : l.getD i [] = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hgu : (l.map packetOf).getD i [] = packetOf l[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hgm : (List.replicate l.length ([] : Bytes)).getD i [] = [] := by
      simp [List.getD_eq_getElem?_getD]
    by_cases hep : A.length + 1 ≤ i
    · rw [WireProps.ite_pos' hep] at he
      refine ⟨s1, by rw [he]; exact h1, ?_, by rw [hgi]; exact hne, by rw [hgi]; exact hlen, ?_⟩
      · rw [hz1]; simp only [CompressOk, hgi]
      · rw [hf1, hgi, hgu, hgm]; exact hpk _
    · rw [WireProps.ite_neg' hep] at he
      refine ⟨EpochState.initial, by rw [he]; rfl, ?_, by rw [hgi]; exact hne, by rw [hgi]; exact hlen, ?_⟩
      · simp only [EpochState.initial, CompressOk, hgi]
      · rw [initial_framing, hgi, hgu, hgm]; exact hpk _
  · have hE : epochIdxExcept [] l l.length = 1 := by
      have := epochIdx_oneKex A B hA hB l.length (by rw [hl])
      rw [hl] at this; rw [this, WireProps.ite_pos' (by omega)]
    have hidx0 : epochIdxsExcept [] l 0 = List.range (A.length + 1) := by
      unfold epochIdxsExcept
      rw [← filter_range_lt l.length (A.length + 1) (by omega)]
      apply List.filter_congr
      intro j hj
      simp only [List.mem_range] at hj
      have := epochIdx_oneKex A B hA hB j (by rw [hl]; omega)
      rw [hl] at this; rw [this]
      by_cases h : A.length + 1 ≤ j <;> simp [h] <;> omega
    have hidx1 : epochIdxsExcept [] l 1 = List.range' (A.length + 1) (l.length - (A.length + 1)) := by
      unfold epochIdxsExcept
      rw [← filter_range_ge l.length (A.length + 1) (by omega)]
      apply List.filter_congr
      intro j hj
      simp only [List.mem_range] at hj
      have := epochIdx_oneKex A B hA hB j (by rw [hl]; omega)
      rw [hl] at this; rw [this]
      by_cases h : A.length + 1 ≤ j <;> simp [h]
    rw [hE, show List.range (1 + 1) = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hidx0, hidx1, h1]
    simp only [epochAt]
    rw [pick_range _ _ (by simp; omega), pick_range' _ _ _ (by simp; omega),
      pick_range _ _ (by simp; omega), pick_range' _ _ _ (by simp; omega)]
    simp only [EpochState.cipherOf, EpochState.initial, hc1, CipherAlg.cipher]
    rw [List.take_replicate, List.drop_replicate, List.take_replicate]
    have hsplit : List.map packetOf l = (A ++ [[21]]).map packetOf ++ B.map packetOf := by
      rw [← hl]; simp
    have hlenA : ((A ++ [[21]]).map packetOf).length = A.length + 1 := by simp
    have e1 : (List.map packetOf l).take (A.length + 1) = (A ++ [[21]]).map packetOf := by
      rw [hsplit, List.take_left' hlenA]
    have e2 : ((List.map packetOf l).drop (A.length + 1)).take (l.length - (A.length + 1)) =
        B.map packetOf := by
      rw [hsplit, List.drop_left' hlenA, List.take_of_length_le (by simp; omega)]
    rw [e1, e2]
    have l1 : min (A.length + 1) l.length = ((A ++ [[21]]).map packetOf).length := by simp; omega
    have l2 : min (l.length - (A.length + 1)) (l.length - (A.length + 1)) = (B.map packetOf).length := by
      simp; omega
    rw [l1, l2, wireOf_none, wireOf_none, ← hl]
    simp

end DirectionProps
end Ssh
