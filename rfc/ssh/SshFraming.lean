import SshDirection

/-! # A packet has one framing

RFC 4253 §6: each packet is a uint32 packet_length, a byte padding_length,
n1 bytes of payload and n2 bytes of random padding (n1 = packet_length -
padding_length - 1), so the two length fields fix where the payload and the
padding end. Proved from the spec's definitions alone:

* `unencryptedPacket_inj`: an unencrypted packet followed by anything has one
  reading: payload, padding and what follows are determined.
* `framed_flatten_inj`: a run of such packets has one reading.
* `directionWire_initial_unique`: a direction's wire in its initial key
  epoch (before any NEWKEYS, where cipher, MAC and compression are "none",
  RFC 4253 §6) carries one list of payloads: two receive readings of the same
  bytes deliver the same payloads.

After NEWKEYS the bytes depend on the negotiated cipher, MAC and compression.
The spec leaves the block ciphers, ARCFOUR and zlib as parameters (`Prims`),
so one reading there is not a consequence of the spec: a constant
`Prims.blockEnc`, or a `Prims.zlibOk` that relates one compressed string to
two payloads, gives two readings of one wire. -/

namespace Ssh
namespace FramingProps

open DirectionProps

theorem pow256_4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide

/-- RFC 4253 §6: the packet_length and padding_length fields fix the
payload, the padding and where the packet ends. -/
theorem unencryptedPacket_inj {p1 pad1 r1 p2 pad2 r2 : Bytes}
    (hl1 : 1 + p1.length + pad1.length < 2 ^ 32) (hl2 : 1 + p2.length + pad2.length < 2 ^ 32)
    (hp1 : pad1.length ≤ 255) (hp2 : pad2.length ≤ 255)
    (h : unencryptedPacket p1 pad1 ++ r1 = unencryptedPacket p2 pad2 ++ r2) :
    p1 = p2 ∧ pad1 = pad2 ∧ r1 = r2 := by
  unfold unencryptedPacket at h
  simp only [List.append_assoc] at h
  obtain ⟨hn, hrest⟩ := List.append_inj h (by simp [WireProps.beNat_length])
  have hL : 1 + p1.length + pad1.length = 1 + p2.length + pad2.length := by
    have := congrArg beVal hn
    rw [WireProps.beVal_beNat, WireProps.beVal_beNat, pow256_4, Nat.mod_eq_of_lt hl1,
      Nat.mod_eq_of_lt hl2] at this
    exact this
  simp only [List.singleton_append, List.cons.injEq] at hrest
  obtain ⟨hb, hrest⟩ := hrest
  have hpad : pad1.length = pad2.length := by
    have := congrArg UInt8.toNat hb
    rw [WireProps.ofNat_toNat, WireProps.ofNat_toNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨rfl, hrest2⟩ := List.append_inj hrest (by omega)
  obtain ⟨rfl, rfl⟩ := List.append_inj hrest2 hpad
  exact ⟨rfl, rfl, rfl⟩

/-- `u` is the unencrypted packet of payload `p` with some padding the
packet rules allow (RFC 4253 §6: at most 255 bytes; packet_length a
uint32). -/
def Framed (p u : Bytes) : Prop :=
  ∃ pad : Bytes, pad.length ≤ 255 ∧ 1 + p.length + pad.length < 2 ^ 32 ∧ u = unencryptedPacket p pad

theorem framed_ne_nil {p u : Bytes} (h : Framed p u) : u ≠ [] := by
  obtain ⟨pad, -, -, rfl⟩ := h
  simp [unencryptedPacket]

/-- A run of packets has one reading. -/
theorem framed_flatten_inj {ps1 us1 : List Bytes} (h1 : List.Forall₂ Framed ps1 us1) :
    ∀ {ps2 us2 : List Bytes}, List.Forall₂ Framed ps2 us2 → us1.flatten = us2.flatten → ps1 = ps2 := by
  induction h1 with
  | nil =>
    intro ps2 us2 h2 h
    cases h2 with
    | nil => rfl
    | cons hf _ =>
      simp only [List.flatten_nil, List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (framed_ne_nil hf)
  | cons hf1 _ ih =>
    intro ps2 us2 h2 h
    cases h2 with
    | nil =>
      simp only [List.flatten_nil, List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (framed_ne_nil hf1)
    | cons hf2 h2' =>
      obtain ⟨pad1, hp1, hl1, rfl⟩ := hf1
      obtain ⟨pad2, hp2, hl2, rfl⟩ := hf2
      simp only [List.flatten_cons] at h
      obtain ⟨rfl, -, hr⟩ := unencryptedPacket_inj hl1 hl2 hp1 hp2 h
      rw [ih h2' hr]

/-- With no NEWKEYS among the payloads, every packet is in epoch 0. -/
theorem epochIdxExcept_noNewkeys (ignored : List Nat) (ps : List Bytes) (hno : ∀ p ∈ ps, p ≠ [21])
    (i : Nat) : epochIdxExcept ignored ps i = 0 := by
  unfold epochIdxExcept
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  simp only [List.mem_range] at hj
  rw [List.getElem?_eq_getElem (by omega)]
  have := hno _ (List.getElem_mem (show j < ps.length by omega))
  simp [this]

theorem epochIdxsExcept_noNewkeys (ignored : List Nat) (ps : List Bytes) (hno : ∀ p ∈ ps, p ≠ [21]) :
    epochIdxsExcept ignored ps 0 = List.range ps.length := by
  unfold epochIdxsExcept
  rw [List.filter_eq_self]
  intro j _
  simp [epochIdxExcept_noNewkeys ignored ps hno]

/-- A receive reading of a direction's initial epoch: the wire is the
payloads' unencrypted packets, one after the other. -/
theorem directionWire_initial_framed (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (ps : List Bytes) (wire : Bytes) (ignored : List Nat) (ae : Bool) (st : Strict)
    (hno : ∀ p ∈ ps, p ≠ [21])
    (h : DirectionWire RecvPacketForm P dir kexes L ps wire ignored ae st) :
    ∃ us, List.Forall₂ Framed ps us ∧ wire = us.flatten := by
  obtain ⟨comp, us, macs, hc, hu, hm, hall, hwire⟩ := h
  have hpk : ∀ i, i < ps.length → Framed (ps.getD i []) (us.getD i []) ∧ macs.getD i [] = [] := by
    intro i hi
    obtain ⟨s, hs, hcomp, -, -, hp⟩ := hall i hi
    rw [epochIdxExcept_noNewkeys ignored ps hno] at hs
    obtain rfl : s = EpochState.initial := (Option.some.inj hs).symm
    simp only [EpochState.initial, CompressOk] at hcomp
    rw [initial_framing, hcomp] at hp
    obtain ⟨pad, hp1, -, hl, hu', hm', -, -⟩ := hp
    exact ⟨⟨pad, hp1, hl, hu'⟩, by rw [hm']; rfl⟩
  have hF : List.Forall₂ Framed ps us := by
    rw [List.forall₂_iff_get]
    refine ⟨hu.symm, fun i h1 h2 => ?_⟩
    have := (hpk i h1).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at this
    exact this
  have hmacs : macs = List.replicate us.length [] := by
    rw [List.eq_replicate_iff]
    refine ⟨by omega, fun m hm' => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm'
    have := (hpk i (by omega)).2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  refine ⟨us, hF, ?_⟩
  rw [hwire, epochIdxExcept_noNewkeys ignored ps hno, show List.range (0 + 1) = [0] from rfl]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [epochIdxsExcept_noNewkeys ignored ps hno]
  simp only [epochAt]
  rw [pick_range _ _ (by omega), pick_range _ _ (by omega), List.take_of_length_le (by omega),
    List.take_of_length_le (by omega), hmacs]
  simp only [EpochState.cipherOf, EpochState.initial, CipherAlg.cipher]
  exact wireOf_none us

/-- RFC 4253 §6 in the initial epoch: two receive readings of the same bytes,
neither with a NEWKEYS, deliver the same payloads. -/
theorem directionWire_initial_unique (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (ps1 ps2 : List Bytes) (wire : Bytes) (ignored1 ignored2 : List Nat) (ae1 ae2 : Bool)
    (st1 st2 : Strict) (hno1 : ∀ p ∈ ps1, p ≠ [21]) (hno2 : ∀ p ∈ ps2, p ≠ [21])
    (h1 : DirectionWire RecvPacketForm P dir kexes L ps1 wire ignored1 ae1 st1)
    (h2 : DirectionWire RecvPacketForm P dir kexes L ps2 wire ignored2 ae2 st2) : ps1 = ps2 := by
  obtain ⟨us1, hf1, hw1⟩ := directionWire_initial_framed P dir kexes L ps1 wire ignored1 ae1 st1 hno1 h1
  obtain ⟨us2, hf2, hw2⟩ := directionWire_initial_framed P dir kexes L ps2 wire ignored2 ae2 st2 hno2 h2
  exact framed_flatten_inj hf1 hf2 (hw1.symm.trans hw2)

end FramingProps
end Ssh
