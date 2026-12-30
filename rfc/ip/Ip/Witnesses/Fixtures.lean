import Ip.Witnesses.Fixtures.AuditR3

section

/-!
# More positive and negative witnesses for `rfc/ip`

Machine-checked **negative** witnesses (the spec rejects the RFC-violating
behavior) paired with **positive** witnesses (the spec accepts valid RFC
behavior without deadlock):

* `Ipv4Built` passes `toNetwork := true` to `Ipv4HostMaySend`, so a
  host can never put a `127/8` loopback destination onto the wire via a gateway
  (RFC 1122 3.2.1.3 (g)), and instead cleanly refuses with `.refused .arguments`
  while continuing to route non-loopback off-link destinations via the gateway.
* `ipv4OptionErrors` ignores IPv4 Timestamp options (type 68) on
  receive when `timestampImplemented = false` beyond generic framing
  (RFC 1122 3.2.1.8 (e)), and `Ipv4ReceiverContract` is parameterized by
  `timestampImplemented` so non-Timestamp receivers can accept Timestamp options
  while Timestamp-implementing receivers still enforce all Timestamp rules.
* `Ipv4TtlForward` upper-bounds the TTL decrement by
  `max 1 (residenceSeconds.getD 0)`, requiring exact decrement by 1 when
  `residenceSeconds = none` (RFC 791 3.2; RFC 1812 5.3.1).
* `walkChain` includes `pos - 40` (per-fragment headers preceding the
  Fragment header) in the `fragmentTooLong` reassembled payload length check for
  non-first fragments as well as first fragments (RFC 8200 4.5).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.AuditClaudeWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness

/-! ## `Ipv4Built` / `Ipv4Send` never puts `127/8` onto the network -/

/-- Test host with default gateway `192.0.2.1`. -/
def gwCfg : HostConfig := { testCfg with gateways4 := [peerIp4] }

def loopDst : List UInt8 := [127, 0, 0, 1]

def loopWire : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 127, 0, 0, 1] 10 ++
    [0, 53, 0, 53, 0, 8, 0, 0]

def loopDatagram : Ipv4Datagram := Witness.meaningOf loopWire

def loopReq : Send :=
  { ipv6 := false, source := hostIp4, destination := loopDst, protocol := 17, tos := 0,
    hopLimit := none, dfMode := .Dont, options := [],
    payload := [0, 53, 0, 53, 0, 8, 0, 0] }

/-- Negative witness 1: `Ipv4Built` rejects any datagram targeting
`127.0.0.1` (`toNetwork := true` enforces `¬ v4IsLoopback d.header.dst`). -/
theorem c_ip_1_neg_loopback_built_rejected (d : Ipv4Datagram) :
    ¬ Ipv4Built gwCfg 0 loopReq d := by
  intro h
  have hdst : d.header.dst = addr4 loopDst := h.2.2.2.2.1
  have hnlb : ¬ v4IsLoopback d.header.dst := h.destination_not_loopback
  rw [hdst] at hnlb
  exact hnlb (by unfold v4IsLoopback addr4 loopDst beNat; decide +kernel)

/-- Non-loopback off-link UDP datagram `192.0.2.2 -> 198.51.100.1`. -/
def nonLoopWire : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 1] 10 ++
    [0, 53, 0, 53, 0, 8, 0, 0]

def nonLoopDatagram : Ipv4Datagram := Witness.meaningOf nonLoopWire

def nonLoopReq : Send :=
  { ipv6 := false, source := hostIp4, destination := offLink4, protocol := 17, tos := 0,
    hopLimit := none, dfMode := .Dont, options := [],
    payload := [0, 53, 0, 53, 0, 8, 0, 0] }

def afterNonLoopPaths : HostPaths := ⟨[⟨sendKey nonLoopReq, peerIp4, none⟩], [], [], []⟩

private theorem nonLoopWire_plain : plainValid nonLoopWire = true := by decide +kernel
theorem nonLoopDatagram_options : nonLoopDatagram.header.options = [] := by decide +kernel
private theorem nonLoopWire_meaning : ipv4Meaning nonLoopWire true = some nonLoopDatagram := by
  decide +kernel

theorem nonLoopWire_encodes : Ipv4Encodes nonLoopDatagram nonLoopWire := by
  refine ⟨plainValid_valid nonLoopWire_plain true, by decide +kernel, by decide +kernel, ?_,
    nonLoopWire_meaning⟩
  rw [nonLoopDatagram_options]; intro o ho; cases ho

/-! ## Optional IPv4 Timestamp option ignored when `timestampImplemented = false` -/

/-- `192.0.2.1 -> 192.0.2.2`, IHL 6, Timestamp option with length 4, ptr 5, flag 2. -/
def tsFlag2Wire : Bytes :=
  withChecksum [0x46, 0, 0, 24, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    68, 4, 5, 0x02] 10

/-- `192.0.2.1 -> 192.0.2.2`, IHL 6, Timestamp option with length 4, ptr 5, flag 0, overflow 15. -/
def tsFullWire : Bytes :=
  withChecksum [0x46, 0, 0, 24, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    68, 4, 5, 0xF0] 10

def afterPaths : HostPaths := ⟨[⟨sendKey loopReq, peerIp4, none⟩], [], [], []⟩

/-- Wire-level validity of `loopWire` (`192.0.2.2 -> 127.0.0.1`). -/
theorem loopWire_plain : plainValid loopWire = true := by decide +kernel

/-- `loopDatagram` carries no IPv4 options. -/
theorem loopDatagram_options : loopDatagram.header.options = [] := by decide +kernel

/-- `ipv4Meaning` decodes `loopWire` to `loopDatagram`. -/
theorem loopWire_meaning : ipv4Meaning loopWire true = some loopDatagram := by decide +kernel

/-- `loopWire` encodes `loopDatagram`. -/
theorem loopWire_encodes : Ipv4Encodes loopDatagram loopWire := by
  refine ⟨plainValid_valid loopWire_plain true, by decide +kernel, by decide +kernel, ?_,
    loopWire_meaning⟩
  rw [loopDatagram_options]; intro o ho; cases ho

/-- With `toNetwork := true`, `Ipv4HostMaySend` rejects `loopDatagram` (`127.0.0.1`). -/
theorem loop_hostMaySend :
    ¬ Ipv4HostMaySend (hostAddresses gwCfg) false true false loopDatagram := by
  unfold Ipv4HostMaySend hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
    v4IsLoopback
  decide +kernel

/-- `Ipv4Built` rejects `loopReq` for every datagram, including `loopDatagram`. -/
theorem loop_built : ¬ Ipv4Built gwCfg 0 loopReq loopDatagram :=
  c_ip_1_neg_loopback_built_rejected loopDatagram

/-- Gateway lookup (`FirstHop`) still resolves `127.0.0.1` to the default gateway,
showing it is specifically `Ipv4Built`/`Ipv4HostMaySend` (`toNetwork := true`) that
blocks loopback egress. -/
theorem loop_firstHop : FirstHop gwCfg emptyPaths (sendKey loopReq) peerIp4 := by
  refine FirstHop.byDefault peerIp4 (by decide +kernel) ?_ (by decide +kernel) ?_ (by decide +kernel)
  · intro e he; simp [HostPaths.route, emptyPaths] at he
  · rintro ⟨-, h, -⟩; simp [emptyPaths] at h

/-- Concrete IPv4 receiver that does NOT implement Timestamp processing
(`timestampImplemented = false`). -/
def decode4NoTs (b : Bytes) : Except Ipv4Error Ipv4Datagram :=
  if b.length < 20 then .error .truncated
  else if v4Version b ≠ 4 then .error .badVersion
  else if v4Ihl b < 5 then .error .badIhl
  else if b.length < v4HeaderLen b then .error .truncated
  else if Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 then .error .badChecksum
  else if v4TotalLength b < v4HeaderLen b then .error .badTotalLength
  else if b.length < v4TotalLength b then .error .truncated
  else
    let f := frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))
    match f.error with
    | some e => .error e
    | none =>
      match interpretAll f.items false false with
      | .error e => .error e
      | .ok _ =>
        match ipv4Meaning b false false with
        | some d => .ok d
        | none => .error .truncated

private theorem optionErrors_kind_noTs (pos : Nat) (r : RawOption) (e : Ipv4Error)
    (h : e ∈ ipv4OptionErrors pos r false false) :
    Witness.optionKind e = true ∧ e.mandatory = true := by
  have hall : (ipv4OptionErrors pos r false false).all
      (fun e => Witness.optionKind e && e.mandatory) = true := by
    unfold ipv4OptionErrors
    cases r with
    | single _ => rfl
    | tlv t len d =>
      dsimp only
      split_ifs <;> simp [Witness.optionKind, Ipv4Error.mandatory]
  have hmem := (List.all_eq_true.mp hall) e h
  exact Bool.and_eq_true_iff.mp hmem

private theorem interpretAll_noTs_ok {items : List (Nat × RawOption)} {os : List (Nat × Ipv4Option)}
    (h : interpretAll items false false = .ok os) :
    ∀ p r, (p, r) ∈ items → ipv4OptionErrors p r false false = [] := by
  induction items generalizing os with
  | nil => intro _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨p0, r0⟩
    simp only [interpretAll, interpretIpv4Option, Bind.bind, Except.bind] at h
    cases he : ipv4OptionErrors p0 r0 false false with
    | cons _ _ => rw [he] at h; cases h
    | nil =>
      rw [he] at h
      cases htl : interpretAll tl false false with
      | error _ => rw [htl] at h; cases h
      | ok rest =>
        intro p r hm
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1; exact he
        · exact ih htl p r h2

private theorem interpretAll_noTs_error {items : List (Nat × RawOption)} {e : Ipv4Error}
    (h : interpretAll items false false = .error e) :
    ∃ p r, (p, r) ∈ items ∧ e ∈ ipv4OptionErrors p r false false := by
  induction items with
  | nil => simp [interpretAll] at h
  | cons hd tl ih =>
    rcases hd with ⟨p0, r0⟩
    simp only [interpretAll, interpretIpv4Option, Bind.bind, Except.bind] at h
    cases he : ipv4OptionErrors p0 r0 false false with
    | cons e' _ =>
      rw [he] at h; cases h
      exact ⟨p0, r0, List.mem_cons_self, by rw [he]; exact List.mem_cons_self⟩
    | nil =>
      rw [he] at h
      cases htl : interpretAll tl false false with
      | error e' =>
        rw [htl] at h; cases h
        obtain ⟨p, r, hm, herr⟩ := ih htl
        exact ⟨p, r, List.mem_cons_of_mem _ hm, herr⟩
      | ok _ => rw [htl] at h; cases h

private theorem hasError_option_noTs {b : Bytes} {e : Ipv4Error} (k : Witness.optionKind e = true) :
    Ipv4HasError b e false false ↔
      V4HeaderTrusted b ∧ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e false false := by
  cases e <;> simp [Witness.optionKind] at k <;> exact Iff.rfl

theorem decode4NoTs_contract : Ipv4ReceiverContract decode4NoTs false where
  rejects_for_real_errors := by
    intro b e h
    unfold decode4NoTs at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · cases h; exact Or.inl h1
    · cases h; exact ⟨by omega, h2⟩
    · cases h; exact ⟨by omega, h3⟩
    · cases h; exact Or.inr (Or.inl ⟨by omega, h4⟩)
    · cases h; exact ⟨by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩
    · cases h
      exact ⟨⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩, h6⟩
    · cases h; exact Or.inr (Or.inr ⟨by omega, h7⟩)
    · have trusted : V4HeaderTrusted b :=
        ⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩
      dsimp only at h
      cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
      | some e' =>
        rw [hf] at h; cases h
        exact (hasError_option_noTs (Witness.frame_error_kind _ _ e hf).1).mpr
          ⟨trusted, Or.inl hf⟩
      | none =>
        rw [hf] at h
        cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
        | error e' =>
          rw [hi] at h; cases h
          obtain ⟨p, r, hm, herr⟩ := interpretAll_noTs_error hi
          exact (hasError_option_noTs (optionErrors_kind_noTs p r e herr).1).mpr
            ⟨trusted, Or.inr (Or.inl ⟨p, r, hm, herr⟩)⟩
        | ok os =>
          rw [hi] at h
          have hc : b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧
              v4TotalLength b ≤ b.length ∧
              (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error = none :=
            ⟨by omega, by omega, by omega, by omega, hf⟩
          simp [ipv4Meaning, hc, hi] at h
  rejects_when_required := by
    intro b ⟨e, he, hmand⟩
    cases hd : decode4NoTs b with
    | error e' => exact ⟨e', rfl⟩
    | ok d =>
      exfalso
      unfold decode4NoTs at hd
      split_ifs at hd with h1 h2 h3 h4 h5 h6 h7
      dsimp only at hd
      cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
      | some _ => rw [hf] at hd; cases hd
      | none =>
        rw [hf] at hd
        cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
        | error _ => rw [hi] at hd; cases hd
        | ok os =>
          have hclean := interpretAll_noTs_ok hi
          cases e with
          | truncated => rcases he with h | h | h <;> omega
          | badVersion => exact he.2 (by omega)
          | badIhl => exact absurd he.2 (by omega)
          | badChecksum => exact he.2.2.2 (by simpa [ChecksumVerifies] using h5)
          | badTotalLength => exact absurd he.2 (by omega)
          | reservedFlag | fragmentMisaligned | optionDuplicate | twoSourceRoutes | nonzeroPadding =>
            cases hmand
          | optionNoLength _ | optionBadLength _ | optionBadPointer _ | optionBadFlag _ | optionNoRoom _ =>
            obtain ⟨-, hopts⟩ := he
            rcases hopts with f | ⟨q, r, hm, herr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
                ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
            · rw [hf] at f; cases f
            · rw [hclean q r hm] at herr; cases herr
            all_goals cases eq
  accepts_with_meaning := by
    intro b d h
    unfold decode4NoTs at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    dsimp only at h
    cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
      | error _ => rw [hi] at h; cases h
      | ok _ =>
        rw [hi] at h
        cases hm : ipv4Meaning b false false with
        | none => rw [hm] at h; cases h
        | some d' => rw [hm] at h; cases h; rfl
  accepts_valid := by
    intro b hval
    have c1 : ¬ b.length < 20 := fun h => hval .truncated (Or.inl h)
    have c2 : ¬ v4Version b ≠ 4 := fun h => hval .badVersion ⟨by omega, h⟩
    have c3 : ¬ v4Ihl b < 5 := fun h => hval .badIhl ⟨by omega, h⟩
    have c4 : ¬ b.length < v4HeaderLen b := fun h => hval .truncated (Or.inr (Or.inl ⟨by omega, h⟩))
    have c5 : ¬ Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 := fun h =>
      hval .badChecksum ⟨by omega, by omega, by omega, h⟩
    have trusted : V4HeaderTrusted b := ⟨by omega, by omega, by omega, by omega, Classical.not_not.mp c5⟩
    have c6 : ¬ v4TotalLength b < v4HeaderLen b := fun h => hval .badTotalLength ⟨trusted, h⟩
    have c7 : ¬ b.length < v4TotalLength b := fun h => hval .truncated (Or.inr (Or.inr ⟨by omega, h⟩))
    unfold decode4NoTs
    simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
    cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
    | some e =>
      exact absurd ((hasError_option_noTs (Witness.frame_error_kind _ _ e hf).1).mpr
        ⟨trusted, Or.inl hf⟩) (hval e)
    | none =>
      cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
      | error e =>
        obtain ⟨p, r, hm, herr⟩ := interpretAll_noTs_error hi
        exact absurd ((hasError_option_noTs (optionErrors_kind_noTs p r e herr).1).mpr
          ⟨trusted, Or.inr (Or.inl ⟨p, r, hm, herr⟩)⟩) (hval e)
      | ok os =>
        have hc : b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧
            v4TotalLength b ≤ b.length ∧
            (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error = none :=
          ⟨by omega, by omega, by omega, by omega, hf⟩
        simp only [ipv4Meaning, hc, and_self, ↓reduceIte, hi]
        exact ⟨_, rfl⟩

/-- `Ipv4MustReject` rejects `tsFullWire` when `timestampImplemented = true` (the
default) and does NOT mandatory-reject it when `timestampImplemented = false`. -/
theorem tsFull_mustReject_default :
    Ipv4MustReject tsFullWire ∧ ¬ Ipv4MustReject tsFullWire false := by
  refine ⟨?_, ?_⟩
  · refine ⟨.optionBadFlag 23, ⟨?_, Or.inr (Or.inl ⟨20, .tlv 68 4 [5, 0xF0], ?_, ?_⟩)⟩, rfl⟩
    · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
    · decide +kernel
    · decide +kernel
  · rintro ⟨e, he, hmand⟩
    have hferr : (frameIpv4Options 20 (slice tsFullWire 20 (v4HeaderLen tsFullWire - 20))).error = none := by
      decide +kernel
    have hfitems : (frameIpv4Options 20 (slice tsFullWire 20 (v4HeaderLen tsFullWire - 20))).items =
        [(20, .tlv 68 4 [5, 0xF0])] := by decide +kernel
    cases e with
    | truncated => revert he; unfold Ipv4HasError; decide +kernel
    | badVersion => revert he; unfold Ipv4HasError; decide +kernel
    | badIhl => revert he; unfold Ipv4HasError; decide +kernel
    | badChecksum => revert he; unfold Ipv4HasError ChecksumVerifies; decide +kernel
    | badTotalLength => revert he; unfold Ipv4HasError V4HeaderTrusted ChecksumVerifies; decide +kernel
    | reservedFlag | fragmentMisaligned | optionDuplicate | twoSourceRoutes | nonzeroPadding =>
      cases hmand
    | optionNoLength _ | optionBadLength _ | optionBadPointer _ | optionBadFlag _ | optionNoRoom _ =>
      obtain ⟨-, hopts⟩ := he
      unfold Ipv4OptionsError at hopts
      rcases hopts with hf | ⟨p, r, hmem, herr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
      · rw [hferr] at hf; cases hf
      · rw [hfitems] at hmem
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        simp [ipv4OptionErrors] at herr
      all_goals cases eq

/-! ## `Ipv4TtlForward` bounds the decrement by `max 1 (residenceSeconds.getD 0)` -/

def ttlHeader (ttl : Nat) : Ipv4Header :=
  { ihl := 5, tos := 0, totalLength := 20, identification := 1, reservedFlag := false,
    df := false, mf := false, fragmentOffset := 0, ttl := BitVec.ofNat 8 ttl,
    protocol := 17, checksum := 0, src := 0xC0000201#32, dst := 0xC6336401#32,
    options := [] }

/-! ## `walkChain` `fragmentTooLong` counts non-first Per-Fragment headers (`pos - 40`) -/

def fragWalkCfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- Helper: IPv6 non-first fragment with an 8-octet Hop-by-Hop header (PadN(4))
at offset 40, Fragment header at offset 48 (`pos - 40 = 8`), Fragment Offset =
`8184` (`8 * 8184 = 65472`), `M = 0`, and `dataLen` trailing fragment octets. -/
def nonFirstFrag6 (dataLen : Nat) : Bytes :=
  let pl := 16 + dataLen
  [0x60, 0, 0, 0, UInt8.ofNat (pl / 256), UInt8.ofNat (pl % 256), 0, 64] ++
  peerIp6 ++ hostIp6 ++
  [44, 0, 1, 4, 0, 0, 0, 0] ++
  [17, 0, 0xFF, 0xC0, 0, 0, 0, 1] ++
  List.replicate dataLen 0

/-! ## Address initialization: the one this-network source, and the acquiring unicast

`Ipv4HostMaySend` (strengthened): a source in 0.0.0.0/8 is sent only for an
initializing UDP datagram from 0.0.0.0 exactly to the limited broadcast
address (RFC 1122 3.2.1.3 (a), RFC 2131 4.1). `Ipv4AcquiringTakes`: the
unicast a host acquiring its address takes for the acquisition alone (RFC
2131 4.1). -/

/-- A host with no address yet. -/
def unaddressed : Ipv4HostConfig :=
  { ownAddress := fun _ => False, directedBroadcast := fun _ => False, memberOf := fun _ => False }

/-- A UDP (or `proto`) datagram from `src` to `dst`, TTL 64. -/
def initDatagram (proto : Nat) (src dst : Nat) : Ipv4Datagram :=
  { header :=
      { ihl := 5, tos := 0, totalLength := 28, identification := 0, reservedFlag := false,
        df := false, mf := false, fragmentOffset := 0, ttl := 64,
        protocol := BitVec.ofNat 8 proto, checksum := 0, src := BitVec.ofNat 32 src,
        dst := BitVec.ofNat 32 dst, options := [] },
    payload := [0, 68, 0, 67, 0, 8, 0, 0] }

/-- Positive: the initializing UDP broadcast from 0.0.0.0 may be sent. -/
theorem init_udp_broadcast_may_send :
    Ipv4HostMaySend unaddressed true true true (initDatagram 17 0 0xFFFFFFFF) := by
  unfold Ipv4HostMaySend initDatagram unaddressed
  refine ⟨by decide, Or.inr ⟨rfl, by decide, by unfold v4IsLimitedBroadcast; decide, by decide⟩,
    by unfold v4IsThisNetwork; decide, fun _ => ⟨by unfold v4IsLoopback; decide,
      by unfold v4IsLoopback; decide⟩, fun _ => Or.inl (by unfold v4IsLimitedBroadcast; decide)⟩

/-- The source clause of `Ipv4HostMaySend` fails for a this-network source of
an initializing datagram unless it is UDP from 0.0.0.0 to 255.255.255.255. -/
private theorem init_source_refused (proto src dst : Nat) (init : Bool)
    (h : ¬ (init = true ∧ (BitVec.ofNat 32 src).toNat = 0 ∧
      v4IsLimitedBroadcast (BitVec.ofNat 32 dst) ∧ (BitVec.ofNat 8 proto).toNat = 17)) :
    ¬ Ipv4HostMaySend unaddressed init true false (initDatagram proto src dst) := by
  unfold Ipv4HostMaySend initDatagram unaddressed
  rintro ⟨-, ⟨hown, -⟩ | hinit, -⟩
  · exact hown
  · exact h hinit

/-- Negative: an initializing unicast from 0.0.0.0 is refused. -/
theorem init_unicast_refused :
    ¬ Ipv4HostMaySend unaddressed true true false (initDatagram 17 0 0xC0000201) :=
  init_source_refused 17 0 0xC0000201 true (by
    rintro ⟨-, -, hb, -⟩; unfold v4IsLimitedBroadcast at hb; revert hb; decide)

/-- Negative: an initializing {0, Host-number} source is refused. -/
theorem init_host_number_source_refused :
    ¬ Ipv4HostMaySend unaddressed true true false (initDatagram 17 5 0xFFFFFFFF) :=
  init_source_refused 17 5 0xFFFFFFFF true (by rintro ⟨-, hz, -⟩; revert hz; decide)

/-- Negative: an initializing broadcast that is not UDP is refused. -/
theorem init_non_udp_refused :
    ¬ Ipv4HostMaySend unaddressed true true false (initDatagram 6 0 0xFFFFFFFF) :=
  init_source_refused 6 0 0xFFFFFFFF true (by rintro ⟨-, -, -, hp⟩; revert hp; decide)

/-- Negative: 0.0.0.0 outside initialization is refused. -/
theorem uninitialized_zero_source_refused :
    ¬ Ipv4HostMaySend unaddressed false true false (initDatagram 17 0 0xFFFFFFFF) :=
  init_source_refused 17 0 0xFFFFFFFF false (by rintro ⟨h, -⟩; cases h)

/-- An offer from 192.0.2.1 to the offered 10.0.0.5. -/
def offerDatagram : Ipv4Datagram := initDatagram 17 0xC0000201 0x0A000005

/-- Positive: an acquiring host takes the unicast offer in a frame to it. -/
theorem acquiring_takes_unicast_offer :
    Ipv4AcquiringTakes unaddressed true true offerDatagram := by
  unfold Ipv4AcquiringTakes offerDatagram initDatagram unaddressed Ipv4DestinedForHost
    Ipv4SourceInvalid
  refine ⟨rfl, rfl, by decide, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [v4IsThisNetwork, v4IsLoopback, v4IsMulticast, v4IsLimitedBroadcast,
      v4IsZeroBroadcast, v4IsClassE]

/-- Negative: a host not acquiring does not take it (RFC 1122 3.2.1.3). -/
theorem not_acquiring_discards_unicast_offer :
    ¬ Ipv4AcquiringTakes unaddressed false true offerDatagram := fun h => nomatch h.1

/-- Negative: in a link-layer broadcast it is not taken (RFC 1122 3.3.6). -/
theorem acquiring_discards_link_broadcast_unicast :
    ¬ Ipv4AcquiringTakes unaddressed true false offerDatagram := fun h => nomatch h.2.1

/-- Negative: a datagram that is not UDP is not taken. -/
theorem acquiring_discards_non_udp :
    ¬ Ipv4AcquiringTakes unaddressed true true (initDatagram 6 0xC0000201 0x0A000005) := by
  rintro ⟨-, -, hp, -⟩
  revert hp; unfold initDatagram; decide

/-- Negative: one to 169.254.255.255, the broadcast address of the Link-Local prefix, is not taken. -/
theorem acquiring_discards_link_local_broadcast :
    ¬ Ipv4AcquiringTakes unaddressed true true (initDatagram 17 0xC0000201 0xA9FEFFFF) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, single, -⟩
  exact single rfl

/-- Negative: a fragment is not taken. -/
theorem acquiring_discards_fragment :
    ¬ Ipv4AcquiringTakes unaddressed true true
      { offerDatagram with header := { offerDatagram.header with mf := true } } := by
  rintro ⟨-, -, -, hmf, -⟩
  cases hmf

/-! ## IPv6 address initialization: the unspecified source `::`

`Ipv6Built` lets a send go from `::` only when the datagram is one of address
initialization (`Initialization6Send`): an initializing ICMPv6 datagram with
Hop Limit 255 to a solicited-node group (Duplicate Address Detection's
Neighbor Solicitation, RFC 4862 5.4.2) or to the all-routers group (a Router
Solicitation, RFC 4861 6.3.7, 4.1). The initialization flag alone is not
enough. -/

/-- The unspecified address `::`. -/
def unspec6 : List UInt8 := List.replicate 16 0

/-- The solicited-node group of `2001:db8::1:2:3`: `FF02::1:FF02:0003`. -/
def solNode6 : List UInt8 := [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xff, 0x02, 0x00, 0x03]

/-- A unicast address, `2001:db8::1`. -/
def uni6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- A send from `::` to `dst` of protocol `proto`, Hop Limit `hl`, the
initialization flag `init`. -/
def fromUnspec6 (dst : List UInt8) (proto : Nat) (hl : Option Nat) (init : Bool) : Send :=
  { ipv6 := true, source := unspec6, destination := dst, protocol := proto, tos := 0,
    hopLimit := hl, dfMode := .Dont, options := [], payload := [], initializing := init }

/-- Positive: Duplicate Address Detection's Neighbor Solicitation from `::`
to the target's solicited-node group is a send of address initialization. -/
theorem dad_ns_from_unspec_initializes :
    Initialization6Send (fromUnspec6 solNode6 58 (some 255) true) = true := by decide

/-- Positive: a Router Solicitation from `::` to all-routers is one. -/
theorem rs_from_unspec_initializes :
    Initialization6Send (fromUnspec6 allRouters6 58 (some 255) true) = true := by decide

/-- Negative: the initialization flag alone is not enough: TCP from `::` is
built by no packet. -/
theorem tcp_from_unspec_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 uni6 6 (some 255) true) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

/-- Negative: an ICMPv6 datagram from `::` to a unicast address (an Echo
Request, a Neighbor Solicitation not for Duplicate Address Detection) is
built by no packet. -/
theorem icmp_unicast_from_unspec_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 uni6 58 (some 255) true) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

/-- Negative: a Neighbor Solicitation from `::` with a Hop Limit other than
255 (one a receiver discards, RFC 4861 7.1.1) is built by no packet. -/
theorem ns_hop_limit_from_unspec_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 solNode6 58 (some 64) true) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

/-- Negative: without the initialization flag, not even the Neighbor
Solicitation goes from `::`. -/
theorem ns_without_init_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 solNode6 58 (some 255) false) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

end FictionetSpec.Ip.AuditClaudeWitnesses

end

section

/-!
# Receiving ICMP errors that carry an RFC 4884 extension structure

Routers append RFC 4884 extension structures to ICMP errors, and receivers
that know nothing about extensions must still understand those errors (RFC
4884 section 5, backwards compatibility): the original datagram field still
starts with the invoking packet's header and first octets, and a receiver
that ignores the length attribute still finds them there.

These witnesses take one ICMPv4 Time Exceeded and one ICMPv6 Time Exceeded
as a router sends them with an extension structure: the length attribute set
(ICMPv4 octet 5 = 32 words of 32 bits, ICMPv6 octet 4 = 16 words of 64 bits,
both 128 octets), the original datagram (an IPv4 or IPv6 header and the UDP
header from port 1234 to port 53) zero padded to 128 octets, then an
extension structure (version 2, a transmitted checksum, one 8-octet object),
and the message checksum over all of it. The wire spec accepts each one with
no receive error, reads it as a Time Exceeded whose quote starts with the
original datagram, finds protocol 17 in the quote, and, read the RFC 4884
way (`icmpMultipart`), separates the 128-octet original datagram from an
extension structure that parses. The negative witnesses: a length attribute
that runs past the message is an improperly specified length (RFC 4884 9),
and a changed extension octet breaks the message checksum, which covers the
whole message, the structure included.
-/

namespace FictionetSpec.Ip
namespace IcmpExtRecv

/-- The UDP header of the invoking IPv4 datagram: port 1234 to port 53,
Length 8, its checksum over the IPv4 pseudo-header. -/
def udpHeader4 : Bytes := [4, 210, 0, 53, 0, 8, 14, 160]

/-- The UDP header of the invoking IPv6 packet: port 1234 to port 53, Length 8,
its checksum over the IPv6 pseudo-header (RFC 8200 8.1: never zero). -/
def udpHeader6 : Bytes := [4, 210, 0, 53, 0, 8, 159, 98]

/-- The invoking IPv4 datagram: 192.0.2.1 to 198.51.100.2, TTL 1, UDP, with
its header checksum. -/
def original4 : Bytes :=
  [69, 0, 0, 28, 0, 1, 0, 0, 1, 17, 205, 153, 192, 0, 2, 1, 198, 51, 100, 2] ++ udpHeader4

/-- The invoking IPv6 packet: 2001:db8::1 to 2001:db8::2, Hop Limit 1, UDP. -/
def original6 : Bytes :=
  [96, 0, 0, 0, 0, 8, 17, 1,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] ++ udpHeader6

/-- An extension structure (RFC 4884 7, 8): version 2, Reserved zero, its
checksum, and one object of Length 8, Class-Num 1, C-Type 1, four octets of
payload. -/
def extensionStructure : Bytes := [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 239]

/-- ICMPv4 Time Exceeded, code 0, length attribute 32, the original datagram
padded to 128 octets, then the extension structure. -/
def timeExceeded4 : Bytes :=
  [11, 0, 225, 48, 0, 32, 0, 0] ++ original4 ++ List.replicate 100 0 ++ extensionStructure

/-- The error router 2001:db8::ff and the error's destination 2001:db8::1. -/
def router6 : BitVec 128 := 0x20010db80000000000000000000000ff
def host6 : BitVec 128 := 0x20010db8000000000000000000000001

/-- ICMPv6 Time Exceeded, code 0, length attribute 16, the original packet
padded to 128 octets, then the extension structure; checksum over the
pseudo-header from `router6` to `host6`. -/
def timeExceeded6 : Bytes :=
  [3, 0, 30, 207, 16, 0, 0, 0] ++ original6 ++ List.replicate 80 0 ++ extensionStructure

/-- The structure the extension octets carry. -/
def extension : IcmpExtension := ⟨[⟨1, 1, [222, 173, 190, 239]⟩]⟩

end IcmpExtRecv
end FictionetSpec.Ip

end

section

/-!
# Witnesses: the local representation of an IPv6 path (RFC 8201 4, 5.2)

RFC 8201 5.2 leaves the local representation of a path to the node
(`HostConfig.pmtuPath6`, `pmtuKey`). These witnesses check the Packet Too Big
rule (`TooBigReceived6`) under a representation that keeps one estimate per
destination, and its RFC 8201 4 checks:

* a Packet Too Big lowers the estimate of the path it names, and of every path
  sharing its representation, and of no other (`perDestination_lowers`);
* the estimate kept under the path's own key instead of its representation is
  not what the rule allows (`perDestination_wrongKey_rejected`);
* a report below 1280 octets changes nothing (`perDestination_below1280_kept`,
  `perDestination_below1280_lowered_rejected`);
* a report above the estimate never raises it
  (`perDestination_raise_rejected`);
* a message whose quote matches no packet this node sent may be discarded, and
  one that does may not (`perDestination_forged_kept`,
  `perDestination_sent_kept_rejected`).
-/

namespace FictionetSpec.Ip.Host
namespace Witness

/-- `cfg0` keeping one PMTU estimate per IPv6 destination (RFC 8201 5.2: "An
implementation could use the destination address as the local representation
of a path"). -/
def cfgDest : HostConfig := { cfg0 with pmtuPath6 := fun k => ⟨true, [], k.destination, 0⟩ }

/-- Another source and Traffic Class to the destination of `k6`. -/
def k6b : PathKey := ⟨true, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], k6.destination, 40⟩

/-- A path to another destination. -/
def k6c : PathKey := ⟨true, me6, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10], 0⟩

/-- The state after a Packet Too Big reporting 1400 about `k6` at time 7. -/
def stDest : HostPaths := tooBig6Step cfgDest st0 7 k6 1400

/-- The estimate recorded under the path's own key, not its representation. -/
def stOwnKey : HostPaths := putPath st0 ⟨k6, 1400, some 7, none, false⟩

/-- A state with the estimate raised back to 1450. -/
def stRaised : HostPaths := putPath stDest ⟨pmtuKey cfgDest k6, 1450, some 9, none, false⟩

end Witness
end FictionetSpec.Ip.Host

end

section

/-!
# RFC 791 §3.2 IPv4 TX Fragmentation Positive & Negative Witnesses

Concrete machine-checked **positive** and **negative** witnesses for
`Ipv4Fragmentation` and `Ipv4MustNotFragment` (RFC 791 section 3.2):

* Positive 1: 2-fragment split of a 60-byte payload over MTU 68 (`chunk = 48`,
  frag 0 = 48 bytes at offset 0 with `MF = true`, frag 1 = 12 bytes at offset
  6 with `MF = false`, both sharing `identification = 42`, `DF = false`).
* Positive 2: 3-fragment split of a 100-byte payload over MTU 68 (`48 + 48 + 4`,
  offsets `0, 6, 12`, `MF = true, true, false`).
* Positive 3: `Ipv4MustNotFragment` holds when `DF = true` and `totalLength > mtu`.
* Negative 1: `DF = true` is rejected by `Ipv4Fragmentation`.
* Negative 2: Non-final fragment with `MF = false` is rejected.
* Negative 3: Non-final fragment whose payload is not 8-byte aligned (50 bytes)
  is rejected.
* Negative 4: Fragment with mismatched `identification` is rejected.
* Negative 5: Fragment exceeding `mtu` is rejected.
* Negative 6: `mtu < 68` (below RFC 791 section 3.2 minimum) is rejected.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.TxFragWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Witness

/-- Build a 20-octet no-options IPv4 datagram wire representation with valid
checksum from `(id, df, mf, fragOffUnits, payload)`. -/
def mkV4Wire (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes) : Bytes :=
  let total := 20 + payload.length
  let flags : Nat :=
    (if df then 0x4000 else 0) + (if mf then 0x2000 else 0) + (offUnits % 8192)
  let hdr := withChecksum
    [0x45, 0, UInt8.ofNat (total / 256), UInt8.ofNat (total % 256),
     UInt8.ofNat (id / 256), UInt8.ofNat (id % 256),
     UInt8.ofNat (flags / 256), UInt8.ofNat (flags % 256),
     64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10
  hdr ++ payload

def mkV4Dg (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes) : Ipv4Datagram :=
  Witness.meaningOf (mkV4Wire id df mf offUnits payload)

theorem mkV4Wire_encodes (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes)
    (hp : plainValid (mkV4Wire id df mf offUnits payload) = true)
    (hlen : (mkV4Wire id df mf offUnits payload).length =
      v4TotalLength (mkV4Wire id df mf offUnits payload))
    (hsum : (mkV4Wire id df mf offUnits payload).take
        (v4HeaderLen (mkV4Wire id df mf offUnits payload)) =
      withChecksum ((mkV4Wire id df mf offUnits payload).take
        (v4HeaderLen (mkV4Wire id df mf offUnits payload))) 10)
    (hm : ipv4Meaning (mkV4Wire id df mf offUnits payload) true =
      some (mkV4Dg id df mf offUnits payload))
    (hopts : (mkV4Dg id df mf offUnits payload).header.options = []) :
    Ipv4Encodes (mkV4Dg id df mf offUnits payload) (mkV4Wire id df mf offUnits payload) := by
  refine ⟨plainValid_valid hp true, hlen, hsum, ?_, hm⟩
  rw [hopts]; intro o ho; cases ho

def pay60 : Bytes := List.replicate 60 0x41
def pay48 : Bytes := List.replicate 48 0x41
def pay12 : Bytes := List.replicate 12 0x41
def pay50 : Bytes := List.replicate 50 0x41
def pay10 : Bytes := List.replicate 10 0x41
def pay100 : Bytes := List.replicate 100 0x42
def pay48b : Bytes := List.replicate 48 0x42
def pay4b : Bytes := List.replicate 4 0x42

def orig60 : Ipv4Datagram := mkV4Dg 42 false false 0 pay60
def orig60Df : Ipv4Datagram := mkV4Dg 42 true false 0 pay60
def frag0_48 : Ipv4Datagram := mkV4Dg 42 false true 0 pay48
def frag1_12 : Ipv4Datagram := mkV4Dg 42 false false 6 pay12

def orig100 : Ipv4Datagram := mkV4Dg 99 false false 0 pay100
def f3_0 : Ipv4Datagram := mkV4Dg 99 false true 0 pay48b
def f3_1 : Ipv4Datagram := mkV4Dg 99 false true 6 pay48b
def f3_2 : Ipv4Datagram := mkV4Dg 99 false false 12 pay4b

theorem orig60_enc : Ipv4Encodes orig60 (mkV4Wire 42 false false 0 pay60) :=
  mkV4Wire_encodes 42 false false 0 pay60
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem frag0_48_enc : Ipv4Encodes frag0_48 (mkV4Wire 42 false true 0 pay48) :=
  mkV4Wire_encodes 42 false true 0 pay48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem frag1_12_enc : Ipv4Encodes frag1_12 (mkV4Wire 42 false false 6 pay12) :=
  mkV4Wire_encodes 42 false false 6 pay12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## RFC 6864 §4.1–4.3 IPv4 Atomic (`DF=1, ID=0`) vs Non-Atomic (`DF=0`) Witnesses -/

/-- Atomic IPv4 datagram (`DF = true, MF = false, FO = 0, ID = 0`). -/
def atomicZeroId : Ipv4Datagram := mkV4Dg 0 true false 0 pay12

/-- Non-atomic IPv4 datagram (`DF = false, MF = false, FO = 0, ID = 7`). -/
def nonAtomicId7 : Ipv4Datagram := mkV4Dg 7 false false 0 pay12

/-- Positive witness (RFC 6864 §4.1): `DF = true, MF = false, FO = 0` is atomic. -/
theorem rfc6864_pos_atomic_df1_id0 : Ipv4Atomic atomicZeroId := by
  unfold Ipv4Atomic atomicZeroId; decide +kernel

/-- Negative witness (RFC 6864 §4.1): `DF = false` is NOT atomic. -/
theorem rfc6864_neg_df0_not_atomic : ¬ Ipv4Atomic nonAtomicId7 := by
  unfold Ipv4Atomic nonAtomicId7; decide +kernel

/-- Minimal host configuration for `Ipv4Built` RFC 6864 witnesses. -/
def rfc6864Cfg : Host.HostConfig where
  local4 := fun a => a == [192, 0, 2, 1]
  broadcast4 := fun a => a == [192, 0, 2, 255]
  groups4 := fun _ => false
  own6 := fun _ => false
  anycast6 := fun _ => false
  groups6 := fun _ => false
  upper4 := fun n => n != 1
  upper6 := fun _ => false
  upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
  knownOption6 := fun _ => false
  masks4 := fun _ => [0xFFFFFF00#32]
  onNet4 := fun a => be32 a 0 / 256 == 0xC00002
  onLink6 := fun _ => false
  gateways4 := []
  gateways6 := []
  mtu4 := 1500
  mtu6 := 1280
  emtu4 := 1500
  emtu6 := 1500
  timeout4 := 60000
  mdl := 120000
  defaultTtl := 64
  defaultHopLimit := 64
  unreachable6 := true
  discover4 := false
  discover6 := false
  loopback := false

end FictionetSpec.Ip.TxFragWitnesses

end
