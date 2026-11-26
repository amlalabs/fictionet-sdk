import IpTransport
import IpHostPaths
import IpReassemble4
import IpReceive4
import IpAuditR3Witnesses

/-!
# Cross-Model RFC Audit Positive & Negative Witnesses (`audit-claude-udp-ip`)

Turns every IP-layer counterexample from the independent cross-model audit
(`audit-claude-udp-ip`, 2026-11-23) into permanent machine-checked **negative**
witnesses (proving the fixed spec rejects the RFC-violating behavior) paired
with **positive** witnesses (proving the fixed spec accepts valid RFC behavior
without deadlock):

* `C-IP-1`: `Ipv4Built` passes `toNetwork := true` to `Ipv4HostMaySend`, so a
  host can never put a `127/8` loopback destination onto the wire via a gateway
  (RFC 1122 3.2.1.3 (g)), and instead cleanly refuses with `.refused .arguments`
  while continuing to route non-loopback off-link destinations via the gateway.
* `M-IP-1`: `ipv4OptionErrors` ignores IPv4 Timestamp options (type 68) on
  receive when `timestampImplemented = false` beyond generic framing
  (RFC 1122 3.2.1.8 (e)), and `Ipv4ReceiverContract` is parameterized by
  `timestampImplemented` so non-Timestamp receivers can accept Timestamp options
  while Timestamp-implementing receivers still enforce all Timestamp rules.
* `M-IP-2`: `Ipv4TtlForward` upper-bounds the TTL decrement by
  `max 1 (residenceSeconds.getD 0)`, requiring exact decrement by 1 when
  `residenceSeconds = none` (RFC 791 3.2; RFC 1812 5.3.1).
* `m-IP-3`: `walkChain` includes `pos - 40` (per-fragment headers preceding the
  Fragment header) in the `fragmentTooLong` reassembled payload length check for
  non-first fragments as well as first fragments (RFC 8200 4.5).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.AuditClaudeWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness

/-! ## C-IP-1: `Ipv4Built` / `Ipv4Send` never puts `127/8` onto the network -/

/-- Test host with default gateway `192.0.2.1`. -/
def gwCfg : HostConfig := { testCfg with gateways4 := [peerIp4] }

def loopDst : List UInt8 := [127, 0, 0, 1]

def loopWire : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 127, 0, 0, 1] 10 ++
    [0, 53, 0, 53, 0, 8, 0, 0]

def loopDatagram : Ipv4Datagram := Witness.meaningOf loopWire

def loopReq : Send :=
  { ipv6 := false, source := hostIp4, destination := loopDst, protocol := 17, tos := 0,
    hopLimit := none, dontFragment := false, options := [],
    payload := [0, 53, 0, 53, 0, 8, 0, 0] }

/-- Negative witness 1 (C-IP-1): `Ipv4Built` rejects any datagram targeting
`127.0.0.1` (`toNetwork := true` enforces `¬ v4IsLoopback d.header.dst`). -/
theorem c_ip_1_neg_loopback_built_rejected (d : Ipv4Datagram) :
    ¬ Ipv4Built gwCfg 0 loopReq d := by
  intro h
  have hdst : d.header.dst = addr4 loopDst := h.2.2.2.2.1
  have hnlb : ¬ v4IsLoopback d.header.dst := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2
  rw [hdst] at hnlb
  exact hnlb (by unfold v4IsLoopback addr4 loopDst beNat; decide +kernel)

/-- Negative witness 2 (C-IP-1, refuting `loopback_destination_leaves_host`):
no `Ipv4Send` transition may emit `loopReq` onto the link. -/
theorem c_ip_1_neg_loopback_leaves_host_rejected (hop : List UInt8)
    (ds : List Ipv4Datagram) (st' : HostPaths) :
    ¬ Ipv4Send gwCfg emptyPaths 0 0 loopReq (.sent hop ds) st' := by
  rintro ⟨d, ⟨hbuilt, -⟩, -⟩
  exact c_ip_1_neg_loopback_built_rejected d hbuilt

/-- Positive witness 1 (C-IP-1): sending to `127.0.0.1` is cleanly refused with
`.refused .arguments` (no deadlock). -/
theorem c_ip_1_pos_loopback_refused_arguments :
    Ipv4Send gwCfg emptyPaths 0 0 loopReq .refused emptyPaths ∧
    SendResultUp4 gwCfg emptyPaths 0 loopReq .refused (.refused .arguments) := by
  have hno : ¬ ∃ d, Ipv4Built gwCfg 0 loopReq d := by
    rintro ⟨d, hd⟩; exact c_ip_1_neg_loopback_built_rejected d hd
  refine ⟨⟨rfl, ?_⟩, Or.inl ⟨rfl, hno⟩⟩
  rintro ⟨hop, d, st', ⟨hbuilt, -⟩, -⟩
  exact c_ip_1_neg_loopback_built_rejected d hbuilt

/-- Non-loopback off-link UDP datagram `192.0.2.2 -> 198.51.100.1`. -/
def nonLoopWire : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 1] 10 ++
    [0, 53, 0, 53, 0, 8, 0, 0]

def nonLoopDatagram : Ipv4Datagram := Witness.meaningOf nonLoopWire

def nonLoopReq : Send :=
  { ipv6 := false, source := hostIp4, destination := offLink4, protocol := 17, tos := 0,
    hopLimit := none, dontFragment := false, options := [],
    payload := [0, 53, 0, 53, 0, 8, 0, 0] }

def afterNonLoopPaths : HostPaths := ⟨[⟨sendKey nonLoopReq, peerIp4⟩], [], [], []⟩

private theorem nonLoopWire_plain : plainValid nonLoopWire = true := by decide +kernel
private theorem nonLoopDatagram_options : nonLoopDatagram.header.options = [] := by decide +kernel
private theorem nonLoopWire_meaning : ipv4Meaning nonLoopWire true = some nonLoopDatagram := by
  decide +kernel

private theorem nonLoopWire_encodes : Ipv4Encodes nonLoopDatagram nonLoopWire := by
  refine ⟨plainValid_valid nonLoopWire_plain true, by decide +kernel, by decide +kernel, ?_,
    nonLoopWire_meaning⟩
  rw [nonLoopDatagram_options]; intro o ho; cases ho

/-- Positive witness 2 (C-IP-1): a valid non-loopback off-link destination
(`198.51.100.1`) still routes via the default gateway `192.0.2.1`. -/
theorem c_ip_1_pos_nonloopback_routed_via_gateway :
    Ipv4Send gwCfg emptyPaths 0 0 nonLoopReq (.sent peerIp4 [nonLoopDatagram]) afterNonLoopPaths := by
  have hmay : Ipv4HostMaySend (hostAddresses gwCfg) false true false nonLoopDatagram := by
    unfold Ipv4HostMaySend hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
      v4IsLoopback
    decide +kernel
  have hbuilt : Ipv4Built gwCfg 0 nonLoopReq nonLoopDatagram := by
    refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, ⟨[], none, by decide +kernel, ?_⟩,
      ⟨nonLoopWire, nonLoopWire_encodes⟩, hmay⟩
    rw [nonLoopDatagram_options]
    unfold Ipv4OriginatedOptions StandardTime
    refine ⟨?_, rfl, ?_⟩
    · intro ms h; cases h
    · intro i op op' h; simp at h
  have hhop : FirstHop gwCfg emptyPaths (sendKey nonLoopReq) peerIp4 := by
    refine FirstHop.byDefault peerIp4 (by decide +kernel) ?_ (by decide +kernel) ?_
    · intro e he; simp [HostPaths.route, emptyPaths] at he
    · rintro ⟨-, h, -⟩; simp [emptyPaths] at h
  have hcache : CacheAfterSend gwCfg emptyPaths (sendKey nonLoopReq) peerIp4 afterNonLoopPaths := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro e he; simp [afterNonLoopPaths] at he; exact Or.inr he
    · intro _; simp [HostPaths.route, afterNonLoopPaths]
  exact ⟨nonLoopDatagram, ⟨hbuilt, hhop, hcache, fun _ => by decide +kernel⟩,
    Or.inl ⟨by decide +kernel, rfl⟩⟩

/-! ## M-IP-1: Optional IPv4 Timestamp option ignored when `timestampImplemented = false` -/

/-- `192.0.2.1 -> 192.0.2.2`, IHL 6, Timestamp option with length 4, ptr 5, flag 2. -/
def tsFlag2Wire : Bytes :=
  withChecksum [0x46, 0, 0, 24, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    68, 4, 5, 0x02] 10

/-- `192.0.2.1 -> 192.0.2.2`, IHL 6, Timestamp option with length 4, ptr 5, flag 0, overflow 15. -/
def tsFullWire : Bytes :=
  withChecksum [0x46, 0, 0, 24, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    68, 4, 5, 0xF0] 10

def afterPaths : HostPaths := ⟨[⟨sendKey loopReq, peerIp4⟩], [], [], []⟩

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
  refine FirstHop.byDefault peerIp4 (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro e he; simp [HostPaths.route, emptyPaths] at he
  · rintro ⟨-, h, -⟩; simp [emptyPaths] at h

/-- Negative witness 1 (M-IP-1, refuting `tsFlag2_mustReject_unimplemented`):
when `timestampImplemented = false`, `tsFlag2Wire` is NOT `Ipv4MustReject`. -/
theorem m_ip_1_neg_tsFlag2_not_mustReject_unimplemented :
    ¬ Ipv4MustReject tsFlag2Wire false := by
  rintro ⟨e, he, hmand⟩
  have hferr : (frameIpv4Options 20 (slice tsFlag2Wire 20 (v4HeaderLen tsFlag2Wire - 20))).error = none := by
    decide +kernel
  have hfitems : (frameIpv4Options 20 (slice tsFlag2Wire 20 (v4HeaderLen tsFlag2Wire - 20))).items =
      [(20, .tlv 68 4 [5, 2])] := by decide +kernel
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

/-- Positive witness 1 (M-IP-1, refuting `tsFlag2_not_clean_unimplemented`):
with `timestampImplemented = false`, `tsFlag2Wire` is `Clean4` and `Accepted4`. -/
theorem m_ip_1_pos_tsFlag2_clean_and_accepted_unimplemented :
    Clean4 tsFlag2Wire false ∧ Accepted4 testCfg tsFlag2Wire .unicast false := by
  have hwf : WellFormed4 tsFlag2Wire := by
    unfold WellFormed4 ChecksumVerifies tsFlag2Wire; decide +kernel
  have hwh : Whole4 tsFlag2Wire := by unfold Whole4 tsFlag2Wire; decide +kernel
  have haddr : Addressed4 testCfg tsFlag2Wire .unicast := by
    unfold Addressed4 testCfg hostIp4 dirBcast4 tsFlag2Wire; decide +kernel
  have hcl : Clean4 tsFlag2Wire false := by
    unfold Clean4 optionsFault4 routeOpen4 tsFlag2Wire; decide +kernel
  exact ⟨hcl, hwf, hwh, haddr, hcl⟩

/-- Negative witness 2 (M-IP-1): when `timestampImplemented = true`, the same
flag=2 Timestamp option IS still mandatory-rejected. -/
theorem m_ip_1_neg_tsFlag2_mustReject_implemented :
    Ipv4MustReject tsFlag2Wire true := by
  refine ⟨.optionBadFlag 23, ⟨?_, Or.inr (Or.inl ⟨20, .tlv 68 4 [5, 2], ?_, ?_⟩)⟩, rfl⟩
  · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
  · decide +kernel
  · decide +kernel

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

private theorem decode4NoTs_contract : Ipv4ReceiverContract decode4NoTs false where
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

/-- Positive witness 2 (M-IP-1, refuting `contract_rejects_tsFull`): a receiver
meeting `Ipv4ReceiverContract dec false` (no Timestamp support) accepts
`tsFullWire` cleanly. -/
theorem m_ip_1_pos_receiver_contract_unimplemented_accepts_tsFull :
    Ipv4ReceiverContract decode4NoTs false ∧ ∃ d, decode4NoTs tsFullWire = .ok d := by
  refine ⟨decode4NoTs_contract, ?_⟩
  have h : (decode4NoTs tsFullWire).isOk = true := by
    unfold decode4NoTs tsFullWire; decide +kernel
  cases hd : decode4NoTs tsFullWire with
  | error _ => rw [hd] at h; cases h
  | ok d => exact ⟨d, rfl⟩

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

/-- Negative witness 3 (M-IP-1): a receiver meeting `Ipv4ReceiverContract dec true`
(Timestamp implemented) MUST still reject `tsFullWire` (overflow = 15). -/
theorem m_ip_1_neg_receiver_contract_implemented_rejects_tsFull
    (dec : Bytes → Except Ipv4Error Ipv4Datagram) (h : Ipv4ReceiverContract dec true) :
    ∃ e, dec tsFullWire = .error e :=
  h.rejects_when_required _ tsFull_mustReject_default.1

/-! ## M-IP-2: `Ipv4TtlForward` bounds the decrement by `max 1 (residenceSeconds.getD 0)` -/

def ttlHeader (ttl : Nat) : Ipv4Header :=
  { ihl := 5, tos := 0, totalLength := 20, identification := 1, reservedFlag := false,
    df := false, mf := false, fragmentOffset := 0, ttl := BitVec.ofNat 8 ttl,
    protocol := 17, checksum := 0, src := 0xC0000201#32, dst := 0xC6336401#32,
    options := [] }

/-- Negative witness 1 (M-IP-2, refuting `ttl_64_to_1_forward`): with
`residenceSeconds = none`, dropping TTL from 64 to 1 is REJECTED. -/
theorem m_ip_2_neg_ttl_64_to_1_none_rejected :
    ¬ Ipv4TtlForward none ⟨ttlHeader 64, []⟩ ⟨ttlHeader 1, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Negative witness 2 (M-IP-2): with `residenceSeconds = some 4`, dropping TTL
by 5 (`64 -> 59`) exceeds the residence time and is REJECTED. -/
theorem m_ip_2_neg_ttl_64_to_59_res4_rejected :
    ¬ Ipv4TtlForward (some 4) ⟨ttlHeader 64, []⟩ ⟨ttlHeader 59, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Negative witness 3 (M-IP-2): leaving TTL unchanged (`64 -> 64`) is REJECTED. -/
theorem m_ip_2_neg_ttl_unchanged_rejected :
    ¬ Ipv4TtlForward none ⟨ttlHeader 64, []⟩ ⟨ttlHeader 64, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Positive witness 1 (M-IP-2): with `residenceSeconds = none`, exact decrement
by 1 (`64 -> 63`) is accepted. -/
theorem m_ip_2_pos_ttl_64_to_63_none_accepted :
    Ipv4TtlForward none ⟨ttlHeader 64, []⟩ ⟨ttlHeader 63, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Positive witness 2 (M-IP-2): with `residenceSeconds = some 4`, decrementing
by 1 (`64 -> 63`) or by 4 (`64 -> 60`) is accepted (RFC 1812 5.3.1). -/
theorem m_ip_2_pos_ttl_res4_accepted :
    Ipv4TtlForward (some 4) ⟨ttlHeader 64, []⟩ ⟨ttlHeader 63, []⟩ ∧
    Ipv4TtlForward (some 4) ⟨ttlHeader 64, []⟩ ⟨ttlHeader 60, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-! ## m-IP-3: `walkChain` `fragmentTooLong` counts non-first Per-Fragment headers (`pos - 40`) -/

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

/-- Negative witness (m-IP-3): with `dataLen = 59`, `(pos - 40) + 8 * 8184 + 59
= 8 + 65472 + 59 = 65539 > 65535`, so `walkChain` / `ipv6Walk` rejects the
non-first fragment with `.fragmentTooLong 50` (RFC 8200 4.5). -/
theorem m_ip_3_neg_nonfirst_frag_exceeds_65535_rejected :
    (ipv6Walk fragWalkCfg (nonFirstFrag6 59)).result = .error [.fragmentTooLong 50] ∧
    Ipv6HasError fragWalkCfg (nonFirstFrag6 59) (.fragmentTooLong 50) := by
  have hres : (ipv6Walk fragWalkCfg (nonFirstFrag6 59)).result = .error [.fragmentTooLong 50] := by
    unfold ipv6Walk nonFirstFrag6 fragWalkCfg; decide +kernel
  refine ⟨hres, ?_⟩
  refine ⟨by unfold nonFirstFrag6; decide +kernel, by unfold nonFirstFrag6; decide +kernel,
    Or.inr ⟨by unfold nonFirstFrag6; decide +kernel, Or.inr ⟨[.fragmentTooLong 50], hres, by simp⟩⟩⟩

/-- Positive witness (m-IP-3): with `dataLen = 55`, `(pos - 40) + 8 * 8184 + 55
= 8 + 65472 + 55 = 65535 ≤ 65535`, so `ipv6Walk` accepts the non-first fragment
at data offset 56. -/
theorem m_ip_3_pos_nonfirst_frag_exact_65535_accepted :
    (ipv6Walk fragWalkCfg (nonFirstFrag6 55)).result = .ok (.fragmentData 56) := by
  unfold ipv6Walk nonFirstFrag6 fragWalkCfg; decide +kernel

#print axioms loopWire_plain
#print axioms loopDatagram_options
#print axioms loopWire_meaning
#print axioms loopWire_encodes
#print axioms loop_hostMaySend
#print axioms loop_built
#print axioms loop_firstHop
#print axioms tsFull_mustReject_default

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
  refine ⟨rfl, rfl, by decide, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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

/-- Negative: a fragment is not taken. -/
theorem acquiring_discards_fragment :
    ¬ Ipv4AcquiringTakes unaddressed true true
      { offerDatagram with header := { offerDatagram.header with mf := true } } := by
  rintro ⟨-, -, -, hmf, -⟩
  cases hmf

#print axioms init_udp_broadcast_may_send
#print axioms init_unicast_refused
#print axioms init_host_number_source_refused
#print axioms init_non_udp_refused
#print axioms uninitialized_zero_source_refused
#print axioms acquiring_takes_unicast_offer
#print axioms not_acquiring_discards_unicast_offer
#print axioms acquiring_discards_link_broadcast_unicast
#print axioms acquiring_discards_non_udp
#print axioms acquiring_discards_fragment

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
    hopLimit := hl, dontFragment := false, options := [], payload := [], initializing := init }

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

#print axioms dad_ns_from_unspec_initializes
#print axioms rs_from_unspec_initializes
#print axioms tcp_from_unspec_not_built
#print axioms icmp_unicast_from_unspec_not_built
#print axioms ns_hop_limit_from_unspec_not_built
#print axioms ns_without_init_not_built

end FictionetSpec.Ip.AuditClaudeWitnesses
