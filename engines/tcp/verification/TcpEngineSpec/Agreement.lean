import TcpEngineSpec

/-!
Interface agreement between the TCP engine spec and the TCP protocol spec.

The engine's `Segment`, `Header`, `Flags`, `TcpOption` and `SackBlock` are
the protocol spec's, field for field (`Segment.toProto`, `Segment.ofProto`,
inverse both ways), and the engine's readings of a segment are the protocol
spec's (`segLen_toProto`, `ackNumber_toProto`). Every segment the codec
decodes is therefore an `Arrival` the engine handles, and every segment the
engine queues is a protocol `Segment` for the codec to encode.

The second and fourth checks of RFC 9293 section 3.10.7.4 (RST and SYN, with
the RFC 5961 mitigations and ACK throttling) agree for every state and
segment: what `receiveSynchronized` does is an action `TcpProtoSpec.ActionOk`
allows (`reset_agreement`, `syn_challenge_agreement`). They generalize the
single example `resetGap_agreement`.
-/

namespace TcpSpec

private theorem ifPos {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ifNeg {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-! ## One segment type -/

def Flags.toProto (f : Flags) : TcpProtoSpec.Flags :=
  ⟨f.cwr, f.ece, f.urg, f.ack, f.psh, f.rst, f.syn, f.fin⟩

def Flags.ofProto (f : TcpProtoSpec.Flags) : Flags :=
  ⟨f.cwr, f.ece, f.urg, f.ack, f.psh, f.rst, f.syn, f.fin⟩

def Header.toProto (h : Header) : TcpProtoSpec.Header :=
  ⟨h.srcPort, h.dstPort, h.seq, h.ack, h.dataOffset, h.reserved, h.flags.toProto,
    h.window, h.checksum, h.urgent⟩

def Header.ofProto (h : TcpProtoSpec.Header) : Header :=
  ⟨h.srcPort, h.dstPort, h.seq, h.ack, h.dataOffset, h.reserved, Flags.ofProto h.flags,
    h.window, h.checksum, h.urgent⟩

def SackBlock.toProto (b : SackBlock) : TcpProtoSpec.SackBlock := ⟨b.left, b.right⟩

def SackBlock.ofProto (b : TcpProtoSpec.SackBlock) : SackBlock := ⟨b.left, b.right⟩

def TcpOption.toProto : TcpOption → TcpProtoSpec.TcpOption
  | .mss v => .mss v
  | .windowScale n => .windowScale n
  | .sackPermitted => .sackPermitted
  | .sack bs => .sack (bs.map SackBlock.toProto)
  | .timestamps v e => .timestamps v e
  | .unknown k d => .unknown k d

def TcpOption.ofProto : TcpProtoSpec.TcpOption → TcpOption
  | .mss v => .mss v
  | .windowScale n => .windowScale n
  | .sackPermitted => .sackPermitted
  | .sack bs => .sack (bs.map SackBlock.ofProto)
  | .timestamps v e => .timestamps v e
  | .unknown k d => .unknown k d

def Segment.toProto (p : Segment) : TcpProtoSpec.Segment :=
  ⟨p.header.toProto, p.options.map TcpOption.toProto, p.data⟩

def Segment.ofProto (p : TcpProtoSpec.Segment) : Segment :=
  ⟨Header.ofProto p.header, p.options.map TcpOption.ofProto, p.data⟩

theorem TcpOption.ofProto_toProto (o : TcpOption) : TcpOption.ofProto o.toProto = o := by
  cases o <;> simp [TcpOption.toProto, TcpOption.ofProto, SackBlock.toProto, SackBlock.ofProto,
    Function.comp_def]

theorem TcpOption.toProto_ofProto (o : TcpProtoSpec.TcpOption) :
    (TcpOption.ofProto o).toProto = o := by
  cases o <;> simp [TcpOption.toProto, TcpOption.ofProto, SackBlock.toProto, SackBlock.ofProto,
    Function.comp_def]

/-- Every engine segment is a protocol segment and back, unchanged. -/
theorem Segment.ofProto_toProto (p : Segment) : Segment.ofProto p.toProto = p := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩, _, _, _⟩, options, _⟩ := p
  simp [Segment.toProto, Segment.ofProto, Header.toProto, Header.ofProto, Flags.toProto,
    Flags.ofProto, Function.comp_def, TcpOption.ofProto_toProto]

/-- Every protocol segment is an engine segment and back, unchanged. -/
theorem Segment.toProto_ofProto (p : TcpProtoSpec.Segment) : (Segment.ofProto p).toProto = p := by
  obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _⟩, _, _, _⟩, options, _⟩ := p
  simp [Segment.toProto, Segment.ofProto, Header.toProto, Header.ofProto, Flags.toProto,
    Flags.ofProto, Function.comp_def, TcpOption.toProto_ofProto]

/-- SEG.LEN is the protocol spec's. -/
theorem segLen_toProto (p : Segment) : p.toProto.segLen = segmentLength p := rfl

/-- The acknowledgment number is read as the protocol spec reads it. -/
theorem ackNumber_toProto (p : Segment) : p.toProto.ackNumber? = p.ack := rfl

/-- The option values are read from the same options. -/
theorem tsValues_toProto (p : Segment) :
    p.toProto.tsValues = p.options.filterMap (fun
      | .timestamps v e => some (v, e)
      | _ => none) := by
  simp only [TcpProtoSpec.Segment.tsValues, Segment.toProto, List.filterMap_map]
  congr 1
  funext o
  cases o <;> rfl

/-- Every segment the codec decodes is an arrival, and the engine's
    transition function gives it a result in every state, under every
    choice: no decoded segment is outside the engine's input type. -/
theorem decoded_handled (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (seg : TcpProtoSpec.Segment) (_decoded : TcpProtoSpec.decode net bs = .ok seg)
    (t : Tcb) (c : Choice) (time : Tick) (iss : Int) (ce more : Bool) :
    ∃ arrival : Arrival, arrival.segment.toProto = seg ∧ arrival.ce = ce ∧ arrival.more = more ∧
      ∃ result, step t c time (.segment arrival iss) = result :=
  ⟨{ segment := Segment.ofProto seg, ce, more }, Segment.toProto_ofProto seg, rfl, rfl, _, rfl⟩

/-! ## Sequence numbers: the engine's lifted positions and the protocol's residues -/

theorem modulus_value : modulus = 4294967296 := by decide

theorem halfSpace_value : halfSpace = 2147483648 := by decide

theorem wireSeq_toNat (n : Int) : (wireSeq n).toNat = (n % 4294967296).toNat := by
  unfold wireSeq
  rw [modulus_value]
  have : (n % ((4294967296 : Nat) : Int)).toNat < 4294967296 := by omega
  rw [UInt32.toNat_ofNat']
  omega

/-- The shared unambiguous displacement between two 32-bit words, with their
    validity discharged: the forward offset, taken back by a cycle above half
    a cycle, and undefined at exactly half (RFC 1982 section 3.2). -/
theorem signedDistance_words (a b : UInt32) :
    SerialArithmetic.signedDistance SerialArithmetic.tcpBits a.toNat b.toNat =
      let d := (b.toNat + 4294967296 - a.toNat) % 4294967296
      if d < 2147483648 then some (d : Int)
      else if 2147483648 < d then some ((d : Int) - 4294967296) else none := by
  unfold SerialArithmetic.signedDistance SerialArithmetic.distance
  rw [ite_eq_left ⟨⟨by decide, a.toNat_lt⟩, ⟨by decide, b.toNat_lt⟩⟩]
  rfl

/-- The offset of a wire sequence number from a lifted position, as the
    protocol spec computes it. -/
theorem offset_toNat (base : Int) (s : Seq) :
    ((s - wireSeq base).toNat : Int) = ((s.toNat : Int) - base) % 4294967296 := by
  rw [UInt32.toNat_sub, wireSeq_toNat]
  have := s.toNat_lt
  norm_num at this ⊢
  omega


/-- The shared forward offset from a lifted position's residue, as an integer. -/
private theorem forward_offset (base : Int) (s : Seq) :
    (((s.toNat + 4294967296 - (wireSeq base).toNat) % 4294967296 : Nat) : Int) =
      ((s.toNat : Int) - base) % 4294967296 := by
  have hw := wireSeq_toNat base
  have hs := s.toNat_lt
  omega

/-- The total wrapper's default at the antipode is the old lower residue. -/
private theorem getD_form (d : Nat) (D : Int) (same : (d : Int) = D) (range : d < 4294967296) :
    (if d < 2147483648 then some (d : Int)
      else if 2147483648 < d then some ((d : Int) - 4294967296) else none).getD
        (-((2147483648 : Nat) : Int)) =
      (if D < 2147483648 then D else D - 4294967296) := by
  by_cases low : d < 2147483648
  · rw [ite_eq_left low, ite_eq_left (by omega : D < 2147483648), Option.getD_some, same]
  · rw [ite_eq_right low, ite_eq_right (by omega : ¬ D < 2147483648)]
    by_cases high : 2147483648 < d
    · rw [ite_eq_left high, Option.getD_some, same]
    · rw [ite_eq_right high, Option.getD_none]
      omega

theorem liftSeq_eq (base : Int) (s : Seq) :
    liftSeq base s = base +
      (if ((s.toNat : Int) - base) % 4294967296 < 2147483648
        then ((s.toNat : Int) - base) % 4294967296
        else ((s.toNat : Int) - base) % 4294967296 - 4294967296) := by
  unfold liftSeq
  rw [signedDistance_words, halfSpace_value]
  exact congrArg (base + ·) (getD_form _ _ (forward_offset base s) (Nat.mod_lt _ (by decide)))


/-- A lifted position is the base exactly when the wire number is the base's. -/
theorem liftSeq_exact (base : Int) (s : Seq) : liftSeq base s = base ↔ s = wireSeq base := by
  rw [liftSeq_eq]
  constructor
  · intro h
    apply UInt32.toNat_inj.mp
    rw [wireSeq_toNat]
    have := s.toNat_lt
    norm_num at this
    split at h <;> omega
  · intro h
    have hs : (s.toNat : Int) = base % 4294967296 := by
      rw [h, wireSeq_toNat]
      omega
    split <;> omega

/-- RFC 5961 section 3.2: the engine's lifted test of the current receive
    window is the protocol spec's modular one, for every window a 16-bit
    field can announce under a shift of at most 14. -/
theorem rstWindow_agree (base : Int) (window : Nat) (s : Seq) (small : window ≤ 2147483648) :
    TcpProtoSpec.rstInCurrentWindow base window (liftSeq base s) ↔
      TcpProtoSpec.rstInCurrentWindow 0 window ((s - wireSeq base).toNat : Int) := by
  unfold TcpProtoSpec.rstInCurrentWindow
  rw [offset_toNat, liftSeq_eq]
  split <;> omega

/-! ## Second check: RST -/

/-- RFC 9293 section 3.10.7.4, second check, as the engine does it: the
    protocol action of `receiveSynchronized` on an RST. A challenge the RFC
    5961 section 7 throttle withholds is a silent drop. -/
def resetAction (t : Tcb) (p : Segment) : TcpProtoSpec.RxAction :=
  if liftSeq t.rcvNext p.seq = t.rcvNext then
    if t.state = .synReceived ∧ t.passive then .toListen else .reset
  else if TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq) then
    if (challenge t).2 = [] then .dropSilent else .replyAck
  else .dropSilent

/-- What `receiveSynchronized` does with an RST, for every state, segment
    and choice: the exact one resets, a nonexact one in the current window
    is challenged, any other is dropped. -/
theorem reset_engine (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) (rst : p.rst = true) :
    receiveSynchronized t c p ce =
      if liftSeq t.rcvNext p.seq = t.rcvNext then quiet (receiveReset t)
      else if TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq) then
        quiet (challenge t)
      else (t, [], false) := by
  simp [receiveSynchronized, missingTimestamp, pawsReject, rst]

/-- A challenge sends one ACK or, throttled, nothing. -/
theorem challenge_effects (t : Tcb) :
    (challenge t).2 = [] ∨ (challenge t).2 = [acknowledgment t] := by
  unfold challenge
  dsimp only
  split_ifs <;> first | exact Or.inr rfl | exact Or.inl rfl

/-- What the engine's own protocol configuration is: it implements the RFC
    5961 RST and SYN mitigations and the ACK throttle. -/
def EngineProfile (cfg : TcpProtoSpec.LocalConfig) : Prop :=
  cfg.rfc5961Rst = true ∧ cfg.rfc5961Syn = true ∧ cfg.ackThrottle = true

/-- The log agrees with the TCB on what the second and fourth checks read:
    the segment, RCV.NXT, RCV.WND, the phase and whether the open was
    passive. `RecvOk` gives the window bound (`x.d.rcvWnd < 65536 * 2 ^
    rcvShiftNow` with a shift of at most 14). -/
structure ChecksAgree (a : TcpProtoSpec.Agreed) (prior : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Rx) (t : Tcb) (p : Segment) : Prop where
  segment : x.seg = p.toProto
  next : x.d.rcvNxt = wireSeq t.rcvNext
  window : x.d.rcvWnd = t.rcvWindow
  small : x.d.rcvWnd ≤ 2147483648
  synced : TcpProtoSpec.phase a prior = .synReceived ∨ TcpProtoSpec.phase a prior = .synchronized
  passive : (TcpProtoSpec.phase a prior == .synReceived && TcpProtoSpec.passiveOpen prior) =
    decide (t.state = .synReceived ∧ t.passive)

/-- RFC 9293 section 3.10.7.4, second check, RFC 5961 sections 3.2 and 7:
    for every TCB, every RST and every log that agrees with the TCB, the
    action the engine takes is one the protocol spec allows. -/
theorem reset_agreement (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed)
    (prior : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx) (t : Tcb) (p : Segment)
    (profile : EngineProfile cfg) (agree : ChecksAgree a prior x t p) (rst : p.rst = true)
    (echo : TcpProtoSpec.rstEchoAccepted cfg a prior x = true)
    (verdict : x.d.verdict ≠ .rejectSendAck ∧ x.d.verdict ≠ .dropMissingTs) :
    TcpProtoSpec.ActionOk cfg a prior { x with d := { x.d with action := resetAction t p } } := by
  obtain ⟨mitigated, _, throttle⟩ := profile
  obtain ⟨segment, next, window, small, synced, passive⟩ := agree
  have flag : x.seg.header.flags.rst = true := by rw [segment]; exact rst
  have seqEq : x.seg.header.seq = p.seq := by rw [segment]; rfl
  have exact : x.seg.header.seq = x.d.rcvNxt ↔ liftSeq t.rcvNext p.seq = t.rcvNext := by
    rw [seqEq, next, liftSeq_exact]
  have inside : TcpProtoSpec.rstInCurrentWindow 0 x.d.rcvWnd
      ((x.seg.header.seq - x.d.rcvNxt).toNat : Int) ↔
      TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow (liftSeq t.rcvNext p.seq) := by
    rw [seqEq, next, window]
    exact (rstWindow_agree t.rcvNext t.rcvWindow p.seq (window ▸ small)).symm
  have synced' : TcpProtoSpec.SyncedActionOk cfg a prior
      { x with d := { x.d with action := resetAction t p } } (resetAction t p) := by
    unfold TcpProtoSpec.SyncedActionOk
    dsimp only
    rw [passive, ifPos flag]
    by_cases same : liftSeq t.rcvNext p.seq = t.rcvNext
    · have same' := exact.mpr same
      rw [ifNeg (fun h => h.2 same')]
      unfold resetAction
      rw [ifPos same]
      by_cases listen : t.state = .synReceived ∧ t.passive
      · rw [ifPos listen, decide_eq_true listen]; rfl
      · rw [ifNeg listen, decide_eq_false listen]; rfl
    · have differ : x.seg.header.seq ≠ x.d.rcvNxt := fun h => same (exact.mp h)
      rw [ifPos ⟨mitigated, differ⟩]
      unfold resetAction
      rw [ifNeg same]
      by_cases within : TcpProtoSpec.rstInCurrentWindow t.rcvNext t.rcvWindow
          (liftSeq t.rcvNext p.seq)
      · rw [ifPos (inside.mpr within), ifPos within]
        by_cases silent : (challenge t).2 = []
        · rw [ifPos silent]; exact Or.inr ⟨throttle, rfl⟩
        · rw [ifNeg silent]; exact Or.inl rfl
      · rw [ifNeg (fun h => within (inside.mp h)), ifNeg within]
  have echo' : TcpProtoSpec.rstEchoAccepted cfg a prior
      { x with d := { x.d with action := resetAction t p } } = true := echo
  have accepted : (TcpProtoSpec.phase a prior != .start && x.seg.header.flags.rst &&
      !TcpProtoSpec.rstEchoAccepted cfg a prior
        { x with d := { x.d with action := resetAction t p } }) = false := by
    rw [echo']; simp
  unfold TcpProtoSpec.ActionOk
  dsimp only
  rw [ifNeg (by rw [accepted]; exact Bool.false_ne_true)]
  rcases synced with phase | phase <;> rw [phase] <;> dsimp only <;> refine Or.inr ?_ <;>
    rw [ifNeg verdict.1, ifNeg verdict.2, ifPos ⟨flag, mitigated⟩] <;> exact synced'

/-! ## Fourth check: SYN outside a passive SYN-RECEIVED -/

/-- What `receiveSynchronized` does with a SYN that passed the timestamp
    checks, outside a passive SYN-RECEIVED: a throttled challenge ACK,
    whatever the sequence number. -/
theorem syn_challenge_engine (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (syn : p.syn = true) (rst : p.rst = false)
    (present : missingTimestamp t p = false) (paws : pawsReject t p = false)
    (active : ¬(t.state = .synReceived ∧ t.passive)) :
    receiveSynchronized t c p ce = quiet (challenge t) := by
  simp [receiveSynchronized, present, paws, rst, syn, active]

/-- The protocol action of that challenge. -/
def synAction (t : Tcb) : TcpProtoSpec.RxAction :=
  if (challenge t).2 = [] then .dropSilent else .replyAck

/-- RFC 9293 section 3.10.7.4, fourth check, RFC 5961 sections 4.2 and 7:
    for every TCB outside a passive SYN-RECEIVED, every SYN and every log
    that agrees with the TCB, the engine's challenge is an action the
    protocol spec allows, in or out of the window. -/
theorem syn_challenge_agreement (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed)
    (prior : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx) (t : Tcb) (p : Segment)
    (profile : EngineProfile cfg) (agree : ChecksAgree a prior x t p)
    (syn : p.syn = true) (rst : p.rst = false)
    (active : ¬(t.state = .synReceived ∧ t.passive))
    (verdict : x.d.verdict ≠ .rejectSendAck ∧ x.d.verdict ≠ .dropMissingTs) :
    TcpProtoSpec.ActionOk cfg a prior { x with d := { x.d with action := synAction t } } := by
  obtain ⟨_, mitigated, throttle⟩ := profile
  obtain ⟨segment, _, _, _, synced, passive⟩ := agree
  have noRst : x.seg.header.flags.rst = false := by rw [segment]; exact rst
  have isSyn : x.seg.header.flags.syn = true := by rw [segment]; exact syn
  have notPassive : (TcpProtoSpec.phase a prior == .synReceived &&
      TcpProtoSpec.passiveOpen prior) = false := by
    rw [passive]; exact decide_eq_false active
  have challenged : TcpProtoSpec.ChallengeOk cfg (synAction t) := by
    unfold TcpProtoSpec.ChallengeOk synAction
    by_cases silent : (challenge t).2 = []
    · rw [ifPos silent]; exact Or.inr ⟨throttle, rfl⟩
    · rw [ifNeg silent]; exact Or.inl rfl
  have synced' : TcpProtoSpec.SyncedActionOk cfg a prior
      { x with d := { x.d with action := synAction t } } (synAction t) := by
    unfold TcpProtoSpec.SyncedActionOk
    dsimp only
    rw [ifNeg (by rw [noRst]; exact Bool.false_ne_true),
      ifPos ⟨isSyn, notPassive, mitigated⟩]
    exact challenged
  have accepted : (TcpProtoSpec.phase a prior != .start && x.seg.header.flags.rst &&
      !TcpProtoSpec.rstEchoAccepted cfg a prior
        { x with d := { x.d with action := synAction t } }) = false := by
    rw [noRst]; simp
  have notReset : ¬(x.seg.header.flags.rst = true ∧ cfg.rfc5961Rst = true) := by
    rw [noRst]; exact fun h => Bool.false_ne_true h.1
  unfold TcpProtoSpec.ActionOk
  dsimp only
  rw [ifNeg (by rw [accepted]; exact Bool.false_ne_true)]
  rcases synced with phase | phase <;> rw [phase] <;> dsimp only <;> refine Or.inr ?_ <;>
    rw [ifNeg verdict.1, ifNeg verdict.2, ifNeg notReset]
  all_goals
    by_cases inWindow : x.d.inWindow = true
    · rw [ifPos inWindow]; exact synced'
    · rw [ifNeg inWindow]
      exact Or.inr (Or.inl ⟨isSyn, noRst, mitigated, phase ▸ notPassive, challenged⟩)

#print axioms reset_agreement
#print axioms syn_challenge_agreement

end TcpSpec
