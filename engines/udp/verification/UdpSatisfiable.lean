import UdpEngineSpec
import ProtoBridge

/-! # The UDP specs can be met together

Spec-only; this file imports no translation. It gives a plain Lean model of a
UDP implementation and proves that it meets every obligation of the two UDP
specs at once (`udp_satisfiable`):

* the engine spec's `UdpSpec.WireObligations` for a codec (`codec`): the header read
  and write, every receive outcome allowed by `Udp.Receive` (and the logging
  SHOULD, `Udp.ReceiveRecommended`), and every send an allowed `Udp.Encodes`
  encoding, produced whenever one exists;
* the engine spec's `UdpSpec.Obligations` for an engine (`engine`): it starts
  on exactly the valid settings, in `Config.start`, and every step from every
  reachable state is a spec `Transition` showing the spec's observation;
* the two together on the wire: every datagram the engine hands IP is an
  allowed `Udp.Encodes` encoding (`engine_sends_encode`), and every datagram it
  queues for an application is an acceptance `Udp.Receive` allows
  (`engine_delivers_accepted`).

Both models are deterministic and computable. The one choice the engine spec
leaves open, the ephemeral port, is made by a scan of the configured range
(`firstFree`). Nothing is made trivial: the engine starts on every valid
setting, and the runs at the end show each progress, delivery, capacity and
closing rule doing its work on a concrete host. -/

namespace UdpSatisfiable

/-! ## The protocol: a codec -/

/-- `Udp.TunnelEnabled` as a test. -/
def tunnelEnabled (ports : Udp.TunnelPorts) (port : Nat) : Bool := (ports.modeAt port).isSome

theorem tunnelEnabled_iff (ports : Udp.TunnelPorts) (port : Nat) :
    tunnelEnabled ports port = true ↔ Udp.TunnelEnabled ports port := Iff.rfl

/-- `Udp.ZeroChecksumPermitted` as a test. -/
def zeroPermitted (ctx : Udp.RecvCtx) (port : Nat) : Bool :=
  !ctx.addrs.isV6 || tunnelEnabled ctx.tunnelPorts port

theorem zeroPermitted_iff (ctx : Udp.RecvCtx) (port : Nat) :
    zeroPermitted ctx port = true ↔ Udp.ZeroChecksumPermitted ctx port := by
  unfold zeroPermitted Udp.ZeroChecksumPermitted
  rw [← tunnelEnabled_iff]
  cases ctx.addrs.isV6 <;> simp

/-- `Udp.ZeroChecksumAddressesValid` as a test. -/
def zeroAddressesValid (ctx : Udp.RecvCtx) (port : Nat) : Bool :=
  !ctx.addrs.isV6 || (ctx.tunnelPorts.modeAt port).any (fun m => m.addressesValid ctx.addrs)

theorem zeroAddressesValid_iff (ctx : Udp.RecvCtx) (port : Nat) :
    zeroAddressesValid ctx port = true ↔ Udp.ZeroChecksumAddressesValid ctx port := by
  unfold zeroAddressesValid Udp.ZeroChecksumAddressesValid
  cases ctx.addrs.isV6 <;> simp

/-- `Udp.ZeroChecksumError` as a test. -/
def zeroError (ctx : Udp.RecvCtx) (b : Udp.Bytes) : Bool :=
  match Udp.parseHeader b with
  | some h => decide (h.checksum = Udp.noChecksum) && ctx.addrs.isV6 &&
      !tunnelEnabled ctx.tunnelPorts h.dstPort
  | none => false

theorem zeroError_iff (ctx : Udp.RecvCtx) (b : Udp.Bytes) :
    zeroError ctx b = true ↔ Udp.ZeroChecksumError ctx b := by
  unfold zeroError Udp.ZeroChecksumError
  split
  · rename_i h hp
    have ht := tunnelEnabled_iff ctx.tunnelPorts h.dstPort
    constructor
    · intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
      exact ⟨h, hp, e.1.1, e.1.2, fun h' => by rw [← ht, e.2] at h'; cases h'⟩
    · rintro ⟨h', hp', hz, h6, hn⟩
      obtain rfl : h = h' := Option.some.inj (hp.symm.trans hp')
      have hf : tunnelEnabled ctx.tunnelPorts h.dstPort = false := by
        cases e : tunnelEnabled ctx.tunnelPorts h.dstPort
        · rfl
        · exact absurd (ht.mp e) hn
      simp [hz, h6, hf]
  · rename_i hp
    constructor
    · intro e; cases e
    · rintro ⟨h', hp', _⟩; rw [hp] at hp'; cases hp'

/-- The meaning of an accepted datagram (RFC 768 User Interface, RFC 1122
4.1.3.5). -/
def meaning (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) (checked : Bool) : Udp.Delivered :=
  Udp.Delivered.mk (Udp.replyPort h.srcPort) h.dstPort (Udp.datagramData b h) ctx.addrs checked
    ctx.specificDestination

/-- The receive decision: the first rule that applies, in the order RFC 1122
4.1.3.6, RFC 768 Format and Fields, RFC 8200 8.1, RFC 8085 3.4.1 and RFC 1122
4.1.3.4. -/
def decision (ctx : Udp.RecvCtx) (b : Udp.Bytes) : Except Udp.RecvError Udp.Delivered :=
  if ctx.sourceInvalid then .error .invalidSource
  else match Udp.parseHeader b with
    | none => .error .truncatedHeader
    | some h =>
      if h.length < Udp.headerLen then .error .lengthBelowMinimum
      else if b.length < h.length then .error .lengthExceedsPayload
      else if h.checksum = Udp.noChecksum then
        if zeroPermitted ctx h.dstPort then
          if zeroAddressesValid ctx h.dstPort then
            if Udp.RefusesNoChecksum ctx then .error .noChecksumRefused
            else .ok (meaning ctx b h false)
          else .error .zeroChecksumAddresses
        else .error .zeroChecksumIPv6
      else if Udp.ChecksumMatches ctx b h then .ok (meaning ctx b h true)
      else .error .checksumMismatch

/-- Receiving: the decision, with an IPv6 zero checksum on an unconfigured
port logged whatever reason is chosen (RFC 8200 8.1 "should log the
error"; RFC 6936 section 4 item 8), apart from the standard log, which this
codec does not write (RFC 6936 section 4 item 9). -/
def receive (ctx : Udp.RecvCtx) (b : Udp.Bytes) : Udp.Outcome :=
  match decision ctx b with
  | .ok d => .accept d
  | .error e => .reject e false (zeroError ctx b)

theorem decision_sound (ctx : Udp.RecvCtx) (b : Udp.Bytes) (hi : Udp.IpDelivery ctx) :
    (∀ d, decision ctx b = .ok d → Udp.AcceptAllowed ctx b d) ∧
    (∀ e, decision ctx b = .error e → Udp.RejectAllowed ctx b e) := by
  unfold decision
  cases hs : ctx.sourceInvalid
  · cases hp : Udp.parseHeader b with
    | none =>
      refine ⟨fun d h => ?_, fun e h => ?_⟩ <;> simp at h
      subst h; exact hp
    | some h =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmin : h.length < Udp.headerLen
      · simp only [hmin, ↓reduceIte]
        refine ⟨fun d e => ?_, fun e he => ?_⟩
        · cases e
        · cases he; exact ⟨h, hp, hmin⟩
      simp only [hmin, ↓reduceIte]
      by_cases hmax : b.length < h.length
      · simp only [hmax, ↓reduceIte]
        refine ⟨fun d e => ?_, fun e he => ?_⟩
        · cases e
        · cases he; exact ⟨h, hp, hmax⟩
      simp only [hmax, ↓reduceIte]
      have hl : Udp.LengthOk b h := ⟨by omega, by omega⟩
      by_cases hz : h.checksum = Udp.noChecksum
      · simp only [hz, ↓reduceIte]
        cases hperm : zeroPermitted ctx h.dstPort
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun d e => ?_, fun e he => ?_⟩
          · cases e
          · cases he
            refine ⟨h, hp, hz, fun hp' => ?_⟩
            rw [← zeroPermitted_iff, hperm] at hp'; cases hp'
        · have hp' := (zeroPermitted_iff ctx h.dstPort).mp hperm
          simp only [↓reduceIte]
          cases hav : zeroAddressesValid ctx h.dstPort
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun d e => ?_, fun e he => ?_⟩
            · cases e
            · cases he
              refine ⟨h, hp, hz, hp', fun hv' => ?_⟩
              rw [← zeroAddressesValid_iff, hav] at hv'; cases hv'
          · have hav' := (zeroAddressesValid_iff ctx h.dstPort).mp hav
            simp only [↓reduceIte]
            cases hr : Udp.RefusesNoChecksum ctx
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun d e => ?_, fun e he => ?_⟩
              · cases e
                exact ⟨h, hp, hl, hs, Or.inr ⟨hz, hp', hav', hr, rfl⟩, rfl, rfl, rfl, rfl, rfl, hi⟩
              · cases he
            · simp only [↓reduceIte]
              refine ⟨fun d e => ?_, fun e he => ?_⟩
              · cases e
              · cases he; exact ⟨h, hp, hz, hp', hr⟩
      · simp only [hz, ↓reduceIte]
        by_cases hm : Udp.ChecksumMatches ctx b h
        · simp only [hm, ↓reduceIte]
          refine ⟨fun d e => ?_, fun e he => ?_⟩
          · cases e
            exact ⟨h, hp, hl, hs, Or.inl ⟨hz, hm, rfl⟩, rfl, rfl, rfl, rfl, rfl, hi⟩
          · cases he
        · simp only [hm, ↓reduceIte]
          refine ⟨fun d e => ?_, fun e he => ?_⟩
          · cases e
          · cases he; exact ⟨h, hp, hl, hz, hm⟩
  · simp only [↓reduceIte]
    refine ⟨fun d e => ?_, fun e he => ?_⟩
    · cases e
    · cases he; exact hs

theorem receive_allowed (ctx : Udp.RecvCtx) (b : Udp.Bytes) (hi : Udp.IpDelivery ctx) :
    Udp.Receive ctx b (receive ctx b) := by
  have ⟨ha, hr⟩ := decision_sound ctx b hi
  unfold receive
  split
  · rename_i d hd; exact ha d hd
  · rename_i e he
    refine ⟨hr e he, ?_⟩
    cases hz : zeroError ctx b
    · exact Or.inl rfl
    · exact Or.inr ((zeroError_iff ctx b).mp hz)

/-- The codec also follows the logging SHOULDs of RFC 8200 8.1 and RFC 6936
section 4 item 9. -/
theorem receive_recommended (ctx : Udp.RecvCtx) (b : Udp.Bytes) (hi : Udp.IpDelivery ctx) :
    Udp.ReceiveRecommended ctx b (receive ctx b) := by
  refine ⟨receive_allowed ctx b hi, fun hz e logged zeroLogged ho => ?_⟩
  have hzb := (zeroError_iff ctx b).mpr hz
  unfold receive at ho
  split at ho
  · cases ho
  · injection ho with _ hl hzl
    exact ⟨by rw [← hzl, hzb], fun _ => hl.symm⟩

instance (h : Udp.Header) : Decidable h.Writable := by
  unfold Udp.Header.Writable; infer_instance

instance (d : Udp.Datagram) : Decidable d.Fits := by
  unfold Udp.Datagram.Fits; infer_instance

/-- `Udp.MayOmitChecksum` as a test: the application's choice to omit the
checksum is honored where the spec allows it. -/
def mayOmit (ctx : Udp.SendCtx) (srcPort dstPort : Nat) : Bool :=
  !ctx.requireChecksum &&
    ((!ctx.addrs.isV6 && ctx.checksumOff) ||
      (ctx.addrs.isV6 && tunnelEnabled ctx.tunnelPorts srcPort &&
        tunnelEnabled ctx.receiverTunnelPorts dstPort))

theorem mayOmit_sound (ctx : Udp.SendCtx) (srcPort dstPort : Nat)
    (h : mayOmit ctx srcPort dstPort = true) : Udp.MayOmitChecksum ctx srcPort dstPort := by
  unfold mayOmit at h
  unfold Udp.MayOmitChecksum
  rw [← tunnelEnabled_iff, ← tunnelEnabled_iff]
  cases hr : ctx.requireChecksum <;> cases h6 : ctx.addrs.isV6 <;> cases ho : ctx.checksumOff <;>
    simp_all

/-- Sending: the datagram with the transmitted computed checksum, or with
none where the application turned it off and the spec allows that. -/
def send (ctx : Udp.SendCtx) (d : Udp.Datagram) : Option Udp.Bytes :=
  if d.Fits then
    some (Udp.layout d (if mayOmit ctx d.srcPort d.dstPort then Udp.noChecksum
      else Udp.transmittedChecksum (Udp.computedChecksum ctx.checksumAddrs (Udp.layout d 0))))
  else none

def codec : UdpSpec.WireCodec where
  decodeHeader := Udp.decodeHeader
  encodeHeader := fun h => if h.Writable then some (Udp.headerBytes h) else none
  receive := receive
  send := send

theorem codec_obligations : UdpSpec.WireObligations codec := by
  refine ⟨fun _ => rfl, ?_, ?_, receive_recommended, ?_, ?_⟩
  · intro h out he
    simp only [codec] at he
    split at he
    · rename_i hw; cases he; exact ⟨hw, rfl⟩
    · cases he
  · intro h hw
    simp [codec, hw]
  · intro ctx d out he
    simp only [codec, send] at he
    split at he
    · rename_i hf
      cases he
      refine ⟨hf.1, hf.2.1, hf.2.2, _, rfl, ?_⟩
      split
      · rename_i ho; exact Or.inr ⟨rfl, mayOmit_sound ctx d.srcPort d.dstPort ho⟩
      · exact Or.inl rfl
    · cases he
  · intro ctx d hf
    simp [codec, send, hf]

/-! ## The engine -/

open UdpSpec

/-- Scan `n` ports from `k` for one `address` leaves free. -/
def scan (s : State) (address : Option Address) : Nat → Nat → Option Word
  | _, 0 => none
  | k, n + 1 =>
    if h : k < 65536 then
      if conflicts s ⟨address, ⟨k, h⟩⟩ then scan s address (k + 1) n else some ⟨k, h⟩
    else none

theorem scan_some (s : State) (address : Option Address) :
    ∀ n k p, scan s address k n = some p →
      k ≤ p.val ∧ p.val < k + n ∧ conflicts s ⟨address, p⟩ = false
  | 0, _, _, h => by simp [scan] at h
  | n + 1, k, p, h => by
    simp only [scan] at h
    split at h
    · rename_i hk
      split at h
      · have := scan_some s address n (k + 1) p h
        exact ⟨by omega, by omega, this.2.2⟩
      · rename_i hc
        cases h
        exact ⟨Nat.le_refl _, by simp, by simpa using hc⟩
    · cases h

theorem scan_none (s : State) (address : Option Address) :
    ∀ n k, scan s address k n = none → k + n ≤ 65536 →
      ∀ p : Word, k ≤ p.val → p.val < k + n → conflicts s ⟨address, p⟩ = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, k, h, hb, p, h1, h2 => by
    simp only [scan] at h
    split at h
    · rename_i hk
      split at h
      · rename_i hc
        by_cases e : p.val = k
        · have : p = ⟨k, hk⟩ := Fin.ext e
          subst this; exact hc
        · exact scan_none s address n (k + 1) h (by omega) p (by omega) (by omega)
      · cases h
    · rename_i hk; omega

/-- The first port of the configured ephemeral range that `address` leaves
free (RFC 6056 3.2 leaves the choice open). -/
def firstFree (s : State) (address : Option Address) : Option Word :=
  scan s address s.ephemeralPorts.low.val
    (s.ephemeralPorts.high.val + 1 - s.ephemeralPorts.low.val)

/-- The answer to a bind: `BindResult`, with the ephemeral port chosen by
`firstFree`. -/
def bindChoice (s : State) (address : Option Address) (port : Word) : Except BindError Binding :=
  if foreign s address then .error .addressNotLocal
  else if port.val ≠ 0 then
    if conflicts s ⟨address, port⟩ then .error .inUse
    else if s.socketCapacity ≤ s.bound.length then .error .noRoom else .ok ⟨address, port⟩
  else match firstFree s address with
    | some p => if s.socketCapacity ≤ s.bound.length then .error .noRoom else .ok ⟨address, p⟩
    | none => .error .noEphemeral

theorem bindChoice_allowed (s : State) (address : Option Address) (port : Word) :
    BindResult s address port (bindChoice s address port) := by
  unfold BindResult bindChoice
  split
  · rfl
  split
  · rfl
  have ord := s.ephemeralPorts.ordered
  have top := s.ephemeralPorts.high.isLt
  cases hf : firstFree s address with
  | some p =>
    have ⟨lo, hi, free⟩ := scan_some s address _ _ p hf
    exact Or.inl ⟨p, ⟨lo, by omega⟩, free, rfl⟩
  | none =>
    refine Or.inr ⟨fun p hp => ?_, rfl⟩
    have ⟨lo, hi⟩ := hp
    exact scan_none s address _ _ hf (by omega) p lo (by omega)

/-- A command taken when the engine has room for it. -/
def command (s : State) : Command → State
  | .bind address port => bind s address port (bindChoice s address port)
  | .unbind b => unbind s b
  | .send c => UdpSpec.send s c (sendResult s c)
  | .sourceAddress remote tos => querySource s remote tos
  | .maxSizes localAddress remote tos => queryMaxSizes s localAddress remote tos
  | .advise a => UdpSpec.advise s a

/-- One step of the engine. -/
def step (s : State) : Action → Observation × State
  | .ipStep none => (.stepped false, s)
  | .ipStep (some i) => if ipRoom s then (.stepped true, ipInput s i) else (.stepped false, s)
  | .userStep none => (.stepped false, s)
  | .userStep (some c) => if userRoom s then (.stepped true, command s c) else (.stepped false, s)
  | .drainUser b => (.delivery b (userOutput s b).1, (userOutput s b).2)
  | .drainAnswer => (.answer (answerOutput s).1, (answerOutput s).2)
  | .drainIp => (.ip (ipOutput s).1, (ipOutput s).2)
  | .setHost v => (.stepped true, setHost s v)

theorem step_refines (s : State) (a : Action) : Transition s a (step s a).1 (step s a).2 := by
  cases a with
  | ipStep i =>
    cases i with
    | none => exact .ipEmpty s
    | some i =>
      simp only [step]
      split
      · rename_i room
        exact .ipInput s i room
      · rename_i busy
        exact .ipFull s i (by simpa using busy)
  | userStep c =>
    cases c with
    | none => exact .userEmpty s
    | some c =>
      simp only [step]
      split
      · rename_i room
        cases c with
        | bind address port => exact .userBind s address port _ room (bindChoice_allowed s address port)
        | unbind b => exact .userUnbind s b room
        | send c => exact .userSend s c _ room rfl
        | sourceAddress remote tos => exact .userSource s remote tos room
        | maxSizes l remote tos => exact .userMaxSizes s l remote tos room
        | advise a => exact .userAdvise s a room
      · rename_i busy
        exact .userFull s c (by simpa using busy)
  | drainUser b => exact .drainUser s b
  | drainAnswer => exact .drainAnswer s
  | drainIp => exact .drainIp s
  | setHost v => exact .setHost s v

instance (c : Config) : Decidable c.Valid := inferInstanceAs (Decidable (0 < c.reportCapacity))

/-- The engine: it holds the spec's state, starts on every valid setting,
and steps deterministically. -/
def engine : Engine State where
  start c addresses ip := if c.Valid then some (c.start addresses ip) else none
  step := step
  view := id
  admits _ := True
  hosts _ := True
  takes _ := True

theorem engine_obligations : UdpSpec.Obligations engine := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, ?_,
    fun st a _ _ => step_refines st a⟩
  · intro c addresses ip st h
    simp only [engine] at h
    split at h
    · rename_i hv; exact ⟨hv, trivial, trivial⟩
    · cases h
  · intro c addresses ip hv _ _
    simp [engine, hv]
  · exact ⟨Config.mk 64 1 (PortRange.mk 49152 65535 (by decide) (by decide)) true false 2,
      Nat.one_pos, trivial⟩
  · intro c addresses ip st h
    simp only [engine] at h
    split at h
    · cases h; rfl
    · cases h

/-! ## The two specs together on the wire -/

/-- The fixed IP facts a step never changes. -/
theorem ipInput_fixed (s : State) (i : IpInput) :
    (ipInput s i).addresses = s.addresses ∧ (ipInput s i).ip = s.ip ∧
      (ipInput s i).pending = s.pending := by
  cases i with
  | datagram p =>
    simp only [ipInput, UdpSpec.receive]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · simp only [unreachable]; split <;> exact ⟨rfl, rfl, rfl⟩
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩

/-- Whether an action is a new view. -/
def isSetHost : Action → Bool
  | .setHost _ => true
  | _ => false

/-- Only a new view changes the host's addresses and IP's services. -/
theorem step_fixed (s : State) (a : Action) (notHost : isSetHost a = false) :
    (step s a).2.addresses = s.addresses ∧ (step s a).2.ip = s.ip := by
  cases a with
  | ipStep i =>
    cases i with
    | none => exact ⟨rfl, rfl⟩
    | some i =>
      simp only [step]
      split
      · exact ⟨(ipInput_fixed s i).1, (ipInput_fixed s i).2.1⟩
      · exact ⟨rfl, rfl⟩
  | userStep c =>
    cases c with
    | none => exact ⟨rfl, rfl⟩
    | some c =>
      simp only [step]
      split
      · cases c <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  | drainUser b => simp only [step, userOutput]; split <;> exact ⟨rfl, rfl⟩
  | drainAnswer => exact ⟨rfl, rfl⟩
  | drainIp => simp only [step, ipOutput]; split <;> exact ⟨rfl, rfl⟩
  | setHost v => simp [isSetHost] at notHost

/-- GET_SRCADDR stays sound across a step when every new view is sound. -/
theorem step_sound (s : State) (a : Action) (sound : SourceSound s.ip s.addresses)
    (views : ∀ v, a = .setHost v → SourceSound v.services v.addresses) :
    SourceSound (step s a).2.ip (step s a).2.addresses := by
  cases hk : isSetHost a with
  | false =>
    obtain ⟨ha, hi⟩ := step_fixed s a hk
    rw [ha, hi]
    exact sound
  | true =>
    cases a <;> simp only [isSetHost, Bool.false_eq_true] at hk
    rename_i v
    obtain ⟨ha, hi, -⟩ := setHost_keeps s v
    simp only [step]
    rw [ha, hi]
    exact views v rfl

/-- An outgoing datagram is an allowed protocol encoding of some send. -/
def OnWire (o : Outgoing) : Prop :=
  ∃ c : Send, ∃ addrs, UdpBridge.addrsOf o.source o.destination = some addrs ∧
    Udp.Encodes { addrs, checksumOff := !c.checksum }
      ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩ (o.bytes.map toU)

/-- Every send waiting for IP is on the wire. -/
def PendingOnWire (s : State) : Prop := ∀ o, s.pending = some (.send o) → OnWire o

theorem ipOutput_send (s : State) (o : Outgoing) (h : (ipOutput s).1 = some (.send o)) :
    s.pending = some (.send o) := by
  rcases hp : s.pending with _ | q <;> rcases hr : s.verdict with _ | v <;>
    cases ht : s.ipTurn <;> simp [ipOutput, hp, hr, ht] at h
  all_goals ((try cases q) <;> (try cases v) <;> simp_all [Request.output, Verdict.output])

theorem step_pendingOnWire (s : State) (a : Action) (sound : SourceSound s.ip s.addresses)
    (inv : PendingOnWire s) : PendingOnWire (step s a).2 := by
  intro o ho
  cases a with
  | ipStep i =>
    cases i with
    | none => exact inv o ho
    | some i =>
      simp only [step] at ho
      split at ho
      · exact inv o (by rw [← (ipInput_fixed s i).2.2]; exact ho)
      · exact inv o ho
  | userStep c =>
    cases c with
    | none => exact inv o ho
    | some c =>
      simp only [step] at ho
      split at ho
      · rename_i room
        have idle : s.pending = none := by
          simp only [userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at room
          exact room.1
        cases c with
        | send c =>
          obtain ⟨x, hx, rfl⟩ := send_queues s c o ho
          obtain ⟨addrs, ha, he⟩ := UdpBridge.send_encodes s sound c x hx
          exact ⟨c, addrs, ha, he⟩
        | advise a => simp [command, UdpSpec.advise] at ho
        | bind => simp [command, UdpSpec.bind, idle] at ho
        | unbind => simp [command, UdpSpec.unbind, idle] at ho
        | sourceAddress => simp [command, querySource, idle] at ho
        | maxSizes => simp [command, queryMaxSizes, idle] at ho
      · exact inv o ho
  | drainUser b =>
    simp only [step, userOutput] at ho
    split at ho <;> exact inv o ho
  | drainAnswer => exact inv o ho
  | drainIp =>
    simp only [step, ipOutput] at ho
    split at ho <;> first | exact inv o ho | cases ho
  | setHost v =>
    simp only [step] at ho
    rw [setHost_pending] at ho
    rcases hp : s.pending with _ | r
    · rw [hp] at ho
      cases ho
    · rw [hp] at ho
      by_cases hw : r.withdrawn v = true
      · simp [hw] at ho
      · have hr : r = .send o := by simpa [hw] using ho
        subst hr
        exact inv o hp

/-- Every datagram the engine hands IP, in any run from a start on a host
whose GET_SRCADDR is sound, and whose every new view is sound, is an
allowed encoding under the protocol spec (RFC 768, RFC 8200 8.1). -/
theorem engine_sends_encode (c : Config) (addresses : List Address) (ip : IpServices)
    (sound : SourceSound ip addresses) (st : State) (hs : engine.start c addresses ip = some st)
    (acts : List Action) (views : ∀ v, Action.setHost v ∈ acts → SourceSound v.services v.addresses)
    (o : Outgoing)
    (shown : Observation.ip (some (.send o)) ∈ (engine.run st acts).1) : OnWire o := by
  have start : st = c.start addresses ip := by
    simp only [engine] at hs; split at hs
    · cases hs; rfl
    · cases hs
  have base : SourceSound st.ip st.addresses ∧ PendingOnWire st := by
    subst start
    exact ⟨sound, fun o h => by cases h⟩
  clear hs start
  induction acts generalizing st with
  | nil => cases shown
  | cons a «as» ih =>
    obtain ⟨sound', inv⟩ := base
    simp only [Engine.run, List.mem_cons] at shown
    rcases shown with here | later
    · cases a with
      | drainIp =>
        simp only [engine, step, Observation.ip.injEq] at here
        exact inv o (ipOutput_send st o here.symm)
      | ipStep i =>
        cases i with
        | none => simp [engine, step] at here
        | some i => simp only [engine, step] at here; split at here <;> cases here
      | userStep c =>
        cases c with
        | none => simp [engine, step] at here
        | some c => simp only [engine, step] at here; split at here <;> cases here
      | drainUser b => simp [engine, step] at here
      | drainAnswer => simp [engine, step] at here
      | setHost v => simp [engine, step] at here
    · refine ih (engine.step st a).2 (fun v hv => views v (List.mem_cons_of_mem _ hv)) later ?_
      exact ⟨step_sound st a sound' (fun v e => views v (e ▸ List.mem_cons_self ..)),
        step_pendingOnWire st a sound' inv⟩

/-- Every datagram the engine queues for an application, from a datagram IP
handed up as the interface states (`FromIp`), is an acceptance the protocol
spec allows, with the meaning delivered (RFC 768, RFC 8200 8.1, RFC 1122
4.1.3.4 to 4.1.3.6). `invalid` is IP's classification of invalid sources. -/
theorem engine_delivers_accepted (st : State) (p : Datagram) (b : Binding) (r : Received)
    (invalid : Address → Bool) (hf : FromIp st.addresses invalid p)
    (queued : (engine.step st (.ipStep (some (.datagram p)))).2.inbox b =
      st.inbox b ++ [.datagram r]) :
    ∃ addrs, UdpBridge.addrsOf p.source p.destination = some addrs ∧
      Udp.ReceiveRecommended (UdpBridge.recvCtx p st.requireChecksum addrs st.addresses invalid)
        (p.bytes.map toU) (.accept (UdpBridge.deliveredOf r addrs)) := by
  simp only [engine, step, ipInput] at queued
  replace queued : (UdpSpec.receive st p).inbox b = st.inbox b ++ [.datagram r] := by
    split at queued
    · exact queued
    · have := congrArg List.length queued
      simp at this
  rcases receive_queues st p b with same | ⟨r', hacc, -, hq⟩
  · rw [same] at queued
    have := congrArg List.length queued
    simp at this
  · rw [hq] at queued
    have e := List.append_cancel_left queued
    simp only [List.cons.injEq, Delivery.datagram.injEq, and_true] at e
    subst e
    exact UdpBridge.accepts_allowed st.addresses invalid st.requireChecksum p r' hacc hf

/-- Both UDP specs can be met at once: the codec meets the wire obligations
and the logging SHOULD of the protocol spec, the engine meets the engine
spec's, and
on the wire the engine's sends are protocol encodings. -/
theorem udp_satisfiable :
    UdpSpec.WireObligations codec ∧
    (∀ ctx b, Udp.IpDelivery ctx → Udp.ReceiveRecommended ctx b (codec.receive ctx b)) ∧
    UdpSpec.Obligations engine ∧
    (∀ c addresses ip, SourceSound ip addresses → ∀ st, engine.start c addresses ip = some st →
      ∀ acts, (∀ v, Action.setHost v ∈ acts → SourceSound v.services v.addresses) →
      ∀ o, Observation.ip (some (.send o)) ∈ (engine.run st acts).1 → OnWire o) ∧
    (∀ st p b r invalid, FromIp st.addresses invalid p →
      (engine.step st (.ipStep (some (.datagram p)))).2.inbox b = st.inbox b ++ [.datagram r] →
      ∃ addrs, UdpBridge.addrsOf p.source p.destination = some addrs ∧
        Udp.ReceiveRecommended (UdpBridge.recvCtx p st.requireChecksum addrs st.addresses invalid)
          (p.bytes.map toU) (.accept (UdpBridge.deliveredOf r addrs))) :=
  ⟨codec_obligations, receive_recommended, engine_obligations,
    fun c addresses ip sound st hs acts views o shown =>
      engine_sends_encode c addresses ip sound st hs acts views o shown,
    engine_delivers_accepted⟩

/-! ## Progress, capacity and closing on the engine

The engine spec's liveness theorems hold for every run of the engine,
through `run_refines`: a waiting send and a waiting verdict reach IP
within two `drainIp` steps, and a waiting delivery reaches its application
within `i + 1` reads. -/

theorem engine_send_progress (st : State) (hr : engine.Reachable st) (out : Request)
    (has : st.pending = some out) (acts : List Action)
    (kept : ∀ a ∈ acts, a.withdraws out = false)
    (drained : (if st.ipTurn = .send then 1 else 2) ≤ acts.countP Action.isDrainIp) :
    Observation.ip (some out.output) ∈ (engine.run st acts).1 :=
  send_sent st _ acts _ out (engine_obligations.run_refines acts st hr (fun _ _ => trivial)) has
    kept drained

theorem engine_verdict_progress (st : State) (hr : engine.Reachable st) (v : Verdict)
    (has : st.verdict = some v) (acts : List Action)
    (drained : (if st.ipTurn = .verdict then 1 else 2) ≤ acts.countP Action.isDrainIp) :
    Observation.ip (some v.output) ∈ (engine.run st acts).1 :=
  verdict_sent st _ acts _ v (engine_obligations.run_refines acts st hr (fun _ _ => trivial)) has
    drained

theorem engine_delivery_progress (st : State) (hr : engine.Reachable st) (b : Binding) (i : Nat)
    (d : Delivery) (at_ : (st.inbox b)[i]? = some d) (acts : List Action)
    (kept : ∀ a ∈ acts, a.unbinds b = false) (reads : i < acts.countP (Action.drains b)) :
    Observation.delivery b (some d) ∈ (engine.run st acts).1 :=
  delivery_read st _ acts _ b i d (engine_obligations.run_refines acts st hr (fun _ _ => trivial)) at_ kept reads

/-! ## Runs that show nothing is vacuous

A host 192.0.2.1 with one peer 198.51.100.2; settings: 16 octets of receive
buffer per binding (one "abc" datagram costs 11), one unread report per
binding, the dynamic range 49152..65535, Port Unreachable on, and room for
two bindings. -/

deriving instance DecidableEq for Except
deriving instance DecidableEq for UdpSpec.Answer
deriving instance DecidableEq for UdpSpec.Observation

def here : Address := .v4 [192, 0, 2, 1] rfl
def there : Address := .v4 [198, 51, 100, 2] rfl

def services : IpServices where
  source remote _ := if remote.isV4 then some here else none
  maxSizes _ _ _ := (1500, 1500)

theorem services_below : IpBelow [here] services := by
  refine ⟨?_, ?_⟩
  · intro a ha; simp at ha; subst ha; decide
  · intro remote tos a h
    simp only [services] at h
    split at h
    · rename_i h4; cases h
      refine ⟨by simp, ?_⟩
      show (here.isV4 == remote.isV4) = true
      rw [h4]; rfl
    · cases h

def config : Config :=
  { receiveBuffer := 16, reportCapacity := 1,
    ephemeralPorts := ⟨49152, 65535, by decide, by decide⟩,
    reportUnreachable := true, requireChecksum := false, socketCapacity := 2 }

def st0 : State := config.start [here] services

theorem starts : engine.start config [here] services = some st0 := rfl

theorem st0_reachable : engine.Reachable st0 := .start starts

def k : Binding := ⟨none, 1234⟩

/-- The send of the worked example: "abc" from port 1234 to 198.51.100.2
port 53. -/
def abc : Send := { binding := k, destination := there, destinationPort := 53, payload := [97, 98, 99] }

/-- The peer's reply: "abc" from 198.51.100.2 port 53 to `port`, with its
RFC 768 checksum (0x4A37 for port 1234; the sum does not depend on order). -/
def reply (port : Word) (checksum : List Octet) : Datagram :=
  { source := there, destination := here, specificDestination := here,
    bytes := [0, 53] ++ octets port ++ [0, 11] ++ checksum ++ [97, 98, 99],
    options := [], tos := 0, replyAllowed := true, directedBroadcast := false }

def replyReceived : Received :=
  { source := there, sourcePort := 53, destination := here, specificDestination := here,
    destinationPort := 1234, payload := [97, 98, 99], options := [], tos := 0, checksummed := true }

/-- An ICMP Port Unreachable from the peer about the example datagram. -/
def unreachableError : IcmpError :=
  { sender := there, destination := here, options := [], type := 3, code := 3,
    rest := [0, 0, 0, 0], rest_four := rfl,
    originalHeader := [], localAddress := here, remote := there,
    quoted := datagramFor abc here }

/-- What goes to IP for `abc`: the worked datagram with its RFC 768 checksum
0x4A37, and IP's defaults for options, TTL, TOS and DF. -/
def sent : Outgoing :=
  { source := here, destination := there,
    bytes := [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A, 0x37, 97, 98, 99],
    options := [], ttl := none, tos := none, dontFragment := false }

/-- The report the ICMP error becomes: the error whole, with the ports read
from the quoted header. -/
def unreachableReport : IcmpReport :=
  { error := unreachableError, localPort := 1234, remotePort := 53 }

/-- Bind and send (RFC 768 User Interface): the bind is granted, the send is
answered with its source, and the datagram reaches IP, checksum and all
(`send_sent`). -/
theorem run_bind_send :
    (engine.run st0 [.userStep (some (.bind none 1234)), .drainAnswer,
      .userStep (some (.send abc)), .drainAnswer, .drainIp]).1 =
    [.stepped true, .answer (some (.bound none 1234 (.ok k))),
     .stepped true, .answer (some (.sent (.ok here))),
     .ip (some (.send sent))] := by
  decide +kernel

def st1 : State := (engine.run st0 [.userStep (some (.bind none 1234)), .drainAnswer]).2

/-- Delivery, the receive buffer, and ICMP errors (RFC 768, RFC 1122 4.1.3.3):
the reply is delivered and released; a second copy does not fit the 16-octet
buffer, is dropped as `full` and released; an ICMP error is still queued
behind the full buffer (`icmp_passed_up`); with the binding's one report
held, a second error is not taken and stays with IP
(`full_reports_hold_input`), so none is discarded. Reading the binding gives
the datagram, then the report, then nothing. -/
theorem run_receive :
    (engine.run st1 [.ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp,
      .ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp,
      .ipStep (some (.icmp unreachableError)), .ipStep (some (.icmp unreachableError)),
      .drainUser k, .drainUser k, .drainUser k]).1 =
    [.stepped true, .ip (some .release), .stepped true, .ip (some .release),
     .stepped true, .stepped false,
     .delivery k (some (.datagram replyReceived)),
     .delivery k (some (.icmpError unreachableReport)),
     .delivery k none] := by
  decide +kernel

theorem run_receive_drops :
    (engine.run st1 [.ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp,
      .ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp,
      .ipStep (some (.icmp unreachableError)), .ipStep (some (.icmp unreachableError))]).2.drops
      .full = 1 := by
  decide +kernel

/-- A corrupted datagram is silently discarded (RFC 1122 4.1.3.4): nothing is
delivered, it is counted as `badChecksum`, and it is released. -/
theorem run_bad_checksum :
    (engine.run st1 [.ipStep (some (.datagram (reply 1234 [0x4A, 0x38]))), .drainUser k,
      .drainIp]).1 =
      [.stepped true, .delivery k none, .ip (some .release)] ∧
    (engine.run st1 [.ipStep (some (.datagram (reply 1234 [0x4A, 0x38])))]).2.drops
      .badChecksum = 1 := by
  decide +kernel

/-- Port Unreachable (RFC 1122 4.1.3.1): a datagram to unbound port 9 is
reported to IP on the next `drainIp` (`verdict_sent`). -/
theorem run_port_unreachable :
    (engine.run st1 [.ipStep (some (.datagram (reply 9 [0x4F, 0x00]))), .drainIp]).1 =
      [.stepped true, .ip (some (.portUnreachable (reply 9 [0x4F, 0x00])))] := by
  decide +kernel

/-- One verdict per datagram: while the verdict on the datagram to unbound
port 9 waits, the next datagram stays with IP; once IP takes that Port
Unreachable request, the next datagram is taken, delivered and released. -/
theorem run_verdict_waits :
    (engine.run st1 [.ipStep (some (.datagram (reply 9 [0x4F, 0x00]))),
      .ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp,
      .ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp, .drainUser k]).1 =
    [.stepped true, .stepped false,
     .ip (some (.portUnreachable (reply 9 [0x4F, 0x00]))),
     .stepped true, .ip (some .release),
     .delivery k (some (.datagram replyReceived))] := by
  decide +kernel

/-- The socket table (capacity 2) and the one-command interface: port 0
gets the first free ephemeral port; a third bind is refused as `noRoom`; a
command while an answer waits is not taken. -/
theorem run_binds :
    (engine.run st1 [.userStep (some (.bind none 0)), .userStep (some (.bind none 5353)),
      .drainAnswer, .userStep (some (.bind none 5353)), .drainAnswer]).1 =
    [.stepped true, .stepped false,
     .answer (some (.bound none 0 (.ok ⟨none, 49152⟩))),
     .stepped true, .answer (some (.bound none 5353 (.error .noRoom)))] := by
  decide +kernel

/-- Closing (RFC 768 User Interface): after unbinding, what the binding held
is gone, and a datagram to its port is answered with Port Unreachable. -/
theorem run_unbind :
    (engine.run st1 [.ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp,
      .userStep (some (.unbind k)), .drainUser k,
      .ipStep (some (.datagram (reply 1234 [0x4A, 0x37]))), .drainIp]).1 =
    [.stepped true, .ip (some .release), .stepped true, .delivery k none, .stepped true,
     .ip (some (.portUnreachable (reply 1234 [0x4A, 0x37])))] := by
  decide +kernel

/-- The IP service interface (RFC 1122 4.1.4): GET_SRCADDR, GET_MAXSIZES in
UDP payload octets, and ADVISE_DELIVPROB passed to IP. -/
theorem run_ip_services :
    (engine.run st0 [.userStep (some (.sourceAddress there 0)), .drainAnswer,
      .userStep (some (.maxSizes here there 0)), .drainAnswer,
      .userStep (some (.advise ⟨true, here, there, 0⟩)), .drainAnswer, .drainIp]).1 =
    [.stepped true, .answer (some (.source there 0 (some here))),
     .stepped true, .answer (some (.maxSizes here there 0 1492 1492)),
     .stepped true, .answer (some (.advised ⟨true, here, there, 0⟩)),
     .ip (some (.advise ⟨true, here, there, 0⟩))] := by
  decide +kernel

/-! ### The codec on the worked datagram -/

deriving instance DecidableEq for Udp.IpAddrs
deriving instance DecidableEq for Udp.Delivered
deriving instance DecidableEq for Udp.Outcome

def wSrc : Udp.Bytes := [192, 0, 2, 1]
def wDst : Udp.Bytes := [198, 51, 100, 2]
def wAddrs : Udp.IpAddrs := .v4 wSrc wDst rfl rfl
def wDatagram : Udp.Datagram := { srcPort := 1234, dstPort := 53, data := [97, 98, 99] }
def wBytes : Udp.Bytes := [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A, 0x37, 97, 98, 99]

/-- Sending: with checksums on, the RFC 768 checksum 0x4A37; with them
turned off over IPv4, a zero field (RFC 1122 4.1.3.4). -/
theorem codec_sends :
    codec.send { addrs := wAddrs } wDatagram = some wBytes ∧
    codec.send { addrs := wAddrs, checksumOff := true } wDatagram =
      some [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0, 0, 97, 98, 99] := by
  decide +kernel

/-- Receiving: the worked datagram is accepted with its meaning; one changed
data octet is a checksum mismatch; a datagram cut short is refused. -/
theorem codec_receives :
    codec.receive { addrs := wAddrs, sourceInvalid := false } wBytes =
      .accept (Udp.Delivered.mk (some 1234) 53 [97, 98, 99] wAddrs true wDst) ∧
    codec.receive { addrs := wAddrs, sourceInvalid := false }
      [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A, 0x37, 97, 98, 100] =
      .reject .checksumMismatch false false ∧
    codec.receive { addrs := wAddrs, sourceInvalid := false } (wBytes.take 10) =
      .reject .lengthExceedsPayload false false := by
  decide +kernel

/-- The logging SHOULDs: an IPv6 zero checksum is discarded and logged, apart
from the standard log (RFC 8200 8.1; RFC 6936 section 4 items 8 and 9). -/
theorem codec_logs_ipv6_zero :
    codec.receive
      { addrs := .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl,
        sourceInvalid := false }
      [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0, 0, 97, 98, 99] =
      .reject .zeroChecksumIPv6 false true := by
  decide +kernel

theorem codec_header :
    codec.decodeHeader wBytes = .ok ⟨1234, 53, 11, 0x4A37⟩ ∧
    codec.encodeHeader ⟨1234, 53, 11, 0x4A37⟩ = some (wBytes.take 8) := by
  decide +kernel

#print axioms udp_satisfiable
#print axioms codec_obligations
#print axioms engine_obligations
#print axioms engine_sends_encode
#print axioms engine_delivers_accepted
#print axioms engine_send_progress
#print axioms engine_verdict_progress
#print axioms engine_delivery_progress
#print axioms run_bind_send
#print axioms run_receive
#print axioms run_receive_drops
#print axioms run_bad_checksum
#print axioms run_port_unreachable
#print axioms run_verdict_waits
#print axioms run_binds
#print axioms run_unbind
#print axioms run_ip_services
#print axioms codec_sends
#print axioms codec_receives
#print axioms codec_logs_ipv6_zero
#print axioms codec_header

end UdpSatisfiable
