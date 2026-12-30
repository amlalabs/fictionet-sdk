import TcpProtoSpec.Endpoint
import TcpProtoSpec.Satisfiable

/-!
# Zero-window probing: the do-nothing sender, and a sender that probes

RFC 9293 §3.8.6 (MUST-35): "If the window shrinks to zero, the TCP
implementation MUST probe it in the standard way". §3.8.6.1: "The sending TCP
peer must regularly transmit at least one octet of new data (if available),
or retransmit to the receiving TCP peer even if the send window is zero".

`silentRun` is an endpoint whose peer opened the connection with a zero
window; the application then writes five octets, and the endpoint sends
nothing, ever. Before `ZeroWindowProbed` it met every rule over endless runs
(`silentRun_noIndefiniteBuffering`: MUST-60 lets sending stay held while the
window is zero). `ZeroWindowProbed` rejects it (`silentRun_not_probed`).
`probeRun` sends an empty probe at SND.UNA - 1 every second
(`emptyProbeAt`, `isWindowProbe`) and meets it (`probeRun_probed`).
-/

namespace TcpProtoSpec.ZeroWindow

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable

/-- The peer's <SYN,ACK>, announcing a zero window. -/
def zeroSynAck : Rx := rx 10 (wire rp lp 5000 1001 18 0 mss1460 []) [.mss 1460] 5001

/-- The ACK that completes the open. -/
def openAck : Tx := tx 11 (wire lp rp 1001 5001 16 65535 [] []) []

/-- A one-octet probe at SND.UNA, sent at time `t`. -/
def probeAt (t : Nat) : Tx := tx t (wire lp rp 1001 5001 24 65535 [] [104]) []

/-- The probe of the closed window: an empty segment at SND.UNA - 1, sent at
time `t`. -/
def emptyProbeAt (t : Nat) : Tx := tx t (wire lp rp 1000 5001 16 65535 [] []) []

def sendMore : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none,
    localAddress := .v4 0x0a000001#32 }

def recvMore : RecvMore := { localAddress := .v4 0x0a000001#32, ipOptions := [], diffserv := 0 }

/-- The log of the open, the same for both runs. -/
def opened : List Event := [.sent openSyn, .received zeroSynAck, .sent openAck]

/-- Open, then SEND of five octets at 20 ms, then nothing but the
retransmission timer, every second. -/
def silentRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received zeroSynAck recvMore
  | 2 => .sent openAck sendMore
  | 3 => .user 20 (.send [104, 101, 108, 108, 111] false false)
  | n + 4 => .timerExpired (1000 * (n + 4))

/-- Open, SEND of five octets, then an empty probe every second. -/
def probeRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received zeroSynAck recvMore
  | 2 => .sent openAck sendMore
  | 3 => .user 20 (.send [104, 101, 108, 108, 111] false false)
  | n + 4 => .sent (emptyProbeAt (1000 * (n + 4))) sendMore

/-! ## The open is a correct log -/

theorem ev1 : EventOk exNet exWireConfig agreed ([.sent openSyn], .received zeroSynAck) := by
  event_rules []

theorem ev2 : EventOk exNet exWireConfig agreed ([.sent openSyn, .received zeroSynAck], .sent openAck) := by
  have h1 : openAck.loc.held = fun _ => false := rfl
  have h2 : openAck.seg.sackValues = [] := rfl
  have h3 : openAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed [.sent openSyn, .received zeroSynAck] = [.ackData] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev3 : EventOk exNet exWireConfig agreed (opened, .sent (emptyProbeAt 4000)) := by
  have h1 : (emptyProbeAt 4000).loc.held = fun _ => false := rfl
  have h2 : (emptyProbeAt 4000).seg.sackValues = [] := rfl
  have h3 : (emptyProbeAt 4000).seg.tsValues = [] := rfl
  have h4 : owedReplies agreed opened = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

/-- The open and the first probe form a correct log: the probe is the empty
segment at SND.UNA - 1 (`keepAliveForm`) that `DataWindowOk` lets into a zero
window. -/
theorem probed_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed
      (opened ++ [.sent (emptyProbeAt 4000)]) := by
  have hpre : withPrefix (opened ++ [.sent (emptyProbeAt 4000)]) =
      [([], .sent openSyn), ([.sent openSyn], .received zeroSynAck),
       ([.sent openSyn, .received zeroSynAck], .sent openAck), (opened, .sent (emptyProbeAt 4000))] := rfl
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, ev3⟩

/-! ## The runs, prefix by prefix -/

theorem silent_pre (d : Nat) :
    (List.range (4 + d)).map silentRun =
      (List.range 4).map silentRun ++ (List.range d).map (fun j => .timerExpired (1000 * (j + 4))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, List.range_succ (n := 4 + d), List.map_append, ih,
      List.range_succ (n := d), List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [show 4 + d = d + 4 by omega]
    rfl

theorem probe_pre (d : Nat) :
    (List.range (4 + d)).map probeRun =
      (List.range 4).map probeRun ++ (List.range d).map (fun j => .sent (emptyProbeAt (1000 * (j + 4))) sendMore) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, List.range_succ (n := 4 + d), List.map_append, ih,
      List.range_succ (n := d), List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [show 4 + d = d + 4 by omega]
    rfl

theorem proj_silent (d : Nat) : proj ((List.range (4 + d)).map silentRun) = opened := by
  rw [silent_pre]
  simp only [proj, List.filterMap_append, List.filterMap_map]
  have h : List.filterMap (Entry.event? ∘ fun j => (Entry.timerExpired (1000 * (j + 4)) : Entry Unit))
      (List.range d) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h, List.append_nil]
  rfl

theorem sndState_append (a : Agreed) (l : List Event) (e : Event) :
    sndState a (l ++ [e]) = sndStep a (sndState a l) (l, e) := by
  simp [sndState, withPrefix, withPrefixAux_append]

/-- SND.UNA at 1001 with nothing outstanding: the open just completed. -/
def openedSnd : SndState := sndState agreed opened

theorem openedSnd_step (p : List Event) (t : Nat) :
    sndStep agreed openedSnd (p, .sent (emptyProbeAt t)) = openedSnd := by
  have hk : keepAliveForm openedSnd (emptyProbeAt t).seg = true :=
    (by decide +kernel : keepAliveForm openedSnd (emptyProbeAt 0).seg = true)
  simp only [sndStep, hk, Bool.or_true, ↓reduceIte]

theorem sndState_probes (d : Nat) :
    sndState agreed (opened ++ (List.range d).map (fun j => .sent (emptyProbeAt (1000 * (j + 4))))) =
      openedSnd := by
  induction d with
  | zero => rw [List.range_zero, List.map_nil, List.append_nil]; rfl
  | succ d ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc, List.map_cons, List.map_nil,
      sndState_append, ih, openedSnd_step]

theorem proj_probe (d : Nat) :
    proj ((List.range (4 + d)).map probeRun) =
      opened ++ (List.range d).map (fun j => .sent (emptyProbeAt (1000 * (j + 4)))) := by
  rw [probe_pre]
  simp only [proj, List.filterMap_append, List.filterMap_map]
  congr 1
  rw [show (Entry.event? ∘ fun j => (Entry.sent (emptyProbeAt (1000 * (j + 4))) sendMore : Entry Unit)) =
      (some ∘ fun j => Event.sent (emptyProbeAt (1000 * (j + 4)))) from rfl, List.filterMap_eq_map]

theorem probeRun_succ (d : Nat) :
    (List.range (4 + (d + 1))).map probeRun =
      (List.range (4 + d)).map probeRun ++ [.sent (emptyProbeAt (1000 * (d + 4))) sendMore] := by
  rw [show 4 + (d + 1) = (4 + d) + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  rw [show 4 + d = d + 4 by omega]
  rfl

/-- The probes take no octet of the stream: five octets stay queued. -/
theorem queued_probe (d : Nat) : queued agreed ((List.range (4 + d)).map probeRun) = 5 := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have kept : newOctets agreed (proj ((List.range (4 + d)).map probeRun))
        (emptyProbeAt (1000 * (d + 4))).seg = 0 := by
      unfold newOctets streamSend
      rw [proj_probe, sndState_probes]
      have hk : keepAliveForm openedSnd (emptyProbeAt (1000 * (d + 4))).seg = true :=
        (by decide +kernel : keepAliveForm openedSnd (emptyProbeAt 0).seg = true)
      simp only [hk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [probeRun_succ]
    unfold queued at ih ⊢
    unfold written sendStream sentNew at *
    rw [prefixes_append_singleton]
    simpa [List.filterMap_append, kept] using ih

/-- Every probe of `probeRun` is the probe of the closed window. -/
theorem probe_isWindowProbe (d : Nat) :
    isWindowProbe agreed ((List.range (4 + d)).map probeRun)
      (emptyProbeAt (1000 * (d + 4))).seg = true := by
  simp only [isWindowProbe, windowWaits, zeroWindowRegime, adoptedZero, effectiveWindow,
    earliestOutstanding, proj_probe, sndState_probes, queued_probe]
  rw [show decide (0 < 5) = true from rfl, Bool.true_or,
    show (emptyProbeAt (1000 * (d + 4))).seg = (emptyProbeAt 0).seg from rfl]
  decide +kernel

/-! ## The do-nothing sender -/

theorem silent_time (t : Nat) : ∃ n, t ≤ (silentRun n).time :=
  ⟨t + 4, by simp only [silentRun, Entry.time]; omega⟩

theorem opened_window : peerAckWindow agreed opened = some (1001, 0) := by decide +kernel

/-- **Finding.** Before `ZeroWindowProbed`, the sender that never probes met
the rule over endless runs: MUST-60 holds, since from the open on sending is
held by the zero window (`sendHeld`), which MAY last indefinitely (MAY-8). -/
theorem silentRun_noIndefiniteBuffering (cfg : EndpointConfig) :
    NoIndefiniteBuffering cfg exNet agreed silentRun := by
  intro _ _ n _
  right; right
  refine ⟨n + 4, by omega, fun j hj => ?_⟩
  left
  obtain ⟨d, rfl⟩ : ∃ d, j = 4 + d := ⟨j - 4, by omega⟩
  rw [proj_silent]
  exact ⟨1001, opened_window⟩

/-- **Do nothing on a zero window.** `ZeroWindowProbed` rejects the sender
that never probes: at the SEND, the window is zero with five octets queued,
and no later entry sends, ends the connection or sees the window open. -/
theorem silentRun_not_probed : ¬ZeroWindowProbed agreed silentRun := by
  intro h
  have hq : 0 < queued agreed ((List.range 4).map silentRun) := by decide +kernel
  have hw : ∃ b, peerAckWindow agreed (proj ((List.range 4).map silentRun)) = some (b, 0) :=
    ⟨1001, by rw [show (4 : Nat) = 4 + 0 from rfl, proj_silent]; exact opened_window⟩
  rcases h silent_time 4 hw (.inl hq) with ⟨k, x, m, hk, hr, _⟩ | ⟨k, hk, he⟩ | ⟨k, b, w, hk, hw', hpos⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
    simp [silentRun] at hr
  · obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
    rw [proj_silent] at he
    exact absurd he (by decide +kernel)
  · obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
    rw [proj_silent, opened_window] at hw'
    cases hw'
    omega

/-! ## The sender that probes -/

/-- The premise holds in `probeRun`: at the SEND the window is zero with five
octets queued. -/
theorem probeRun_premise :
    (∃ b, peerAckWindow agreed (proj ((List.range 4).map probeRun)) = some (b, 0)) ∧
    0 < queued agreed ((List.range 4).map probeRun) :=
  ⟨⟨1001, by decide +kernel⟩, by decide +kernel⟩

/-- `probeRun` meets `ZeroWindowProbed`: from every point a probe follows. -/
theorem probeRun_probed : ZeroWindowProbed agreed probeRun := by
  intro _ n _ _
  left
  obtain ⟨d, hd⟩ : ∃ d, max n 4 = 4 + d := ⟨max n 4 - 4, by omega⟩
  refine ⟨4 + d, emptyProbeAt (1000 * (d + 4)), sendMore, by omega, ?_, Or.inr (probe_isWindowProbe d)⟩
  rw [show 4 + d = d + 4 by omega]
  rfl

/-! ## MUST-60: the do-nothing sender with an open window -/

/-- Open with the peer's 65535-octet window, SEND of five octets at 20 ms,
then nothing but the retransmission timer: the five octets stay queued for
ever. -/
def bufferRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received peerSynAck recvMore
  | 2 => .sent openAck sendMore
  | 3 => .user 20 (.send [104, 101, 108, 108, 111] false false)
  | n + 4 => .timerExpired (1000 * (n + 4))

theorem buffer_pre (d : Nat) :
    (List.range (4 + d)).map bufferRun =
      (List.range 4).map bufferRun ++ (List.range d).map (fun j => .timerExpired (1000 * (j + 4))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, List.range_succ (n := 4 + d), List.map_append, ih,
      List.range_succ (n := d), List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [show 4 + d = d + 4 by omega]
    rfl

theorem proj_buffer (d : Nat) :
    proj ((List.range (4 + d)).map bufferRun) = [.sent openSyn, .received peerSynAck, .sent openAck] := by
  rw [buffer_pre]
  simp only [proj, List.filterMap_append, List.filterMap_map]
  have h : List.filterMap (Entry.event? ∘ fun j => (Entry.timerExpired (1000 * (j + 4)) : Entry Unit))
      (List.range d) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h, List.append_nil]
  rfl

/-- **Do nothing with queued data.** MUST-60 (RFC 9293 §3.9.1.2: "the
sending TCP peer: (1) MUST NOT buffer data indefinitely") rejects the sender
that never sends the five octets the application wrote, while the peer's
window is open and the effective send MSS has room. -/
theorem bufferRun_violates (cfg : EndpointConfig) (hpush : cfg.pushFlags = false) :
    ¬NoIndefiniteBuffering cfg exNet agreed bufferRun := by
  intro h
  have htime : ∀ t, ∃ n, t ≤ (bufferRun n).time :=
    fun t => ⟨t + 4, by simp only [bufferRun, Entry.time]; omega⟩
  have hq : 0 < queued agreed ((List.range 4).map bufferRun) := by decide +kernel
  rcases h hpush htime 4 hq with ⟨k, x, m, hk, hr, _⟩ | ⟨k, hk, he⟩ | ⟨k, hk, hheld⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
    simp [bufferRun] at hr
  · obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
    rw [proj_buffer] at he
    exact absurd he (by decide +kernel)
  · have := hheld (k + 4) (by omega)
    obtain ⟨d, hd⟩ : ∃ d, k + 4 = 4 + d := ⟨k, by omega⟩
    rw [hd, proj_buffer] at this
    rcases this with ⟨b, hb⟩ | hmss
    · have hw : peerAckWindow agreed [.sent openSyn, .received peerSynAck, .sent openAck] =
          some (1001, 65535) := by decide +kernel
      rw [hw] at hb
      cases hb
    · have := hmss 1500 20 0
      exact absurd this (by decide +kernel)

end TcpProtoSpec.ZeroWindow
