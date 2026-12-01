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
`probeRun` sends a one-octet probe every second and meets it
(`probeRun_probed`).
-/

namespace TcpProtoSpec.ZeroWindow

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable

/-- The peer's <SYN,ACK>, announcing a zero window. -/
def zeroSynAck : Rx := rx 10 (wire rp lp 5000 1001 18 0 mss1460 []) [.mss 1460] 5001

/-- The ACK that completes the open. -/
def openAck : Tx := tx 11 (wire lp rp 1001 5001 16 65535 [] []) []

/-- A one-octet probe at SND.UNA, sent at time `t`. -/
def probeAt (t : Nat) : Tx := tx t (wire lp rp 1001 5001 24 65535 [] [104]) []

def sendMore : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none,
    localAddress := .v4 0x0a000001#32 }

def recvMore : RecvMore := { localAddress := .v4 0x0a000001#32, ipOptions := [] }

/-- The log of the open, the same for both runs. -/
def opened : List Event := [.sent openSyn, .received zeroSynAck, .sent openAck]

/-- A lone octet first sent as a persist probe is exempt from a loss cut.
The same octet first sent in an open window still counts as outstanding data
when the window later closes. -/
theorem probe_expiry_distinguishes_the_original_send :
    let segment := (probeAt 4000)
    let openSynAck := rx 10 (wire rp lp 5000 1001 18 65535 mss1460 []) [.mss 1460] 5001
    let closes := rx 4001 (wire rp lp 5001 1001 16 0 [] []) [] 5001
    let shrunk := [.sent openSyn, .received openSynAck, .sent openAck, .sent segment, .received closes]
    onlyZeroWindowProbeOutstanding agreed (opened ++ [.sent segment]) = true ∧
    (peerAckWindow agreed shrunk).map Prod.snd = some 0 ∧ flightSize agreed shrunk = 1 ∧
    onlyZeroWindowProbeOutstanding agreed shrunk = false := by
  decide +kernel

/-- Open, then SEND of five octets at 20 ms, then nothing but the
retransmission timer, every second. -/
def silentRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received zeroSynAck recvMore
  | 2 => .sent openAck sendMore
  | 3 => .user 20 (.send [104, 101, 108, 108, 111] false false)
  | n + 4 => .timerExpired (1000 * (n + 4))

/-- Open, SEND of five octets, then a one-octet probe every second. -/
def probeRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received zeroSynAck recvMore
  | 2 => .sent openAck sendMore
  | 3 => .user 20 (.send [104, 101, 108, 108, 111] false false)
  | n + 4 => .sent (probeAt (1000 * (n + 4))) sendMore

/-! ## The open is a correct log -/

theorem ev1 : EventOk exNet exWireConfig agreed ([.sent openSyn], .received zeroSynAck) := by
  event_rules []

theorem ev2 : EventOk exNet exWireConfig agreed ([.sent openSyn, .received zeroSynAck], .sent openAck) := by
  have h1 : openAck.loc.held = fun _ => false := rfl
  have h2 : openAck.seg.sackValues = [] := rfl
  have h3 : openAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed [.sent openSyn, .received zeroSynAck] = [.ackData] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev3 : EventOk exNet exWireConfig agreed (opened, .sent (probeAt 4000)) := by
  have h1 : (probeAt 4000).loc.held = fun _ => false := rfl
  have h2 : (probeAt 4000).seg.sackValues = [] := rfl
  have h3 : (probeAt 4000).seg.tsValues = [] := rfl
  have h4 : owedReplies agreed opened = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

/-- The open and the first probe form a correct log: the probe is the one
octet at SND.UNA that `DataWindowOk` allows into a zero window. -/
theorem probed_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed
      (opened ++ [.sent (probeAt 4000)]) := by
  have hpre : withPrefix (opened ++ [.sent (probeAt 4000)]) =
      [([], .sent openSyn), ([.sent openSyn], .received zeroSynAck),
       ([.sent openSyn, .received zeroSynAck], .sent openAck), (opened, .sent (probeAt 4000))] := rfl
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
      (List.range 4).map probeRun ++ (List.range d).map (fun j => .sent (probeAt (1000 * (j + 4))) sendMore) := by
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

theorem withPrefixAux_append (acc l : List Event) (e : Event) :
    withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

theorem sndState_append (a : Agreed) (l : List Event) (e : Event) :
    sndState a (l ++ [e]) = sndStep a (sndState a l) (l, e) := by
  simp [sndState, withPrefix, withPrefixAux_append]

/-- SND.UNA at 1001 with nothing outstanding: the open just completed. -/
def openedSnd : SndState := sndState agreed opened

/-- After the first probe: SND.NXT 1002, the octet outstanding. -/
def probedSnd : SndState := sndState agreed (opened ++ [.sent (probeAt 0)])

theorem probedSnd_step (p : List Event) (t : Nat) :
    sndStep agreed probedSnd (p, .sent (probeAt t)) = probedSnd := by
  have hk : keepAliveForm probedSnd (probeAt t).seg = false :=
    (by decide +kernel : keepAliveForm probedSnd (probeAt 0).seg = false)
  have hiss : probedSnd.iss = some 1000 := by decide +kernel
  have hnxt : lt32 probedSnd.nxt ((probeAt t).seg.header.seq + UInt32.ofNat (probeAt t).seg.segLen) = false :=
    (by decide +kernel :
      lt32 probedSnd.nxt ((probeAt 0).seg.header.seq + UInt32.ofNat (probeAt 0).seg.segLen) = false)
  simp only [sndStep, hk, hiss, hnxt]
  rfl

theorem sndState_probes (d : Nat) :
    sndState agreed (opened ++ (List.range (d + 1)).map (fun j => .sent (probeAt (1000 * (j + 4))))) =
      probedSnd := by
  induction d with
  | zero =>
    show sndState agreed (opened ++ [.sent (probeAt 4000)]) = probedSnd
    decide +kernel
  | succ d ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc, List.map_cons, List.map_nil,
      sndState_append, ih, probedSnd_step]

theorem proj_probe (d : Nat) :
    proj ((List.range (4 + d)).map probeRun) =
      opened ++ (List.range d).map (fun j => .sent (probeAt (1000 * (j + 4)))) := by
  rw [probe_pre]
  simp only [proj, List.filterMap_append, List.filterMap_map]
  congr 1
  rw [show (Entry.event? ∘ fun j => (Entry.sent (probeAt (1000 * (j + 4))) sendMore : Entry Unit)) =
      (some ∘ fun j => Event.sent (probeAt (1000 * (j + 4)))) from rfl, List.filterMap_eq_map]

/-- Every probe of `probeRun` is a transmission of the stream: never a
keep-alive (at SND.NXT-1 with nothing outstanding), never an <RST>. -/
theorem probe_streamSend (d : Nat) :
    streamSend agreed (proj ((List.range (4 + d)).map probeRun)) (probeAt (1000 * (d + 4))).seg = true := by
  rw [proj_probe]
  cases d with
  | zero => decide +kernel
  | succ d =>
    unfold streamSend
    rw [sndState_probes]
    exact (by decide +kernel :
      (!(probeAt 0).seg.header.flags.rst && !keepAliveForm probedSnd (probeAt 0).seg) = true)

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
  refine ⟨4 + d, probeAt (1000 * (d + 4)), sendMore, by omega, ?_, probe_streamSend d,
    (by decide +kernel : (probeAt 0).seg.data ≠ [])⟩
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
