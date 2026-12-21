import RfcFormTcp
import RfcFormTcp.Theorems
import TcpProtoSpec.Cookie
import TcpProtoSpec.Handshake

/-!
# A cookie open: the connection's state through the three segments

The protocol log of a record that opens from a SYN cookie is the rebuilt
<SYN> `r`, the rebuilt <SYN,ACK> `s` and the <ACK> `y` (RFC 4987 §3.6). The
state functions read it as RFC 9293 §3.10.7.2 and §3.10.7.3 do an ordinary
passive open:

* after `r`: no ISS yet, the peer's <SYN> taken (`sndState_r`, `peerSyn_*`);
* after `s`: ISS = SND.UNA = SEG.SEQ of `s`, SND.NXT one past it,
  SYN-RECEIVED (`phase_rs`);
* after `y`: our SYN acknowledged, ESTABLISHED (`phase_rsy`).

`Shape` names what the lemmas read from the three segments; `shape_of`
gives it for the cookie's rebuilt segments.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

/-! ## The rebuilt segments' fields -/

theorem rebuiltSyn_flags (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).header.flags = Cookie.synOnly := rfl
theorem rebuiltSyn_seq (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).header.seq = isn := rfl
theorem rebuiltSyn_data (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).data = [] := rfl
theorem rebuiltSyn_options (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).options = [.mss (UInt16.ofNat mss)] := rfl
theorem rebuiltSyn_srcPort (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).header.srcPort = x.header.srcPort := rfl
theorem rebuiltSyn_dstPort (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).header.dstPort = x.header.dstPort := rfl

theorem rebuiltSynAck_flags (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.flags = Cookie.synAckOnly := rfl
theorem rebuiltSynAck_seq (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.seq = x.header.ack - 1 := rfl
theorem rebuiltSynAck_ack (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.ack = isn + 1 := rfl
theorem rebuiltSynAck_data (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).data = [] := rfl
theorem rebuiltSynAck_options (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).options = [.mss (UInt16.ofNat mss)] := rfl
theorem rebuiltSynAck_srcPort (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.srcPort = x.header.dstPort := rfl
theorem rebuiltSynAck_dstPort (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.dstPort = x.header.srcPort := rfl
theorem rebuiltSynAck_window (net : Network) (x : Segment) {isn : UInt32} (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.window = 0 := rfl

/-- A confirming <ACK> has ACK set and neither SYN nor RST. -/
theorem confirms_flags {tag : Cookie.Tag} {net : Network} {t : Nat} {x : Segment}
    {mss : Nat × UInt32}
    (h : Cookie.confirms tag net t x = some mss) :
    x.header.flags.ack = true ∧ x.header.flags.syn = false ∧ x.header.flags.rst = false := by
  unfold Cookie.confirms at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    exact ⟨h1, by simpa using h2, by simpa using h3⟩
  · cases h

/-! ## The three segments -/

/-- What the state lemmas read from the rebuilt <SYN> `r`, the rebuilt
<SYN,ACK> `s` and the <ACK> `y`: the control bits, no text on the
handshake segments, both <SYN>s taken, and the <SYN,ACK>'s sequence number
one below the <ACK>'s acknowledgment number. -/
structure Shape (r : Rx) (s : Tx) (y : Rx) : Prop where
  r_flags : r.seg.header.flags = Cookie.synOnly
  r_data : r.seg.data = []
  r_taken : r.d.action = .process
  r_ts : r.seg.tsValues = []
  s_flags : s.seg.header.flags = Cookie.synAckOnly
  s_data : s.seg.data = []
  s_seq : s.seg.header.seq = y.seg.header.ack - 1
  s_ts : s.seg.tsValues = []
  y_ack : y.seg.header.flags.ack = true
  y_syn : y.seg.header.flags.syn = false
  y_rst : y.seg.header.flags.rst = false

theorem shape_of {tag : Cookie.Tag} {net : Network} {r : Rx} {s : Tx} {y : Rx}
    {peerMss localMss : Nat} {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synTaken : r.d.action = .process) : Shape r s y := by
  obtain ⟨hack, hsyn, hrst⟩ := confirms_flags confirms
  exact
    { r_flags := by rw [synSeg]; rfl
      r_data := by rw [synSeg]; rfl
      r_taken := synTaken
      r_ts := by rw [synSeg]; rfl
      s_flags := by rw [synAckSeg]; rfl
      s_data := by rw [synAckSeg]; rfl
      s_seq := by rw [synAckSeg]; rfl
      s_ts := by rw [synAckSeg]; rfl
      y_ack := hack
      y_syn := hsyn
      y_rst := hrst }

/-! ## The send variables -/

theorem withPrefixAux_snoc' (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x rest ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

theorem withPrefix_snoc' (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  unfold withPrefix
  simpa using withPrefixAux_snoc' [] xs e

theorem sndState_snoc' (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState
  rw [withPrefix_snoc', List.foldl_append]
  rfl

theorem withPrefix_r (r : Rx) : withPrefix [.received r] = [([], .received r)] := rfl
theorem withPrefix_rs (r : Rx) (s : Tx) :
    withPrefix [.received r, .sent s] = [([], .received r), ([.received r], .sent s)] := rfl
theorem withPrefix_rsy (r : Rx) (s : Tx) (y : Rx) :
    withPrefix [.received r, .sent s, .received y] =
      [([], .received r), ([.received r], .sent s), ([.received r, .sent s], .received y)] := rfl

variable {r : Rx} {s : Tx} {y : Rx}

/-- The <SYN> fixes nothing on the send side: no ISS before this side's SYN. -/
theorem sndState_r (a : Agreed) (r : Rx) : sndState a [.received r] = SndState.init := by
  show sndStep a SndState.init ([], .received r) = SndState.init
  unfold sndStep
  simp [SndState.init]

theorem sndState_rs (a : Agreed) (sh : Shape r s y) :
    (sndState a [.received r, .sent s]).iss = some s.seg.header.seq ∧
    (sndState a [.received r, .sent s]).una = s.seg.header.seq ∧
    (sndState a [.received r, .sent s]).nxt = s.seg.header.seq + 1 ∧
    (sndState a [.received r, .sent s]).synAcked = false := by
  rw [show [Event.received r, .sent s] = [.received r] ++ [.sent s] from rfl, sndState_snoc', sndState_r]
  have hseg : s.seg.segLen = 1 := by
    simp [Segment.segLen, sh.s_data, sh.s_flags, Cookie.synAckOnly]
  unfold sndStep
  simp [SndState.init, keepAliveForm, sh.s_flags, Cookie.synAckOnly, Segment.isSyn, hseg]

theorem lt32_pred (k : UInt32) : lt32 (k - 1) k = true := by
  rw [Handshake.lt32_iff]
  have h : (k - (k - 1)).toNat = 1 := by
    have hk := k.toNat_lt
    simp only [UInt32.toNat_sub, UInt32.toNat_one] at *
    omega
  rw [h]
  decide

theorem le32_self' (k : UInt32) : le32 k k = true := by
  simp [le32]

/-- The <ACK> acknowledges our SYN: SND.UNA moves to SND.NXT. -/
theorem sndState_rsy (a : Agreed) (sh : Shape r s y) (taken : y.d.action = .process) :
    (sndState a [.received r, .sent s, .received y]).iss = some s.seg.header.seq ∧
    (sndState a [.received r, .sent s, .received y]).synAcked = true := by
  rw [show [Event.received r, .sent s, .received y] = [.received r, .sent s] ++ [.received y] from rfl,
    sndState_snoc']
  obtain ⟨hiss, huna, hnxt, hsa⟩ := sndState_rs a sh
  have hk : s.seg.header.seq + 1 = y.seg.header.ack := by rw [sh.s_seq]; simp
  unfold sndStep
  simp only [taken, sh.y_ack, hiss, beq_self_eq_true, Bool.true_and, Option.isSome_some,
    ↓reduceIte]
  rw [huna, hnxt, hsa, hk, sh.s_seq, lt32_pred, le32_self']
  simp

/-! ## The peer's <SYN>, our SYN, our FIN -/

theorem peerSyn_nil : peerSyn ([] : List Event) = none := rfl

theorem peerSyn_r (sh : Shape r s y) : peerSyn [.received r] = some r := by
  simp [peerSyn, rxs, Event.rx?, Segment.isSyn, sh.r_flags, Cookie.synOnly, sh.r_taken]

theorem peerSyn_rs (sh : Shape r s y) : peerSyn [.received r, .sent s] = some r := by
  simp [peerSyn, rxs, Event.rx?, Segment.isSyn, sh.r_flags, Cookie.synOnly, sh.r_taken]

theorem peerSyn_rsy (sh : Shape r s y) : peerSyn [.received r, .sent s, .received y] = some r := by
  simp [peerSyn, rxs, Event.rx?, Segment.isSyn, sh.r_flags, Cookie.synOnly, sh.r_taken]

theorem ourFinSeq_rs (sh : Shape r s y) : ourFinSeq [.received r, .sent s] = none := by
  simp [ourFinSeq, txs, Event.tx?, sh.s_flags, Cookie.synAckOnly]

theorem ourFinSeq_rsy (sh : Shape r s y) : ourFinSeq [.received r, .sent s, .received y] = none := by
  simp [ourFinSeq, txs, Event.tx?, sh.s_flags, Cookie.synAckOnly]

/-! ## The states -/

theorem established_r (a : Agreed) (r : Rx) : established a [.received r] = false := by
  simp [established, sndState_r, SndState.init]

theorem established_rs (a : Agreed) (sh : Shape r s y) : established a [.received r, .sent s] = false := by
  simp [established, (sndState_rs a sh).2.2.2]

theorem established_rsy (a : Agreed) (sh : Shape r s y) (taken : y.d.action = .process) :
    established a [.received r, .sent s, .received y] = true := by
  simp [established, peerSyn_rsy sh, (sndState_rsy a sh taken).2]

theorem phase_r (a : Agreed) (sh : Shape r s y) : phase a [.received r] = .synReceived := by
  have hf : ourFinSeq [Event.received r] = none := by simp [ourFinSeq, txs, Event.tx?]
  simp [phase, established_r, peerSyn_r sh, hf]

/-- SYN-RECEIVED after the rebuilt <SYN,ACK>. -/
theorem phase_rs (a : Agreed) (sh : Shape r s y) : phase a [.received r, .sent s] = .synReceived := by
  simp [phase, established_rs a sh, peerSyn_rs sh, ourFinSeq_rs sh]

/-- ESTABLISHED (synchronized) after the <ACK>. -/
theorem phase_rsy (a : Agreed) (sh : Shape r s y) (taken : y.d.action = .process) :
    phase a [.received r, .sent s, .received y] = .synchronized := by
  simp [phase, established_rsy a sh taken]

end TcpLayerCookieTrace
