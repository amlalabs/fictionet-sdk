module

public import RttSpec.Contract

@[expose] public section

/-! A plain Lean engine that meets every field of `Conforms` at once.

It imports no translation. Each operation is the spec's own finite definition,
unchanged, and selection is the reference's lawful filter. The runs below show
that no obligation holds vacuously: the engine accepts the recommended
settings, measures RTT, backs off, restores the SYN fallback, forgets an
estimate, selects real samples, retransmits only at the RTO, arms timers, and
takes QUIC samples, PTOs and ACK delays. -/

namespace RttSpec.Satisfiable

def tcp : TcpImplementation where
  check cfg := (Tcp.Config.check cfg).map Subtype.val
  initial := FiniteTcp.initial
  observe := FiniteTcp.observe
  select := Tcp.select
  expire := FiniteTcp.expire
  beginData := FiniteTcp.beginData
  clear := FiniteTcp.clear
  mayRetransmit := Tcp.mayRetransmit
  timer := FiniteTcp.timer

def quic : QuicImplementation where
  check cfg := (Quic.Config.check cfg).map Subtype.val
  initial cfg := Quic.initial cfg.val
  receive := Quic.receive
  refreshMinimum := Quic.refreshMinimum
  pto cfg := Quic.ptoWithin cfg.val
  expire := Quic.expireWithin
  discardKeys := Quic.discardKeys
  arm cfg := Quic.armWithin cfg.val
  ackDelayMillis := decodeAckDelay

/-- Every obligation of the RTT contract holds for every input it quantifies over. -/
theorem conforms : Conforms tcp quic where
  tcpCheck _ _ := rfl
  tcpInitial _ _ := rfl
  tcpObserve _ _ _ _ _ _ := rfl
  tcpSelect available _ _ := Tcp.select_lawful available
  tcpExpire _ _ _ _ _ := rfl
  tcpBeginData _ _ := rfl
  tcpClear _ _ _ := rfl
  tcpRetransmit _ _ _ _ _ _ := rfl
  tcpTimer _ _ _ _ _ _ _ _ _ := rfl
  quicCheck _ _ _ := rfl
  quicInitial _ _ _ := rfl
  quicReceive _ _ _ _ _ := rfl
  quicRefresh _ _ _ _ := rfl
  quicPto _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  quicExpire _ _ := rfl
  quicDiscard _ _ := rfl
  quicArm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  quicAckDelay _ _ _ _ := rfl

#print axioms conforms

/-! Non-vacuity runs, all on the recommended settings. -/

private def cfg : Tcp.Config.Checked := Tcp.Config.defaults

/-- RFC 6298 sections 2.1 to 2.5: the recommended settings are accepted and an
invalid floor is refused. -/
example : tcp.check {} = some {} ∧ tcp.check { minimum := 999, initialRto := 999 } = none := by
  decide +kernel

/-- RFC 6298 section 2.2: a first 1000 ms sample sets RTO to 1000 + 4 * 500. -/
private def measured : FiniteTcp.State :=
  tcp.observe cfg (tcp.initial cfg) { sentAt := 0, acknowledgedAt := 1000 }

example : measured.rto = 3000 ∧ measured.estimate.isSome := by decide +kernel

/-- RFC 6298 section 3: an ambiguous retransmission is not measured. -/
example : tcp.observe cfg (tcp.initial cfg)
    { sentAt := 0, acknowledgedAt := 1000, retransmitted := true } = tcp.initial cfg := by
  decide +kernel

/-- RFC 6298 section 3: selection keeps the real eligible sample and drops the
ambiguous retransmission. -/
example : tcp.select [{ sentAt := 0, acknowledgedAt := 10, retransmitted := true },
    { sentAt := 5, acknowledgedAt := 20 }] = [{ sentAt := 5, acknowledgedAt := 20 }] := by
  decide

/-- RFC 6298 section 5.5: expiry doubles the RTO, and twice reaches the cap path. -/
private def backedOff : FiniteTcp.State := tcp.expire cfg (tcp.expire cfg measured false) false

example : (tcp.expire cfg measured false).rto = 6000 ∧ backedOff.rto = 12000 ∧
    backedOff.backoffs = 2 := by decide +kernel

/-- RFC 6298 section 5: after two backoffs the estimate may be forgotten while
the backed-off RTO is kept. -/
example : (tcp.clear backedOff true).estimate = none ∧ (tcp.clear backedOff true).rto = 12000 ∧
    (tcp.clear measured true).estimate.isSome := by decide +kernel

/-- RFC 6298 section 5.7: a SYN expiry from a 1000 ms RTO restores three
seconds when data transfer begins after a shorter measured RTO. -/
example :
    let afterSyn := tcp.expire cfg (tcp.initial cfg) true
    let shortRtt := tcp.observe cfg afterSyn { sentAt := 0, acknowledgedAt := 100 }
    shortRtt.rto = 1000 ∧ (tcp.beginData shortRtt).rto = 3000 := by decide +kernel

/-- RFC 6298 section 5: retransmission waits for the RTO to elapse. -/
example : tcp.mayRetransmit 3999 1000 3000 = false ∧ tcp.mayRetransmit 4000 1000 3000 = true := by
  decide

/-- RFC 6298 sections 5.1 to 5.3: sending arms, new data restarts, and an
acknowledgment of everything stops the timer; the idle deadline wins when earlier. -/
example : tcp.timer none 100 3000 10000 .dataSent = some (.deadline 3100) ∧
    tcp.timer (some 3100) 500 3000 10000 (.acknowledgment true true) = some (.deadline 3500) ∧
    tcp.timer (some 3100) 500 3000 10000 (.acknowledgment true false) = none ∧
    tcp.timer none 9000 3000 10000 .dataSent = some (.lifetime 10000) := by decide

/-- RFC 9002 sections 5.1 to 5.3: a newly acknowledged ack-eliciting packet
yields a 100 ms first sample. -/
private def ack : Quic.Ack :=
  { space := .application, path := 0, largest := 7,
    newly := [{ number := 7, path := 0, sentAt := 1000, eliciting := true }],
    receivedAt := 1100, processedAt := 1100, confirmed := true, delay := 10 }

/-- RFC 9002 section 6.2.1: the default granularity is admitted and zero is refused. -/
private def qcfg : Quic.Config.Checked := ⟨{}, by decide⟩

example : quic.check {} = some {} ∧ quic.check { granularity := 0 } = none := by decide

private def afterSample : Quic.State := quic.receive (quic.initial qcfg) {} ack

example : afterSample.sampled = true ∧ afterSample.latest = 100 ∧ afterSample.minimum = 100 ∧
    afterSample.smoothed = 100 ∧ afterSample.variation = 50 ∧ afterSample.count = 0 := by decide

/-- RFC 9002 section 5.1: an ACK that newly acknowledges nothing changes nothing. -/
example : quic.receive afterSample {} { ack with newly := [] } = afterSample := by decide

/-- RFC 9002 section 6.2.2: discarding keys clears two backoffs and keeps the estimates. -/
example : quic.discardKeys (quic.expire (quic.expire afterSample)) = afterSample := by decide

/-- RFC 9002 section 5.2: a refresh replaces the minimum with the newest sample. -/
example : (quic.refreshMinimum afterSample 120).minimum = 120 := by decide

/-- RFC 9002 section 6.2.1: PTO is 100 + 4 * 50 + 25 after confirmation, and
doubles after expiry; it never outlives the connection. -/
example : quic.pto qcfg afterSample .application true 25 100000 2000 = .deadline 2325 ∧
    quic.pto qcfg (quic.expire afterSample) .application true 25 100000 2000 = .deadline 2650 ∧
    quic.pto qcfg afterSample .application true 25 2100 2000 = .lifetime 2100 ∧
    (quic.expire afterSample).count = 1 := by decide

/-- RFC 9002 section 6.2.1: the earliest eligible space is armed, Application
Data waits for confirmation, and a loss timer suppresses PTO. -/
example : quic.arm qcfg afterSample false 25 none
      [{ space := .handshake, lastSent := 900 }, { space := .application, lastSent := 100 }]
      100000 = some (.deadline .handshake 1200) ∧
    quic.arm qcfg afterSample true 25 none
      [{ space := .handshake, lastSent := 900 }, { space := .application, lastSent := 100 }]
      100000 = some (.deadline .application 425) ∧
    quic.arm qcfg afterSample true 25 (some 50)
      [{ space := .handshake, lastSent := 900 }] 100000 = none := by decide

/-- RFC 9000 sections 18.2 and 19.3: ACK delay scales by the exponent and an
exponent above 20 is refused. -/
example : quic.ackDelayMillis 3 1250 = some 10 ∧ quic.ackDelayMillis 21 1 = none := by decide

end RttSpec.Satisfiable
