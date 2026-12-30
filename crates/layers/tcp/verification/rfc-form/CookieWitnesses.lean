import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.CookieTrace

/-!
# SYN cookies in the TCP host form: witnesses

The host is 10.0.0.2. Record 0 listened on port 80 and accepted a connection
from 10.0.0.3 port 5555 (`busyLog`); no record is in LISTEN. Its cookie tag
is `CookieTrace.tag`, its MMS_R 1500.

Allowed:

* `cookie_ok`: the <SYN> of 10.0.0.1 port 12345 (ISN 1000, MSS 1460) is
  answered with the cookie <SYN,ACK> `<SEQ=5003><ACK=1001><WND=0>`, MSS 1460
  and nothing else, with no record.
* `held_ok`: the <ACK> `<SEQ=1001><ACK=5004>` confirming it, while no record
  is in LISTEN, is held: dropped with no reply.
* `opens_ok`: record 1 listens; the same <ACK> arrives; record 1 logs the
  rebuilt <SYN>, the rebuilt <SYN,ACK> and the <ACK> (`openLog`): the cookie
  open of `CookieOpensOk`.
* `cookieInc_ok`: record 1's connection log (the endpoint log
  `CookieTrace.cookieWit`) meets `Inc.Ok`, which reads it with
  `cookie := true`.

Rejected:

* `plainInc_not_ok`: the same log with the rebuilt entries logged as
  ordinary ones (so `cookie := false`).
* `wrong_token_held_rejected`, `wrong_token_open_rejected`: an <ACK> whose
  SEG.ACK-1 is not the cookie (`<ACK=5005>`).
* `wrong_epoch_held_rejected`: the right <ACK> two epochs later (130 s).
* `routed_open_rejected`: the rebuilt <SYN> logged as arriving over a route
  the <ACK> did not come by.
* `lone_sent_rejected`, `lone_syn_rejected`: a rebuilt <SYN,ACK> with no
  rebuilt <SYN> before it, and a rebuilt <SYN> with nothing after it.
* `unkept_port_rejected`, `released_port_rejected`: a cookie when no
  connection keeps the port: no record at all, and record 0's connection
  released by the application.
* `tcb_present_rejected`: a cookie for a pair that has a TCB.
* `no_tag_rejected`: a cookie on a host with no cookie tag.
-/

namespace TcpProtoSpec.CookieWitnesses

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.Lookup TcpProtoSpec.Satisfiable
  TcpProtoSpec.EndpointSatisfiable TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog
  TcpProtoSpec.CookieTrace

/-! ## The host -/

def server : Address := .v4 0x0a000002#32
def client : Address := .v4 0x0a000001#32

/-- The cookie client's pair: 10.0.0.2 port 80, 10.0.0.1 port 12345. -/
def pair : Pair Address := ⟨⟨server, 80⟩, ⟨client, 12345⟩⟩

/-- The busy connection's pair: 10.0.0.3 port 5555. -/
def other : Pair Address := ⟨⟨server, 80⟩, ⟨.v4 0x0a000003#32, 5555⟩⟩

/-- A passive OPEN on port 80, any local address, any remote socket. -/
def awaits80 : Awaits Address := ⟨none, 80, none⟩

def keyed : Cookie.Keyed := ⟨tag, 1500, 0⟩

/-- Record 0: its passive OPEN, then a connection accepted from `q`. -/
def busyOwn : List (Ev Unit) :=
  [.entry (.user 0 (.openPassive none)), .entry (.received synTaken peerRecvMore),
   .entry (.sent synAckSent peerSendMore), .entry (.received HandshakeRun.ackTaken peerRecvMore)]

def busyInc (q : Pair Address) : Inc Unit :=
  { start := .fresh, agreed := peerAgreed, carried := [], own := busyOwn, pair := q }

def busyLog (q : Pair Address) : List (HostEv Unit) :=
  [.conn 0 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩,
   .conn 0 ⟨some q, none, .entry (.received synTaken peerRecvMore)⟩,
   .conn 0 ⟨some q, none, .entry (.sent synAckSent peerSendMore)⟩,
   .conn 0 ⟨some q, none, .entry (.received HandshakeRun.ackTaken peerRecvMore)⟩]

/-- Record 1's events: the passive OPEN, the rebuilt <SYN> and <SYN,ACK>,
the <ACK>, and the rest of `CookieTrace.cookieWit`. -/
def cookieOwn : List (Ev Unit) :=
  [.entry (.user 0 (.openPassive none)), .rebuilt (.received synRebuilt peerRecvMore),
   .rebuilt (.sent synAckRebuilt peerSendMore), .entry (.received CookieTrace.ackTaken peerRecvMore),
   .entry (.congestion 12 cwnd0), .entry (.sent update peerSendMore),
   .entry (.received helloIn peerRecvMore), .entry (.sent helloAck peerSendMore)]

def cookieInc : Inc Unit :=
  { start := .fresh, agreed := peerAgreed, carried := [], own := cookieOwn, pair := pair }

/-- The records' connection logs: record 0's accepted connection from `q`,
record 1's cookie connection. -/
def cs (q : Pair Address) (nm : Nat) : List (Inc Unit) :=
  if nm = 0 then [busyInc q] else if nm = 1 then [cookieInc] else []

/-- Record 1 listens, then opens from the cookie: the first four of its
events. -/
def openLog : List (HostEv Unit) :=
  busyLog other ++
  [.conn 1 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩,
   .conn 1 ⟨some pair, none, .rebuilt (.received synRebuilt peerRecvMore)⟩,
   .conn 1 ⟨some pair, none, .rebuilt (.sent synAckRebuilt peerSendMore)⟩,
   .conn 1 ⟨some pair, none, .entry (.received CookieTrace.ackTaken peerRecvMore)⟩]

theorem openLog_length : openLog.length = 8 := rfl

theorem o0 : openLog[0]? =
    some (.conn 0 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩) := rfl
theorem o1 : openLog[1]? = some (.conn 0 ⟨some other, none, .entry (.received synTaken peerRecvMore)⟩) :=
  rfl
theorem o2 : openLog[2]? = some (.conn 0 ⟨some other, none, .entry (.sent synAckSent peerSendMore)⟩) :=
  rfl
theorem o3 : openLog[3]? =
    some (.conn 0 ⟨some other, none, .entry (.received HandshakeRun.ackTaken peerRecvMore)⟩) := rfl
theorem o4 : openLog[4]? =
    some (.conn 1 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩) := rfl
theorem o5 : openLog[5]? =
    some (.conn 1 ⟨some pair, none, .rebuilt (.received synRebuilt peerRecvMore)⟩) := rfl
theorem o6 : openLog[6]? = some (.conn 1 ⟨some pair, none, .rebuilt (.sent synAckRebuilt peerSendMore)⟩) :=
  rfl
theorem o7 : openLog[7]? =
    some (.conn 1 ⟨some pair, none, .entry (.received CookieTrace.ackTaken peerRecvMore)⟩) := rfl

/-! ## The segments -/

/-- The client's <SYN>, as it arrives. -/
def synArr : Arriving := ⟨client, server, synTaken.input peerRecvMore, openSyn.seg⟩

/-- The client's <ACK>, as it arrives. -/
def ackArr : Arriving := ⟨client, server, CookieTrace.ackTaken.input peerRecvMore, ackSent.seg⟩

/-- An <ACK> whose SEG.ACK-1 (5004) is not the cookie. -/
def badAck : Tx := tx 12 (wire lp rp 1001 5010 16 65535 [] []) []

def badAckTaken : Rx := { CookieTrace.ackTaken with bytes := badAck.bytes, arrival := { segment := badAck.seg } }

def badArr : Arriving := ⟨client, server, badAckTaken.input peerRecvMore, badAck.seg⟩

/-- The cookie <SYN,ACK>, as sent: the rebuilt one, octet for octet. -/
def reply : Segment × Bytes := (synAckSeg, synAckBytes)

theorem pair_network : network pair = some peerNet := rfl

/-- A passive OPEN on port 80 with nothing else specified awaits the pair. -/
theorem takes80 : awaits80.takes pair := by
  unfold Awaits.takes
  refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> cases h

/-- Record 0 is the listener that a cookie answers for, if it alone keeps port 80. -/
theorem firstKeeper_zero {cs : Nat → List (Inc Unit)} {pre : List (HostEv Unit)}
    (alone : (names pre).eraseDups = [0]) (keeps : keptAt cs pre 0 = [awaits80]) :
    firstKeeper cs pre pair = some 0 := by
  simp [firstKeeper, keepers, alone, keeps, takes80, pickMin, show awaits80.address = none from rfl]

/-- Octets accepted over `peerNet` as the segment `segOf` reads. -/
macro "accepted" : tactic => `(tactic| (
  refine ⟨peerNet, rfl, ?_⟩
  simp only [Received]
  and_intros
  all_goals first
    | decide +kernel
    | exact Wire.tolerated_of_parse _ _ (by decide +kernel)))

theorem synArr_accepted : synArr.Accepted := by accepted

theorem ackArr_accepted : ackArr.Accepted := by accepted

theorem badArr_accepted : badArr.Accepted := by accepted

theorem reply_ok : HostForm.ReplyOk synArr (some reply) :=
  ⟨peerNet, rfl, by unfold Encodes; decide +kernel⟩

/-- The cookie <SYN,ACK> meets `Cookie.SynAckOk` at 12 ms. -/
theorem reply_synAckOk : Cookie.SynAckOk keyed.tag peerNet keyed.mmsR 12 openSyn.seg reply.1 where
  bare_syn := by decide +kernel
  seq := ⟨3, by decide +kernel, by decide +kernel⟩
  ack := by decide +kernel
  flags := by decide +kernel
  ports := by decide +kernel
  window := by decide +kernel
  options := ⟨1460, by decide, by decide, by decide +kernel⟩
  no_data := by decide +kernel

/-! ## Allowed -/

/-- The busy port answers the <SYN> with a cookie. -/
theorem cookie_ok {mmsS : TcpProtoSpec.IpVersion → Nat} : EvOk mmsS (cs other) (busyLog other)
    (.cookie 12 synArr 0 reply) false (some keyed) :=
  ⟨rfl, synArr_accepted, reply_ok, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨awaits80, by decide +kernel, takes80⟩, keyed, peerNet, rfl, rfl, reply_synAckOk, by
      rw [show synArr.pair = pair from rfl, firstKeeper_zero (by decide +kernel) (by decide +kernel)]
      decide +kernel⟩

/-- The confirming <ACK> is held while no record is in LISTEN. -/
theorem held_ok {mmsS : TcpProtoSpec.IpVersion → Nat} : EvOk mmsS (cs other) (busyLog other) (.cookieHeld 12 ackArr) false (some keyed) :=
  ⟨rfl, ackArr_accepted, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨awaits80, by decide +kernel, takes80⟩, keyed, peerNet, rfl, rfl, by decide +kernel⟩

/-- The confirming <ACK> also validates in the next epoch (70 s). -/
theorem previous_epoch_confirms : Cookie.confirms tag peerNet 70000 ackSent.seg = some (1460, 1000) := by
  decide +kernel

/-- Split `h : openLog[i]? = some e` into the events `openLog` holds. -/
macro "open_at" i:ident h:ident : tactic => `(tactic| (
  have hlt := (List.getElem?_eq_some_iff.1 $h).1
  rw [openLog_length] at hlt
  rcases (show $i:ident = 0 ∨ $i:ident = 1 ∨ $i:ident = 2 ∨ $i:ident = 3 ∨ $i:ident = 4 ∨
      $i:ident = 5 ∨ $i:ident = 6 ∨ $i:ident = 7 by omega) with
    hi | hi | hi | hi | hi | hi | hi | hi <;>
  subst hi <;>
  simp only [o0, o1, o2, o3, o4, o5, o6, o7, Option.some.injEq, HostEv.conn.injEq] at $h:ident <;>
  obtain ⟨hnm, hx⟩ := $h:ident <;>
  subst hnm <;>
  subst hx))

/-- Record 1 opens from the cookie: the rebuilt <SYN> and <SYN,ACK>, then
the <ACK>, at 12 ms, for the pair, from LISTEN. -/
theorem opens_ok : CookieOpensOk (some tag) openLog (cs other) := by
  refine ⟨fun i nm x r m h hx => ?_, fun i nm x e h hx => ?_⟩
  · open_at i h
    all_goals (try (simp only [Ev.rebuilt.injEq, Entry.received.injEq, reduceCtorEq] at hx))
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨pair, tag, peerNet, synAckRebuilt, peerSendMore, CookieTrace.ackTaken, peerRecvMore,
      1460, 1000, 1460, awaits80, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ack_confirms, by decide +kernel,
      (show (recordAt (cs other) (openLog.take 5) 1).listening = [awaits80] by decide +kernel),
      takes80, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        Or.inl rfl⟩, rfl, rfl, rfl, rfl⟩
  · open_at i h
    all_goals (try (simp only [Ev.rebuilt.injEq, reduceCtorEq] at hx))
    · exact Or.inl ⟨_, _, hx.symm⟩
    · subst hx
      exact Or.inr ⟨_, _, rfl, by decide, _, _, _, rfl, rfl⟩

/-- Record 1's connection log is correct, read with `cookie := true`. -/
theorem cookieInc_ok : cookieInc.Ok peerCfgOf 0 0 ecfg := by
  refine ⟨peerNet, rfl, ?_, ?_⟩
  · intro e he
    simp only [cookieInc, cookieOwn, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · exact ((endpointTrace_iff_untimed_and_ackDeadlines peerCfgOf 0 peerNet 0 ecfg peerAgreed
      cookieWit false (fun _ => []) false true).mp cookieWit_valid).1

/-! ## Rejected -/

/-- The same events with the rebuilt entries logged as ordinary ones. -/
def plainInc : Inc Unit :=
  { cookieInc with own := cookieOwn.map fun
      | .rebuilt e => .entry e
      | e => e }

/-- Without the rebuilt entries the log is read with `cookie := false`, and
MUST-8 rejects the cookie as its ISS. -/
theorem plainInc_not_ok : ¬ plainInc.Ok peerCfgOf 0 0 ecfg := by
  rintro ⟨net, hnet, -, trace⟩
  rw [show network plainInc.pair = some peerNet from rfl, Option.some.injEq] at hnet
  subst hnet
  exact cookieWit_not_isnClockDriven (trace.isnClockDrivenOk rfl rfl)

/-- An <ACK> whose SEG.ACK-1 is not the cookie is not held. -/
theorem wrong_token_held_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS (cs other) (busyLog other) (.cookieHeld 12 badArr) false (some keyed) := by
  rintro ⟨-, -, -, -, -, -, k, net, hk, hnet, hconf⟩
  cases hk
  rw [show network badArr.pair = some peerNet from rfl, Option.some.injEq] at hnet
  subst hnet
  revert hconf
  decide +kernel

/-- The right <ACK> two epochs later (130 s) is not held. -/
theorem wrong_epoch_held_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS (cs other) (busyLog other) (.cookieHeld 130000 ackArr) false (some keyed) := by
  rintro ⟨-, -, -, -, -, -, k, net, hk, hnet, hconf⟩
  cases hk
  rw [show network ackArr.pair = some peerNet from rfl, Option.some.injEq] at hnet
  subst hnet
  revert hconf
  decide +kernel

/-- `openLog` with the <ACK> replaced by one whose SEG.ACK-1 is not the
cookie. -/
def badOpenLog : List (HostEv Unit) :=
  openLog.set 7 (.conn 1 ⟨some pair, none, .entry (.received badAckTaken peerRecvMore)⟩)

/-- A record does not open from an <ACK> that confirms no cookie. -/
theorem wrong_token_open_rejected : ¬ CookieOpensOk (some tag) badOpenLog (cs other) := by
  rintro ⟨opens, -⟩
  obtain ⟨p, tag', net, s, sm, y, my, pm, irs, lm, l, htag, hnet, hpair, -, hack, -, -, hconf, -⟩ :=
    opens 5 1 ⟨some pair, none, .rebuilt (.received synRebuilt peerRecvMore)⟩ synRebuilt
      peerRecvMore rfl rfl
  cases htag
  cases hpair
  rw [pair_network, Option.some.injEq] at hnet
  subst hnet
  change badOpenLog[7]? = _ at hack
  rw [show badOpenLog[7]? =
      some (.conn 1 ⟨some pair, none, .entry (.received badAckTaken peerRecvMore)⟩) from rfl] at hack
  simp only [Option.some.injEq, HostEv.conn.injEq, Tagged.mk.injEq, Ev.entry.injEq,
    Entry.received.injEq, true_and] at hack
  obtain ⟨rfl, rfl⟩ := hack
  have none_conf : Cookie.confirms tag peerNet badAckTaken.t badAckTaken.seg = none := by
    decide +kernel
  rw [none_conf] at hconf
  cases hconf

/-- The rebuilt <SYN> of `openLog`, logged as arriving over a source route
(`returnRoute := some [1]`) the <ACK> did not come by. -/
def routedSyn : Rx :=
  { synRebuilt with arrival := { synRebuilt.arrival with returnRoute := some [1] } }

/-- `openLog` with the rebuilt <SYN> arriving otherwise than the <ACK>. -/
def routedOpenLog : List (HostEv Unit) :=
  openLog.set 5 (.conn 1 ⟨some pair, none, .rebuilt (.received routedSyn peerRecvMore)⟩)

/-- A record does not open from a rebuilt <SYN> whose arrival is not the
<ACK>'s: the rebuilt <SYN> is made from the <ACK> (RFC 4987 §3.6), so it has
the <ACK>'s route. -/
theorem routed_open_rejected : ¬ CookieOpensOk (some tag) routedOpenLog (cs other) := by
  rintro ⟨opens, -⟩
  obtain ⟨p, tag', net, s, sm, y, my, pm, irs, lm, l, -, -, -, -, hack, -, -, -, -, -, -, -, -, -, -,
      harr, -⟩ :=
    opens 5 1 ⟨some pair, none, .rebuilt (.received routedSyn peerRecvMore)⟩ routedSyn
      peerRecvMore rfl rfl
  rw [show routedOpenLog[5 + 2]? =
      some (.conn 1 ⟨some pair, none, .entry (.received CookieTrace.ackTaken peerRecvMore)⟩)
      from rfl] at hack
  cases hack
  have route := congrArg (fun a => a.returnRoute) harr
  revert route
  decide +kernel

/-- A rebuilt <SYN,ACK> with no rebuilt <SYN> before it. -/
def loneSentLog : List (HostEv Unit) :=
  [.conn 1 ⟨some pair, none, .rebuilt (.sent synAckRebuilt peerSendMore)⟩]

theorem lone_sent_rejected : ¬ CookieOpensOk (some tag) loneSentLog (cs other) := by
  rintro ⟨-, elsewhere⟩
  rcases elsewhere 0 1 _ _ rfl rfl with ⟨r, m, h⟩ | ⟨s, sm, -, h, -⟩
  · cases h
  · exact absurd h (by decide)

/-- A rebuilt <SYN> with nothing after it. -/
def loneSynLog : List (HostEv Unit) :=
  [.conn 1 ⟨none, some (.passive awaits80), .entry (.user 0 (.openPassive none))⟩,
   .conn 1 ⟨some pair, none, .rebuilt (.received synRebuilt peerRecvMore)⟩]

theorem lone_syn_rejected : ¬ CookieOpensOk (some tag) loneSynLog (cs other) := by
  rintro ⟨opens, -⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, next, -⟩ :=
    opens 1 1 _ synRebuilt peerRecvMore rfl rfl
  change (none : Option (HostEv Unit)) = _ at next
  cases next

/-- No cookie when no connection keeps the port: no record at all. -/
theorem unkept_port_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS (cs other) [] (.cookie 12 synArr 0 reply) false (some keyed) := by
  rintro ⟨-, -, -, -, -, -, ⟨k, hk, -⟩, -⟩
  simp [kept, names] at hk

/-- Record 0's connection after its application released the name. -/
def releasedInc : Inc Unit :=
  { busyInc other with own := busyOwn ++ [.entry (.user 13 .release)] }

def releasedCs (nm : Nat) : List (Inc Unit) := if nm = 0 then [releasedInc] else []

def releasedLog : List (HostEv Unit) :=
  busyLog other ++ [.conn 0 ⟨none, none, .entry (.user 13 .release)⟩]

/-- No cookie when the connection that kept the port was released. -/
theorem released_port_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS releasedCs releasedLog (.cookie 13 synArr 0 reply) false (some keyed) := by
  rintro ⟨-, -, -, -, -, -, ⟨k, hk, -⟩, -⟩
  rw [show kept releasedCs releasedLog = [] by decide +kernel] at hk
  cases hk

/-- Record 0's program sets the Diffserv field 10 before its passive OPEN, and 20
once a connection is accepted. -/
def markedInc : Inc Unit :=
  { busyInc other with own :=
      [.entry (.user 0 (.setDiffserv 10))] ++ busyOwn ++ [.entry (.user 12 (.setDiffserv 20))] }

def markedCs (nm : Nat) : List (Inc Unit) := if nm = 0 then [markedInc] else []

def markedLog : List (HostEv Unit) :=
  .conn 0 ⟨none, none, .entry (.user 0 (.setDiffserv 10))⟩ :: busyLog other ++
    [.conn 0 ⟨some other, none, .entry (.user 12 (.setDiffserv 20))⟩]

theorem marked_field : (firstKeeper markedCs markedLog synArr.pair).map
    (listenerDiffservAt keyed.diffserv markedCs markedLog) = some 10 := by
  rw [show synArr.pair = pair from rfl, firstKeeper_zero (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- The cookie has the field of the listener. -/
theorem listeners_diffserv_ok {mmsS : TcpProtoSpec.IpVersion → Nat} :
    EvOk mmsS markedCs markedLog (.cookie 12 synArr 10 reply) false (some keyed) :=
  ⟨rfl, synArr_accepted, reply_ok, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨awaits80, by decide +kernel, takes80⟩, keyed, peerNet, rfl, rfl, reply_synAckOk, marked_field⟩

/-- It has no other: not 0, and not what the program set for the accepted connection. -/
theorem other_diffserv_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} {diffserv : Nat} (other : diffserv ≠ 10) :
    ¬ EvOk mmsS markedCs markedLog (.cookie 12 synArr diffserv reply) false (some keyed) := by
  rintro ⟨-, -, -, -, -, -, -, k, -, same, -, -, field⟩
  cases same
  exact other (Option.some.inj (marked_field.symm.trans field)).symm

/-- No cookie for a pair that has a TCB: record 0's connection is the
client's own. -/
theorem tcb_present_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS (cs pair) (busyLog pair) (.cookie 12 synArr 0 reply) false (some keyed) := by
  rintro ⟨-, -, -, -, notTcb, -⟩
  exact notTcb (by decide +kernel)

/-- No cookie on a host with no cookie tag. -/
theorem no_tag_rejected {mmsS : TcpProtoSpec.IpVersion → Nat} : ¬ EvOk mmsS (cs other) (busyLog other)
    (.cookie 12 synArr 0 reply) false none :=
  evOk_cookie_none _ _ _ _ _ _ _

end TcpProtoSpec.CookieWitnesses
