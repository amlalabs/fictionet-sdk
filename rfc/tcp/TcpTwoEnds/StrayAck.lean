import TcpProtoSpec.PeerLog
import TcpTwoEnds.Delivered

/-! # Why each ACK that an end processes has to be one that the other end sent

Two logs that meet the rules of `rfc/tcp`, where one end reads an octet that the other end never wrote:

1. The active end writes "x". Its segment goes out and is lost.
2. The active end processes an ACK for "x" that the passive end never sent: one of another connection.
3. All that it sent is acknowledged now, and it sends a keep-alive with one garbage octet "g" (RFC 9293 3.8.4, MAY-6). The octet has the
   number before SND.NXT, which is the number of "x".
4. The passive end has nothing in order yet, so "g" is the next octet for it.
5. Its program reads "g".

Each segment with a SYN or with text that an end processes here is one that the other end sent (`from_other`). So a premise that names
only those segments does not give that what is read was written; `Pair` names every segment, or asks that a keep-alive has no octet
(`no_pair`). -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds.StrayAck

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog
open Machines.Streams (Side)

/-- "x", with the ACK that completes the open. -/
def text : Tx := tx 11 (wire lp rp 1001 5001 24 65535 [] [120]) []

/-- An ACK for "x" as the passive end would send it. It did not. -/
def strayAck : Rx := rx 20 (wire rp lp 5001 1002 16 65535 [] []) [] 5001

/-- The keep-alive, with "g". -/
def keepAlive : Tx := tx 30 (wire lp rp 1001 5001 16 65535 [] [103]) []

def keepAliveTaken : Rx := taken 31 keepAlive 1001

def active : List (Entry Unit) :=
  [.user 0 (.openActive none false none), .sent openSyn sendMore, .received peerSynAck recvMore, .user 10 (.send [120] false true),
   .sent text sendMore, .received strayAck recvMore, .sent keepAlive sendMore]

def passive : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received synTaken peerRecvMore, .sent synAckSent peerSendMore,
   .received keepAliveTaken peerRecvMore, .user 32 (.receive [103])]

/-- A rule over the prefixes of a log, one entry at a time. -/
local macro "prefix_rule" log:ident : tactic => `(tactic| (
  simp only [$log:ident, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
    List.cons_append]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals decide +kernel))

theorem active_ok : EndOk exNet exWireConfig agreed active where
  shape e there := by
    simp only [active, List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  events := by
    have text_ : EventOk exNet exWireConfig agreed ((proj active).take 2, .sent text) := by
      have h1 : text.loc.held = fun _ => false := rfl
      have h2 : text.seg.sackValues = [] := rfl
      have h3 : text.seg.tsValues = [] := rfl
      have h4 : owedReplies agreed ((proj active).take 2) = [.ackData] := by decide +kernel
      event_rules [h1, h2, h3, h4]
    have stray : EventOk exNet exWireConfig agreed ((proj active).take 3, .received strayAck) := by event_rules []
    have keep : EventOk exNet exWireConfig agreed ((proj active).take 4, .sent keepAlive) := by
      have h1 : keepAlive.loc.held = fun _ => false := rfl
      have h2 : keepAlive.seg.sackValues = [] := rfl
      have h3 : keepAlive.seg.tsValues = [] := rfl
      have h4 : owedReplies agreed ((proj active).take 4) = [] := by decide +kernel
      event_rules [h1, h2, h3, h4]
    rw [show withPrefix (proj active) = [([], .sent openSyn), ([.sent openSyn], .received peerSynAck),
      ((proj active).take 2, .sent text), ((proj active).take 3, .received strayAck), ((proj active).take 4, .sent keepAlive)] from rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, text_, stray, keep⟩
  sends := by unfold SendDataOk; prefix_rule active
  closed := by unfold SendAfterCloseOk; prefix_rule active
  fin := by unfold FinAfterCloseOk; prefix_rule active
  receives := by unfold ReceiveDataOk; prefix_rule active

theorem passive_ok : EndOk peerNet peerConfig peerAgreed passive where
  shape e there := by
    simp only [passive, List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with rfl | rfl | rfl | rfl | rfl <;> trivial
  events := by
    have keep : EventOk peerNet peerConfig peerAgreed ((proj passive).take 2, .received keepAliveTaken) := by event_rules []
    rw [show withPrefix (proj passive) = [([], .received synTaken), ([.received synTaken], .sent synAckSent),
      ((proj passive).take 2, .received keepAliveTaken)] from rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨b0, b1, keep⟩
  sends := by unfold SendDataOk; prefix_rule passive
  closed := by unfold SendAfterCloseOk; prefix_rule passive
  fin := by unfold FinAfterCloseOk; prefix_rule passive
  receives := by unfold ReceiveDataOk; prefix_rule passive

/-- The SYN, the SYN,ACK and the segment with an octet are those that the other end sent. -/
theorem from_other : synTaken.seg = openSyn.seg ∧ peerSynAck.seg = synAckSent.seg ∧ keepAliveTaken.seg = keepAlive.seg :=
  ⟨rfl, rfl, rfl⟩

/-- The one segment that came from elsewhere has no SYN, FIN or RST and no text. -/
theorem stray_bare : strayAck.seg.data = [] ∧ strayAck.seg.header.flags = Flags.ofNat 16 := by decide +kernel

/-- The passive end read "g", and the active end wrote "x". -/
theorem read_not_written : receivedStream passive = [103] ∧ sendStream active = [120] := ⟨rfl, rfl⟩

/-- No pair of logs has these two ends. -/
theorem no_pair {net : Side → Network} {cfg : Side → LocalConfig} {a : Side → Agreed} {iss : Side → UInt32} {out : Nat → Prop}
    {others : Prop} {log : List (Side × Entry Unit)} (pair : Pair net cfg a iss out others log) (one : part .a log = active)
    (two : part .b log = passive) : False := by
  have starts := pair.received .b
  rw [two, show Side.b.other = .a from rfl, one, read_not_written.1, read_not_written.2] at starts
  exact absurd starts (by decide)

end TcpProtoSpec.TwoEnds.StrayAck
