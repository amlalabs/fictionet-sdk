import Library
import FictionetLayerTcp
import ReceiveBufferProofs
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Row.StateRead

/-! # `Conn::arrive_open_syn`, the one place proofs read it

`arrive_open_syn` handles a SYN that reached the fourth check on an open
connection (RFC 9293 section 3.10.7.4). In SYN-RECEIVED, a row that
`returns_to_listen` (opened passively, the user has not called CLOSE)
goes back to LISTEN
(`passive_back_to_listen`). Any other row owes the RFC 5961 challenge ACK
(`owe_challenge_ack`, rate limited); when the ACK is owed the row owes a
segment, and a SYN,ACK that crosses this end's SYN is marked
(`crossing_syn_ack_arrived`). That tail is `Challenge`.

`arrive_open_syn_effect` states a run as `ArriveOpenSynRun`. It is the only
proof that unfolds `arrive.Conn.arrive_open_syn`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerArriveOpenSyn

open TcpLayerStateRead

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The challenge ACK tail: the ACK owed (or withheld by the limit), and when
it is owed the row owes a segment, a crossing SYN,ACK marked first. -/
inductive Challenge (row : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- The limit withholds the ACK: the row as `owe_challenge_ack` left it. -/
  | withheld {c : conn.Conn B E}
      (owe : conn.Conn.owe_challenge_ack iR iM eR eM row = ok c)
      (notOwed : c.incarnation.ack_owed = false) :
      Challenge row seg c
  /-- The ACK is owed and the segment carries no ACK. -/
  | bare {c : conn.Conn B E}
      (owe : conn.Conn.owe_challenge_ack iR iM eR eM row = ok c)
      (owed : c.incarnation.ack_owed = true)
      (noAck : arrive.has seg.flags arrive.ACK = ok false) :
      Challenge row seg { c with owes := true }
  /-- The ACK is owed and the segment carries an ACK: a crossing SYN,ACK is
  marked. -/
  | acked {c x : conn.Conn B E}
      (owe : conn.Conn.owe_challenge_ack iR iM eR eM row = ok c)
      (owed : c.incarnation.ack_owed = true)
      (ack : arrive.has seg.flags arrive.ACK = ok true)
      (crossing : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c seg = ok x) :
      Challenge row seg { x with owes := true }

/-- What a run of `arrive_open_syn` does. -/
inductive ArriveOpenSynRun (row : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- A passive SYN-RECEIVED row the user has not closed: back to LISTEN. -/
  | listen {r : conn.Conn B E}
      (synRcvd : row.incarnation.state = .SynReceived)
      (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
      (listen : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok r) :
      ArriveOpenSynRun row seg r
  /-- Any other SYN-RECEIVED row: the challenge ACK. -/
  | synRcvdChallenge {r : conn.Conn B E}
      (synRcvd : row.incarnation.state = .SynReceived)
      (stays : arrive.Conn.returns_to_listen iR iM eR eM row = ok false)
      (challenge : Challenge iR iM eR eM row seg r) :
      ArriveOpenSynRun row seg r
  /-- A synchronized row: the challenge ACK. -/
  | openChallenge {r : conn.Conn B E}
      (notSynRcvd : row.incarnation.state ≠ .SynReceived)
      (challenge : Challenge iR iM eR eM row seg r) :
      ArriveOpenSynRun row seg r

/-- The translation's challenge tail is `Challenge`. -/
private theorem challenge_iff (row : conn.Conn B E) (seg : arrive.Seg) (r : conn.Conn B E) :
    (do
      let self1 ← conn.Conn.owe_challenge_ack iR iM eR eM row
      if self1.incarnation.ack_owed
      then
        let b1 ← arrive.has seg.flags arrive.ACK
        if b1
        then
          let self2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self1 seg
          ok { self2 with owes := true }
        else ok { self1 with owes := true }
      else ok self1) = ok r ↔ Challenge iR iM eR eM row seg r := by
  constructor
  · intro h
    obtain ⟨c, owe, h1⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases owed : c.incarnation.ack_owed with
    | false =>
      simp only [owed, Bool.false_eq_true, ↓reduceIte] at h1
      obtain rfl := (Result.ok_injective h1).symm
      exact .withheld owe owed
    | true =>
      simp only [owed, ↓reduceIte] at h1
      obtain ⟨b, hb, h2⟩ := ReceiveBufferProofs.bind_ok_inv h1
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain rfl := (Result.ok_injective h2).symm
        exact .bare owe owed hb
      | true =>
        simp only [↓reduceIte] at h2
        obtain ⟨x, hx, h3⟩ := ReceiveBufferProofs.bind_ok_inv h2
        obtain rfl := (Result.ok_injective h3).symm
        exact .acked owe owed hb hx
  · intro run
    cases run with
    | withheld owe notOwed =>
      refine Library.bind_eq_ok.mpr ⟨_, owe, ?_⟩
      simp only [notOwed, Bool.false_eq_true, ↓reduceIte]
    | bare owe owed noAck =>
      refine Library.bind_eq_ok.mpr ⟨_, owe, ?_⟩
      simp only [owed, ↓reduceIte]
      refine Library.bind_eq_ok.mpr ⟨_, noAck, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
    | acked owe owed ack crossing =>
      refine Library.bind_eq_ok.mpr ⟨_, owe, ?_⟩
      simp only [owed, ↓reduceIte]
      refine Library.bind_eq_ok.mpr ⟨_, ack, ?_⟩
      simp only [↓reduceIte]
      exact Library.bind_eq_ok.mpr ⟨_, crossing, rfl⟩

theorem arrive_open_syn_to_run {row r : conn.Conn B E} {seg : arrive.Seg}
    (h : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok r) :
    ArriveOpenSynRun iR iM eR eM row seg r := by
  unfold arrive.Conn.arrive_open_syn at h
  obtain ⟨⟨s, b⟩, read, next⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := state_read_inv ((state_read row).symm.trans read)
  obtain ⟨back, backRead, next⟩ := Library.bind_ok_inv next
  cases state : synReceived row.incarnation.state with
  | false =>
    simp only [state, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at next
    refine .openChallenge (fun received => ?_) ((challenge_iff iR iM eR eM row seg r).mp next)
    simp [received, synReceived] at state
  | true =>
    cases back with
    | true =>
      simp only [state, Bool.and_self, ↓reduceIte] at next
      exact .listen (synReceived_of state) backRead next
    | false =>
      simp only [state, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at next
      exact .synRcvdChallenge (synReceived_of state) backRead
        ((challenge_iff iR iM eR eM row seg r).mp next)

theorem arrive_open_syn_of_run {row r : conn.Conn B E} {seg : arrive.Seg}
    (run : ArriveOpenSynRun iR iM eR eM row seg r) :
    arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok r := by
  unfold arrive.Conn.arrive_open_syn
  refine Library.bind_eq_ok.mpr ⟨_, state_read row, ?_⟩
  dsimp only
  cases run with
  | listen received back listen =>
    refine Library.bind_eq_ok.mpr ⟨_, back, ?_⟩
    have state : synReceived row.incarnation.state = true := by simp [received, synReceived]
    simpa only [state, Bool.and_self, ↓reduceIte] using listen
  | synRcvdChallenge _ stays challenge =>
    refine Library.bind_eq_ok.mpr ⟨_, stays, ?_⟩
    simpa only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] using
      (challenge_iff iR iM eR eM row seg r).mpr challenge
  | openChallenge notReceived challenge =>
    refine Library.bind_eq_ok.mpr ⟨_, TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM row, ?_⟩
    have state : synReceived row.incarnation.state = false := by
      cases actual : row.incarnation.state <;> simp_all [synReceived]
    simpa only [state, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
      (challenge_iff iR iM eR eM row seg r).mpr challenge

theorem arrive_open_syn_effect (row : conn.Conn B E) (seg : arrive.Seg) (r : conn.Conn B E) :
    arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok r ↔ ArriveOpenSynRun iR iM eR eM row seg r :=
  ⟨arrive_open_syn_to_run iR iM eR eM, arrive_open_syn_of_run iR iM eR eM⟩

end TcpLayerArriveOpenSyn
