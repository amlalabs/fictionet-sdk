import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveOpenNotEstablished

/-! # `Conn::arrive_open_with`, the one place proofs read it

`arrive_open_with` takes a segment on an open row with its decoded options,
its CE mark, and whether a listener would offer timestamps. It first asks
`time_wait_syn_freshness` whether the segment is a SYN in the TIME-WAIT reuse
scope:

* an old SYN or a SYN missing a negotiated Timestamp leaves the row unchanged;
* otherwise: the arrival runs on the open row. With SACK agreed, SACK blocks and
  ACK on the segment, or ECN agreed and a CE mark (`withOptions`), it runs
  `arrive_open_general_with` with the decoded SACK blocks and the CE mark;
  else `arrive_open`. On a SYN-RECEIVED row awaiting a crossed SYN,ACK
  (`crossing_awaited`), the row then takes it (`crossing_syn_ack`).

`arrive_open_with_effect` states a run as `ArriveOpenWithRun`, and
`arrive_open_with_open_eq` and `arrive_open_with_discard_eq` state each case over
the whole `Result`. They are the only proofs that unfold
`arrive.Conn.arrive_open_with`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- SACK agreed. -/
def openWithSackOn : conn.Sack → Bool
  | .Off => false
  | .On => true

/-- ECN agreed. -/
def openWithEcnOn : conn.Ecn → Bool
  | .Off => false
  | .On => true

/-- Whether the arrival runs `arrive_open_general_with` with the decoded SACK
blocks and the CE mark: SACK agreed with SACK blocks and ACK on the segment,
or ECN agreed and a CE mark. -/
def withOptions (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ce : Bool) : Bool :=
  ((openWithSackOn row.incarnation.agreed.sack && decide (decoded.options.sack_len > 0#u8)) &&
      ((seg.flags &&& arrive.ACK) != 0#u8)) ||
    (ce && openWithEcnOn row.incarnation.agreed.ecn)

private theorem agreed_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with
      sack := row.incarnation.agreed.sack, ecn := row.incarnation.agreed.ecn } } } :
      conn.Conn B E) = row := rfl

private theorem swap_bind {α : Type} (run : Result (arrive.Reply × conn.Conn B E))
    (k : conn.Conn B E → arrive.Reply → Result α) :
    (do
      let (row, reply) ← (do let (reply, row) ← run; ok (row, reply))
      k row reply) =
    (do
      let (reply, row) ← run
      k row reply) := by
  simp only [bind_tc_eq]
  rw [Std.bind_assoc]
  congr 1
  funext value
  cases value
  simp only [bind_ok, uncurry_apply_pair]

/-- The post-receive option application is armed only for a row awaiting a crossed SYN,ACK. -/
theorem crossing_awaited_read (c : conn.Conn B E) :
    arrive.Conn.crossing_awaited iR iM eR eM c =
      ok (match c.incarnation.state, c.incarnation.send_cold.crossing with
        | .SynReceived, .Awaited => true
        | _, _ => false) := by
  unfold arrive.Conn.crossing_awaited
  cases state : c.incarnation.state <;> cases cross : c.incarnation.send_cold.crossing <;>
    simp_all

/-- The existing incarnation decides whether an eligible SYN is discarded. -/
def timeWaitSynDiscard (row : conn.Conn B E) (seg : arrive.Seg) : Option Bool → Bool
  | none => false
  | some fresh => !fresh ||
      ((match row.incarnation.agreed.stamps with | .Off => false | .On => true) && seg.stamps.isNone)

/-- The native discard decision precedes the ordinary open-row arrival. -/
theorem arrive_open_with_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) {answer : Option Bool} {crossed : Bool}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
    (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok crossed) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers =
      (if timeWaitSynDiscard row seg answer then ok (arrive.Reply.None, row) else do
        let (reply, row1) ←
          if withOptions row decoded seg ce then
            arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes decoded.options.sack
              decoded.options.sack_len ce
          else arrive.Conn.arrive_open iR iM eR eM row seg bytes
        if crossed then
          let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
          ok (reply, row2)
        else ok (reply, row1)) := by
  unfold arrive.Conn.arrive_open_with
  rw [fresh, bind_ok]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (row, seg, timeWaitSynDiscard row seg answer))).trans ?_
  · cases answer with
    | none => rfl
    | some isFresh =>
      cases isFresh
      · rfl
      · cases agreement : row.incarnation.agreed.stamps <;>
          cases timestamp : seg.stamps <;>
          simp [timeWaitSynDiscard, agreement, timestamp, bind_ok, uncurry_apply_pair,
            core.option.Option.is_none]
        all_goals
          have unchanged (stamp : conn.Stamps) (same : row.incarnation.agreed.stamps = stamp) :
              { row with incarnation.agreed.stamps := stamp } = row := by rw [← same]
          exact unchanged _ agreement
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  split
  · rfl
  rw [crossing, bind_ok, TcpLayerHas.has_eq, bind_ok]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (row.incarnation.agreed.ecn, openWithEcnOn row.incarnation.agreed.ecn))).trans ?_
  · cases row.incarnation.agreed.ecn <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (row.incarnation.agreed.sack, openWithSackOn row.incarnation.agreed.sack))).trans ?_
  · cases row.incarnation.agreed.sack <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair, agreed_eta]
  unfold withOptions
  split
  · exact swap_bind _ (fun row1 reply =>
      if crossed then
        (do
          let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
          ok (reply, row2))
      else ok (reply, row1))
  · -- The plain path: `arrive_open` on an ESTABLISHED row, `arrive_open_general`
    -- otherwise, which on such a row is `arrive_open`.
    have kept (state : conn.State) (same : row.incarnation.state = state) :
        ({ row with incarnation := { row.incarnation with
            state := state
            agreed := { row.incarnation.agreed with
              sack := row.incarnation.agreed.sack
              ecn := row.incarnation.agreed.ecn } } } : conn.Conn B E) = row := by
      rw [← same]
    cases hst : row.incarnation.state <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, kept _ hst]
    case Established =>
      exact swap_bind _ (fun row1 reply =>
        if crossed then
          (do
            let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
            ok (reply, row2))
        else ok (reply, row1))
    all_goals
      rw [← arrive_open_eq_general_of_not_established iR iM eR eM row seg bytes
        (fun same => by rw [hst] at same; cases same)]
      exact swap_bind _ (fun row1 reply =>
        if crossed then
          (do
            let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
            ok (reply, row2))
        else ok (reply, row1))

/-- An arrival that reaches the ordinary open-row receive path. -/
theorem arrive_open_with_open_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) {answer : Option Bool} {crossed : Bool}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
    (keep : timeWaitSynDiscard row seg answer = false)
    (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok crossed) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers =
      (do
        let (reply, row1) ←
          if withOptions row decoded seg ce then
            arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes decoded.options.sack
              decoded.options.sack_len ce
          else arrive.Conn.arrive_open iR iM eR eM row seg bytes
        if crossed then
          let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
          ok (reply, row2)
        else ok (reply, row1)) := by
  rw [arrive_open_with_eq iR iM eR eM row decoded seg bytes ce twOffers fresh crossing, keep]
  rfl

/-- The TIME-WAIT discard guard preserves the row and produces no reply. -/
theorem arrive_open_with_discard_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) {answer : Option Bool}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
    (discard : timeWaitSynDiscard row seg answer = true) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers =
      ok (arrive.Reply.None, row) := by
  rw [arrive_open_with_eq iR iM eR eM row decoded seg bytes ce twOffers fresh
    (crossing_awaited_read iR iM eR eM row), discard]
  rfl

/-- The open-row arrival: with the decoded SACK blocks and the CE mark, or
plain `arrive_open`. -/
inductive ArriveOpenWithPath (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ce : Bool) : arrive.Reply → conn.Conn B E → Prop
  | options {reply : arrive.Reply} {row' : conn.Conn B E}
      (pick : withOptions row decoded seg ce = true)
      (general : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes decoded.options.sack
        decoded.options.sack_len ce = ok (reply, row')) :
      ArriveOpenWithPath row decoded seg bytes ce reply row'
  | plain {reply : arrive.Reply} {row' : conn.Conn B E}
      (pick : withOptions row decoded seg ce = false)
      (open_ : arrive.Conn.arrive_open iR iM eR eM row seg bytes = ok (reply, row')) :
      ArriveOpenWithPath row decoded seg bytes ce reply row'

/-- A run of `arrive_open_with`. -/
inductive ArriveOpenWithRun (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ce twOffers : Bool) :
    arrive.Reply → conn.Conn B E → Prop
  /-- The open-row arrival, then the crossed SYN,ACK it awaited. -/
  | crossed {answer : Option Bool} {reply : arrive.Reply} {row1 row' : conn.Conn B E}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
      (keep : timeWaitSynDiscard row seg answer = false)
      (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok true)
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row1)
      (synAck : arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg = ok row') :
      ArriveOpenWithRun row decoded seg bytes ce twOffers reply row'
  /-- The open-row arrival, with no crossed SYN,ACK awaited. -/
  | opened {answer : Option Bool} {reply : arrive.Reply} {row' : conn.Conn B E}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
      (keep : timeWaitSynDiscard row seg answer = false)
      (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok false)
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row') :
      ArriveOpenWithRun row decoded seg bytes ce twOffers reply row'
  /-- The TIME-WAIT donor discards the SYN before the ordinary receive. -/
  | discarded {answer : Option Bool}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
      (discard : timeWaitSynDiscard row seg answer = true) :
      ArriveOpenWithRun row decoded seg bytes ce twOffers arrive.Reply.None row

private theorem path_eq {row : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {bytes : Slice U8} {ce : Bool} {reply : arrive.Reply} {row' : conn.Conn B E} :
    (if withOptions row decoded seg ce then
        arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes decoded.options.sack
          decoded.options.sack_len ce
      else arrive.Conn.arrive_open iR iM eR eM row seg bytes) = ok (reply, row') ↔
      ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row' := by
  constructor
  · intro h
    cases pick : withOptions row decoded seg ce
    · rw [pick] at h
      exact .plain pick h
    · rw [pick] at h
      exact .options pick h
  · intro path
    match path with
    | .options (pick := pick) (general := general) => rw [pick]; exact general
    | .plain (pick := pick) (open_ := open_) => rw [pick]; exact open_

theorem arrive_open_with_to_run {row : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {ce twOffers : Bool} {reply : arrive.Reply} {row' : conn.Conn B E}
    (h : arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, row')) :
    ArriveOpenWithRun iR iM eR eM row decoded seg bytes ce twOffers reply row' := by
  obtain ⟨answer, fresh⟩ :
      ∃ answer, arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer := by
    have whole := h
    unfold arrive.Conn.arrive_open_with at whole
    obtain ⟨answer, fresh, -⟩ := Library.bind_ok_inv whole
    exact ⟨answer, fresh⟩
  have crossing := crossing_awaited_read iR iM eR eM row
  let crossed := match row.incarnation.state, row.incarnation.send_cold.crossing with
    | .SynReceived, .Awaited => true
    | _, _ => false
  have crossingRead : arrive.Conn.crossing_awaited iR iM eR eM row = ok crossed := crossing
  cases discard : timeWaitSynDiscard row seg answer
  · rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ce twOffers fresh discard crossingRead] at h
    obtain ⟨⟨reply1, row1⟩, path, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have path' := (path_eq iR iM eR eM).mp path
    by_cases awaits : crossed = true
    · simp only [awaits, ↓reduceIte] at h
      obtain ⟨row2, synAck, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .crossed fresh discard (crossingRead.trans (congrArg ok awaits)) path' synAck
    · have quiet := Bool.eq_false_iff.mpr awaits
      simp only [quiet, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .opened fresh discard (crossingRead.trans (congrArg ok quiet)) path'
  · rw [arrive_open_with_discard_eq iR iM eR eM row decoded seg bytes ce twOffers fresh discard] at h
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact .discarded fresh discard

theorem arrive_open_with_of_run {row : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {ce twOffers : Bool} {reply : arrive.Reply} {row' : conn.Conn B E}
    (run : ArriveOpenWithRun iR iM eR eM row decoded seg bytes ce twOffers reply row') :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, row') := by
  match run with
  | .crossed (fresh := fresh) (keep := keep) (crossing := crossing) (path := path) (synAck := synAck) =>
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ce twOffers fresh keep crossing,
      (path_eq iR iM eR eM).mpr path, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte, synAck, bind_ok]
  | .opened (fresh := fresh) (keep := keep) (crossing := crossing) (path := path) =>
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ce twOffers fresh keep crossing,
      (path_eq iR iM eR eM).mpr path, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | .discarded (fresh := fresh) (discard := discard) =>
    exact arrive_open_with_discard_eq iR iM eR eM row decoded seg bytes ce twOffers fresh discard

/-- The effect lemma of `Conn::arrive_open_with`. -/
theorem arrive_open_with_effect (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) (reply : arrive.Reply) (row' : conn.Conn B E) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, row') ↔
      ArriveOpenWithRun iR iM eR eM row decoded seg bytes ce twOffers reply row' :=
  ⟨arrive_open_with_to_run iR iM eR eM, arrive_open_with_of_run iR iM eR eM⟩

end TcpEffect
