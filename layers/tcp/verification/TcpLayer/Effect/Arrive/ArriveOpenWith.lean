import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.Has

/-! # `Conn::arrive_open_with`, the one place proofs read it

`arrive_open_with` takes a segment on an open row with its decoded options,
its CE mark, and whether a listener would offer timestamps. It first asks
`time_wait_syn_freshness` whether the segment is a SYN in the TIME-WAIT reuse
scope:

* stale (`some false`): nothing is answered and the row is kept;
* otherwise: the arrival runs on the open row. With SACK agreed, SACK blocks and
  ACK on the segment, or ECN agreed and a CE mark (`withOptions`), it runs
  `arrive_open_general_with` with the decoded SACK blocks and the CE mark;
  else `arrive_open`. On a SYN-RECEIVED row awaiting a crossed SYN,ACK
  (`crossing_awaited`), the row then takes it (`crossing_syn_ack`).

`arrive_open_with_effect` states a run as `ArriveOpenWithRun`, and
`arrive_open_with_open_eq` and `arrive_open_with_stale_eq` state each case over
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
    simp [state, cross]

/-- A segment that is not a stale SYN in TIME-WAIT: the open-row arrival, then
the crossed SYN,ACK when one is awaited. -/
theorem arrive_open_with_open_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) {answer : Option Bool} {crossed : Bool}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
    (notStale : answer ≠ some false)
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
  unfold arrive.Conn.arrive_open_with
  rw [fresh, bind_ok]
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok false)).trans ?_
  · cases answer with
    | none => rfl
    | some b1 => cases b1 with
      | false => exact absurd rfl notStale
      | true => rfl
  rw [bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, crossing, TcpLayerHas.has_eq, bind_ok]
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
  split <;>
    exact swap_bind _ (fun row1 reply =>
      if crossed then
        (do
          let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
          ok (reply, row2))
      else ok (reply, row1))

/-- A stale SYN in the TIME-WAIT reuse scope: nothing answered, the row kept. -/
theorem arrive_open_with_stale_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool)
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok (some false)) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers =
      ok (arrive.Reply.None, row) := by
  unfold arrive.Conn.arrive_open_with
  simp only [fresh, bind_ok, Bool.false_eq_true, ↓reduceIte]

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
      (notStale : answer ≠ some false)
      (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok true)
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row1)
      (synAck : arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg = ok row') :
      ArriveOpenWithRun row decoded seg bytes ce twOffers reply row'
  /-- The open-row arrival, with no crossed SYN,ACK awaited. -/
  | opened {answer : Option Bool} {reply : arrive.Reply} {row' : conn.Conn B E}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok answer)
      (notStale : answer ≠ some false)
      (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok false)
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row') :
      ArriveOpenWithRun row decoded seg bytes ce twOffers reply row'
  /-- A stale SYN in the reuse scope: nothing answered, the row kept. -/
  | stale (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg twOffers = ok (some false)) :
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
  by_cases hstale : answer = some false
  · subst hstale
    rw [arrive_open_with_stale_eq iR iM eR eM row decoded seg bytes ce twOffers fresh] at h
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact .stale fresh
  · obtain ⟨crossed, crossing⟩ :
        ∃ crossed, arrive.Conn.crossing_awaited iR iM eR eM row = ok crossed := by
      have whole := h
      unfold arrive.Conn.arrive_open_with at whole
      rw [fresh, bind_ok] at whole
      obtain ⟨b, hb, whole⟩ := Library.bind_ok_inv whole
      have hbf : b = false := by
        cases answer with
        | none => cases Library.ok_inj hb; rfl
        | some b1 =>
          cases b1 with
          | false => exact absurd rfl hstale
          | true => cases Library.ok_inj hb; rfl
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte] at whole
      obtain ⟨crossed, crossing, -⟩ := Library.bind_ok_inv whole
      exact ⟨crossed, crossing⟩
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ce twOffers fresh hstale crossing] at h
    obtain ⟨⟨reply1, row1⟩, path, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have path' := (path_eq iR iM eR eM).mp path
    cases crossed
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .opened fresh hstale crossing path'
    · simp only [↓reduceIte] at h
      obtain ⟨row2, synAck, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .crossed fresh hstale crossing path' synAck

theorem arrive_open_with_of_run {row : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {ce twOffers : Bool} {reply : arrive.Reply} {row' : conn.Conn B E}
    (run : ArriveOpenWithRun iR iM eR eM row decoded seg bytes ce twOffers reply row') :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, row') := by
  match run with
  | .crossed (fresh := fresh) (notStale := notStale) (crossing := crossing) (path := path) (synAck := synAck) =>
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ce twOffers fresh notStale crossing,
      (path_eq iR iM eR eM).mpr path, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte, synAck, bind_ok]
  | .opened (fresh := fresh) (notStale := notStale) (crossing := crossing) (path := path) =>
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ce twOffers fresh notStale crossing,
      (path_eq iR iM eR eM).mpr path, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | .stale (fresh := fresh) =>
    exact arrive_open_with_stale_eq iR iM eR eM row decoded seg bytes ce twOffers fresh

/-- The effect lemma of `Conn::arrive_open_with`. -/
theorem arrive_open_with_effect (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) (reply : arrive.Reply) (row' : conn.Conn B E) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, row') ↔
      ArriveOpenWithRun iR iM eR eM row decoded seg bytes ce twOffers reply row' :=
  ⟨arrive_open_with_to_run iR iM eR eM, arrive_open_with_of_run iR iM eR eM⟩

end TcpEffect
