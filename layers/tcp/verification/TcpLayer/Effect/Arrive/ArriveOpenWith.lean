import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.Has

/-! # `Conn::arrive_open_with`, the one place proofs read it

`arrive_open_with` takes a segment on an open row with its decoded options,
its CE mark, the endpoints and the clock. It first asks
`time_wait_syn_freshness` whether the segment is a SYN that may reopen a
TIME-WAIT row:

* fresh: the row is reopened (`reopen_from_time_wait`); a reopened row with
  no send MSS is reset (`reset`) and answers a reset (`reset_for`), else it
  answers nothing;
* stale: nothing is answered and the row is kept;
* neither: the arrival runs on the open row. With SACK agreed, SACK blocks and
  ACK on the segment, or ECN agreed and a CE mark (`withOptions`), it runs
  `arrive_open_general_with` with the decoded SACK blocks and the CE mark;
  else `arrive_open`. On a SYN-RECEIVED row awaiting a crossed SYN,ACK
  (`crossing_awaited`), the row then takes it (`crossing_syn_ack`).

`arrive_open_with_effect` states a run as `ArriveOpenWithRun`, and
`arrive_open_with_open_eq`, `arrive_open_with_fresh_eq` and
`arrive_open_with_stale_eq` state each case over the whole `Result`. They
are the only proofs that unfold `arrive.Conn.arrive_open_with`.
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

theorem swap_bind {α β γ : Type} (run : Result (α × β))
    (k : β × α → Result γ) :
    (do
      let v ← run
      let pair ← match v with | (first, second) => ok (second, first)
      k pair) =
    (do
      let (first, second) ← run
      k (second, first)) := by
  refine congrArg (fun f => Std.bind run f) (funext fun value => ?_)
  cases value
  simp only [bind_ok, uncurry_apply_pair]

/-- A segment that reopens no TIME-WAIT row: the open-row arrival, then the
crossed SYN,ACK when one is awaited. -/
theorem arrive_open_with_open_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64) {crossed : Bool}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok none)
    (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok crossed) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ends ce now =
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
  unfold arrive.Conn.arrive_open_with arrive.Conn.arrive_open_with_mtu
  rw [fresh, bind_ok]
  simp only [crossing, bind_ok, TcpLayerHas.has_eq]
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
    simpa only [bind_tc_eq, Std.bind_assoc] using (swap_bind _ (fun pair : conn.Conn B E × arrive.Reply =>
      let (row1, reply) := pair
      if crossed then
        (do
          let row2 ← arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg
          ok (reply, row2))
      else ok (reply, row1)))

/-- A SYN that may reopen the TIME-WAIT row: reopened, and reset when the
reopened row has no send MSS. -/
theorem arrive_open_with_fresh_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64)
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok (some true)) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ends ce now =
      (do
        let reopened ← arrive.Conn.reopen_from_time_wait iR iM eR eM row decoded seg ends now
        if reopened.incarnation.agreed.send_mss = 0#u64 then
          let cleared ← arrive.Conn.reset iR iM eR eM reopened
          let reply ← arrive.reset_for seg
          ok (reply, cleared)
        else ok (arrive.Reply.None, reopened)) := by
  unfold arrive.Conn.arrive_open_with arrive.Conn.arrive_open_with_mtu
  simp only [fresh, bind_ok, ↓reduceIte]

/-- A stale SYN in the TIME-WAIT reuse scope: nothing answered, the row kept. -/
theorem arrive_open_with_stale_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64)
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok (some false)) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ends ce now =
      ok (arrive.Reply.None, row) := by
  unfold arrive.Conn.arrive_open_with arrive.Conn.arrive_open_with_mtu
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
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64) :
    arrive.Reply → conn.Conn B E → Prop
  /-- The open-row arrival, then the crossed SYN,ACK it awaited. -/
  | crossed {reply : arrive.Reply} {row1 row' : conn.Conn B E}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok none)
      (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok true)
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row1)
      (synAck : arrive.Conn.crossing_syn_ack iR iM eR eM row1 seg = ok row') :
      ArriveOpenWithRun row decoded seg bytes ends ce now reply row'
  /-- The open-row arrival, with no crossed SYN,ACK awaited. -/
  | opened {reply : arrive.Reply} {row' : conn.Conn B E}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok none)
      (crossing : arrive.Conn.crossing_awaited iR iM eR eM row = ok false)
      (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply row') :
      ArriveOpenWithRun row decoded seg bytes ends ce now reply row'
  /-- A fresh SYN reopens the TIME-WAIT row, which has a send MSS. -/
  | reopened {row1 : conn.Conn B E}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok (some true))
      (reopen : arrive.Conn.reopen_from_time_wait iR iM eR eM row decoded seg ends now = ok row1)
      (mss : row1.incarnation.agreed.send_mss ≠ 0#u64) :
      ArriveOpenWithRun row decoded seg bytes ends ce now arrive.Reply.None row1
  /-- A fresh SYN reopens the TIME-WAIT row with no send MSS: reset, answering a reset. -/
  | refused {row1 row2 : conn.Conn B E} {reply : arrive.Reply}
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok (some true))
      (reopen : arrive.Conn.reopen_from_time_wait iR iM eR eM row decoded seg ends now = ok row1)
      (zero : row1.incarnation.agreed.send_mss = 0#u64)
      (reset : arrive.Conn.reset iR iM eR eM row1 = ok row2)
      (resetFor : arrive.reset_for seg = ok reply) :
      ArriveOpenWithRun row decoded seg bytes ends ce now reply row2
  /-- A stale SYN in the reuse scope: nothing answered, the row kept. -/
  | stale (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok (some false)) :
      ArriveOpenWithRun row decoded seg bytes ends ce now arrive.Reply.None row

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
    {ends : conn.Ends} {ce : Bool} {now : U64} {reply : arrive.Reply} {row' : conn.Conn B E}
    (h : arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ends ce now = ok (reply, row')) :
    ArriveOpenWithRun iR iM eR eM row decoded seg bytes ends ce now reply row' := by
  obtain ⟨answer, fresh⟩ :
      ∃ answer, arrive.Conn.time_wait_syn_freshness iR iM eR eM row seg = ok answer := by
    have whole := h
    unfold arrive.Conn.arrive_open_with arrive.Conn.arrive_open_with_mtu at whole
    obtain ⟨answer, fresh, -⟩ := Library.bind_ok_inv whole
    exact ⟨answer, fresh⟩
  rcases answer with _ | _ | _
  · obtain ⟨crossed, crossing⟩ :
        ∃ crossed, arrive.Conn.crossing_awaited iR iM eR eM row = ok crossed := by
      have whole := h
      unfold arrive.Conn.arrive_open_with arrive.Conn.arrive_open_with_mtu at whole
      rw [fresh, bind_ok] at whole
      obtain ⟨crossed, crossing, -⟩ := Library.bind_ok_inv whole
      exact ⟨crossed, crossing⟩
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ends ce now fresh crossing] at h
    obtain ⟨⟨reply1, row1⟩, path, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have path' := (path_eq iR iM eR eM).mp path
    cases crossed
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .opened fresh crossing path'
    · simp only [↓reduceIte] at h
      obtain ⟨row2, synAck, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .crossed fresh crossing path' synAck
  · rw [arrive_open_with_stale_eq iR iM eR eM row decoded seg bytes ends ce now fresh] at h
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact .stale fresh
  · rw [arrive_open_with_fresh_eq iR iM eR eM row decoded seg bytes ends ce now fresh] at h
    obtain ⟨row1, reopen, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i zero
      obtain ⟨row2, reset, h⟩ := Library.bind_ok_inv h
      obtain ⟨reply1, resetFor, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .refused fresh reopen zero reset resetFor
    · rename_i mss
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact .reopened fresh reopen mss

theorem arrive_open_with_of_run {row : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {ends : conn.Ends} {ce : Bool} {now : U64} {reply : arrive.Reply} {row' : conn.Conn B E}
    (run : ArriveOpenWithRun iR iM eR eM row decoded seg bytes ends ce now reply row') :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ends ce now = ok (reply, row') := by
  match run with
  | .crossed (fresh := fresh) (crossing := crossing) (path := path) (synAck := synAck) =>
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ends ce now fresh crossing,
      (path_eq iR iM eR eM).mpr path, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte, synAck, bind_ok]
  | .opened (fresh := fresh) (crossing := crossing) (path := path) =>
    rw [arrive_open_with_open_eq iR iM eR eM row decoded seg bytes ends ce now fresh crossing,
      (path_eq iR iM eR eM).mpr path, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | .reopened (fresh := fresh) (reopen := reopen) (mss := mss) =>
    rw [arrive_open_with_fresh_eq iR iM eR eM row decoded seg bytes ends ce now fresh, reopen,
      bind_ok]
    simp only [mss, ↓reduceIte]
  | .refused (fresh := fresh) (reopen := reopen) (zero := zero) (reset := reset)
      (resetFor := resetFor) =>
    rw [arrive_open_with_fresh_eq iR iM eR eM row decoded seg bytes ends ce now fresh, reopen,
      bind_ok]
    simp only [zero, ↓reduceIte, reset, resetFor, bind_ok]
  | .stale (fresh := fresh) =>
    exact arrive_open_with_stale_eq iR iM eR eM row decoded seg bytes ends ce now fresh

/-- The effect lemma of `Conn::arrive_open_with`. -/
theorem arrive_open_with_effect (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64) (reply : arrive.Reply) (row' : conn.Conn B E) :
    arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ends ce now = ok (reply, row') ↔
      ArriveOpenWithRun iR iM eR eM row decoded seg bytes ends ce now reply row' :=
  ⟨arrive_open_with_to_run iR iM eR eM, arrive_open_with_of_run iR iM eR eM⟩

end TcpEffect
