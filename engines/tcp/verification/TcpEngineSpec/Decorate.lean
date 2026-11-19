import TcpEngineSpec

/-!
# `decorate` in three steps

`TcpSpec.decorate` (RFC 7323, RFC 2018, RFC 3168, RFC 9293 section 3.8.5)
writes, in order: the acknowledgment and window, the timestamp option, the
SACK option, then the ECE, CWR and URG flags with the urgent pointer. The
engine does the same in three functions (`rules::decorate_ack`,
`decorate_sack`, `decorate_flags`). This file names the three steps and
proves that `decorate` is their composition (`decorate_split`), so each
engine function is proved against its own step.

Each later step reads only what the earlier ones leave alone: the flags,
the sequence number and the text.
-/

namespace TcpSpec

/-- RFC 9293 section 3.10.7.4: the current acknowledgment and window on a
segment with ACK and without RST (`decorate`'s first step). -/
def decorateHeader (t : Tcb) (p : Segment) : Segment :=
  if p.ack.isSome && !p.rst then
    { p with header := { p.header with
      ack := wireSeq t.rcvNext,
      window := UInt16.ofNat (if p.syn then min 65535 t.rcvWindow else advertised t) } } else p

/-- RFC 7323 sections 3.2 and 4.3: the timestamp option (`decorate`'s
second step). -/
def decorateStamp (t : Tcb) (p : Segment) : Segment :=
  let ts := t.timestampsActive || (p.syn && !p.ack.isSome && t.timestampsEnabled)
  { p with options := if p.rst && p.timestamps.isSome then p.options else if ts then
      (p.options.filter (fun o => match o with | .timestamps _ _ => false | _ => true)) ++
        [.timestamps (timestamp t) (if p.ack.isSome then (t.tsRecent.map (·.1)).getD 0 else 0)]
    else p.options }

/-- The acknowledgment, window and timestamp option (`rules::decorate_ack`). -/
def decorateAck (t : Tcb) (p : Segment) : Segment :=
  decorateStamp t (decorateHeader t p)

/-- RFC 2018 sections 2 to 4: SACK-permitted on a SYN, or the SACK blocks on
an ACK (`rules::decorate_sack`). -/
def decorateSack (t : Tcb) (p : Segment) : Segment :=
  let blocks := reportBlocks t (!p.data.isEmpty)
  { p with options := if p.syn && t.sackEnabled then p.options ++ [.sackPermitted]
      else if !p.rst && !blocks.isEmpty && p.ack.isSome then
        p.options ++ [.sack (blocks.map (fun b => ⟨wireSeq b.1, wireSeq b.2⟩))] else p.options }

/-- RFC 3168 section 6.1 and RFC 9293 section 3.8.5: the ECE, CWR and URG
flags and the urgent pointer (`rules::decorate_flags`). -/
def decorateFlags (before t : Tcb) (p : Segment) : Segment :=
  let ece := if p.syn then
      if p.ack.isSome then t.ecnActive else t.ecnEnabled
    else !p.rst && t.ecnActive && t.echoCe
  let cwr := if p.syn then !p.ack.isSome && t.ecnEnabled
    else t.ecnActive && t.cwrPending && newData before t p
  let up := if p.syn || p.rst then none else urgentField t (liftSeq t.sndNext p.seq)
  { p with header := { p.header with
    urgent := UInt16.ofNat (up.getD 0),
    flags := { p.header.flags with ece, cwr, urg := up.isSome } } }

/-- `decorate` is the three steps in order. -/
theorem decorate_split (before t : Tcb) (p : Segment) :
    decorate before t p = decorateFlags before t (decorateSack t (decorateAck t p)) := by
  unfold decorate decorateFlags decorateSack decorateAck decorateStamp decorateHeader
  by_cases h : (p.ack.isSome && !p.rst) = true
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

end TcpSpec
