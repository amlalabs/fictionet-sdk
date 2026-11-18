import H2Trace.Run

/-!
# Where a rejected HTTP/2 capture leaves the spec

`firstFailure` walks a capture as `check` does and reports the first
observation the checker cannot take, with the spec's own account of why:
the `SendRule`s `sendViolations` lists for a sent frame, or the mandatory
`Violation`s `receiveViolationsAt` lists for a received frame under each
settings snapshot the peer may hold. It is a report; the verdict is the
theorem about `check`.
-/

namespace H2Trace
open Http2

inductive Failure where
  /-- The octets are not exactly one frame the spec's decoder reads. -/
  | notAFrame
  /-- A sent frame's octets are not the spec's encoding of its frame. -/
  | notTheEncoding
  /-- `sendViolations` for a sent frame. -/
  | sendRules (rules : List SendRule)
  /-- `SendCompressionValid` fails for a sent field block. -/
  | compression
  /-- The connection is closed, or (server side) the magic has not come. -/
  | notReceiving
  /-- The mandatory violations of a received frame, per settings snapshot. -/
  | receiveRules (perView : List (List Violation))
  /-- A received frame on a cut-off stream breaks a connection-level rule. -/
  | discardRules (perView : List (List Violation))
deriving DecidableEq, Repr

def firstFailure : Conn → List Obs → Nat → Option (Nat × Failure)
  | _, [], _ => none
  | c, .sent bs :: rest, i =>
    match frameOf bs with
    | none => some (i, .notAFrame)
    | some f =>
      if encode f ≠ bs then some (i, .notTheEncoding)
      else if sendViolations c f ≠ [] then some (i, .sendRules (sendViolations c f))
      else if !compressionOk c f (laterFragments f.streamId rest) then some (i, .compression)
      else firstFailure (c.afterSend f) rest (i + 1)
  | c, .received bs :: rest, i =>
    match parseHeader bs, frameOf bs with
    | some (h, p), some f =>
      let r := acceptance c h f
      if c.closed || !c.magicReceived then some (i, .notReceiving)
      else if recvOk c bs h p r then
        firstFailure (((c.observeSettings rfcHpackDecoder env₀ h p r).afterRecv h p r).sendAll [])
          rest (i + 1)
      else match r with
        | .discard => some (i, .discardRules (c.localViews.map fun view =>
            (frameLevelViolations rfcHpackDecoder c h p (some view)).filter
              (fun v => v.mandatory && v.scope == .connection)))
        | _ => some (i, .receiveRules (c.localViews.map fun view =>
            (receiveViolationsAt rfcHpackDecoder env₀ c h p view).filter (·.mandatory)))
    | _, _ => some (i, .notAFrame)

end H2Trace
