import IpTrace.Decide

namespace IpTrace
open FictionetSpec.Ip

/-- The clause of `PacketOk` a packet breaks. -/
inductive Failure where
  | notIpv4
  | headerOptions
  | truncated
  | badVersion
  | badIhl
  | badChecksum
  | badTotalLength
  | reservedFlag
  | fragmentMisaligned
  /-- Sent: octets beyond Total Length. -/
  | trailingOctets
  /-- Sent: the checksum field is not the one RFC 791 3.1 computes. -/
  | checksumField
  | noMeaning
  /-- Sent: an option `Ipv4Encodes` rules out. -/
  | option
  /-- Sent: `Ipv4HostMaySend` fails. -/
  | hostMayNotSend
  /-- Received: `Ipv4HostAccepts` fails. -/
  | hostMustDiscard
deriving DecidableEq, Repr

/-- Every failing clause of one packet. -/
def explain (c : Capture) (p : Packet) : List Failure :=
  let b := p.bytes
  if ¬ (b.length ≥ 1 ∧ v4Version b = 4) then [.notIpv4]
  else if v4Ihl b ≠ 5 then [.headerOptions]
  else
    let fixed := [
      (Failure.truncated, decide (b.length < 20 ∨ (v4Ihl b ≥ 5 ∧ b.length < v4HeaderLen b) ∨
        (b.length ≥ 20 ∧ b.length < v4TotalLength b))),
      (.badVersion, decide (b.length ≥ 1 ∧ v4Version b ≠ 4)),
      (.badIhl, decide (b.length ≥ 1 ∧ v4Ihl b < 5)),
      (.badChecksum, decide (b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ b.length ≥ v4HeaderLen b ∧
        ¬ ChecksumVerifies (b.take (v4HeaderLen b)))),
      (.badTotalLength, decide (V4HeaderTrusted b ∧ v4TotalLength b < v4HeaderLen b)),
      (.reservedFlag, decide (V4HeaderTrusted b ∧ v4ReservedFlag b = true)),
      (.fragmentMisaligned, decide (V4HeaderTrusted b ∧ v4TotalLength b ≥ v4HeaderLen b ∧
        v4MF b = true ∧ (v4TotalLength b - v4HeaderLen b) % 8 ≠ 0))]
    let broken := fixed.filterMap fun (f, bad) => if bad then some f else none
    let rest :=
      if p.outgoing then
        (if b.length = v4TotalLength b then [] else [Failure.trailingOctets]) ++
        (if b.take (v4HeaderLen b) = withChecksum (b.take (v4HeaderLen b)) 10 then []
          else [.checksumField]) ++
        match ipv4Meaning b true with
        | none => [.noMeaning]
        | some d =>
          (if decide (∀ o ∈ d.header.options, OptAllowed o) then [] else [.option]) ++
          (if decide (Ipv4HostMaySend (hostConfig c) false true false d) then []
            else [.hostMayNotSend])
      else
        match ipv4Meaning b with
        | none => [.noMeaning]
        | some d =>
          if decide (Ipv4HostAccepts (hostConfig c) true d) then [] else [.hostMustDiscard]
    broken ++ rest

/-- The capture's verdict as tools/ip_to_lean.py reads it: `conforms`,
`violates:<first violating index>`, or `unchecked`. -/
def verdictToken (c : Capture) : String :=
  match (problems c).find? (fun x => x.2 == .violates) with
  | some (j, _) => s!"violates:{j}"
  | none => if problems c = [] then "conforms" else "unchecked"

/-- Each packet not decided conforming, with every clause it breaks. -/
def failures (c : Capture) : List (Nat × List Failure) :=
  (problems c).map fun (i, _) => (i, (c.packets[i]?.map (explain c)).getD [])

end IpTrace
