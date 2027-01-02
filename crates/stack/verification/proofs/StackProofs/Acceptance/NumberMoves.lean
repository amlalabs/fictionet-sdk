import StackProofs.Acceptance.OnePair

/-! # No host may use one initial sequence number again

A host dials, its SYN goes, and it dials the same port of the same peer once more. Whatever keyed function gives the host its numbers,
the clock moved on between the two (RFC 9293 3.4.1, MUST-8). So a stack whose clock stands still is refused in every such run: its
records are not `OnRecord`. `OnePairRun/RedialHost.lean` is a log with two such connections. -/

open fictionet_core fictionet_stack
open Machines.Streams (Side)
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept.OnePair

/-- After `before`, the connection `c` of the record `nm` sent its first SYN, `x`. It is not one opened anew from TIME-WAIT, whose
number goes on from the old one's (RFC 9293 3.6.1, MAY-2), nor one of a SYN cookie. -/
structure FirstSyn {M : Type} (log : List (HostEv M)) (cs : Nat → List (Inc M)) (nm : Nat) (c : Inc M) (before : List (Entry M)) (x : Tx) :
    Prop where
  named : nm ∈ names log
  has : c ∈ cs nm
  fresh : c.start.isReopened = false
  notHanded : hostHandedOff log cs nm c = false
  noCookie : c.own.any Ev.isRebuilt = false
  sent : ∃ more, (before, .sent x more) ∈ prefixes (entries c.log)
  syn : x.seg.header.flags.syn = true
  unsent : (sndState c.agreed (proj before)).iss = none

section Reading

variable {M Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv M)}
  {cs : Nat → List (Inc M)} {cookies : Option Cookie.Tag}

/-- The number of a first SYN is the clock's at a microsecond from the creation to the SYN, and the host's keyed part. -/
theorem FirstSyn.number (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} {c : Inc M} {before : List (Entry M)} {x : Tx}
    (first : FirstSyn log cs nm c before x) :
    ∃ net, network c.pair = some net ∧ ∃ made ∈ before, made.creates = true ∧ ∃ chosen, made.time ≤ chosen / 1000 ∧
      chosen / 1000 ≤ x.t ∧ x.seg.header.seq = UInt32.ofNat ((cfgOf secret).host.isnClock chosen +
        (cfgOf secret).host.isnOffset net x.seg.header.srcPort x.seg.header.dstPort) := by
  obtain ⟨more, sent⟩ := first.sent
  obtain ⟨net, is, _, trace⟩ := (reads.1 _ first.named).incOk c first.has
  exact ⟨net, is, trace.isnClockDrivenOk first.notHanded first.noCookie first.fresh _ sent first.syn first.unsent⟩

/-- **The second SYN has another number** on a clock that counts every 4 microseconds, if the second connection was made in a later
millisecond than the first SYN went, and its SYN went before the clock came round (4.77 hours). -/
theorem FirstSyn.number_moves (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {origin : Nat}
    (clock : ∀ m, (cfgOf secret).host.isnClock m = m / 4 + origin) {nm₁ nm₂ : Nat} {c₁ c₂ : Inc M} {before₁ before₂ : List (Entry M)}
    {x₁ x₂ : Tx} (first : FirstSyn log cs nm₁ c₁ before₁ x₁) (second : FirstSyn log cs nm₂ c₂ before₂ x₂)
    (ends : c₁.pair = c₂.pair ∧ x₁.seg.header.srcPort = x₂.seg.header.srcPort ∧ x₁.seg.header.dstPort = x₂.seg.header.dstPort)
    (later : ∀ made ∈ before₂, made.creates = true → x₁.t < made.time)
    (soon : ∀ made ∈ before₁, made.creates = true → x₂.t < made.time + 17179869) :
    x₁.seg.header.seq ≠ x₂.seg.header.seq := by
  obtain ⟨net, is₁, made₁, in₁, creates₁, t₁, after₁, by₁, number₁⟩ := first.number reads
  obtain ⟨_, is₂, made₂, in₂, creates₂, t₂, after₂, by₂, number₂⟩ := second.number reads
  obtain rfl := Option.some.inj (is₁.symm.trans (ends.1 ▸ is₂))
  have later := later _ in₂ creates₂
  have soon := soon _ in₁ creates₁
  have ticks : t₁ / 4 < t₂ / 4 ∧ t₂ / 4 < t₁ / 4 + 4294967296 := by omega
  rw [number₁, number₂, ends.2.1, ends.2.2, clock, clock]
  intro same
  have same := congrArg UInt32.toNat same
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at same
  omega

end Reading

/-- **On the records of a host that the statement allows, the second SYN has another number.** -/
theorem OnRecord.number_moves {o : Offsets} {shows : ∀ p, Shows p} {run : Run} {e : Side} {ran : Ran shows (callsOf run e)} {host : Host}
    (on : OnRecord o run e ran host) {nm₁ nm₂ : Nat} {c₁ c₂ : Inc fictionet_interface_datagrams.IcmpMessage}
    {before₁ before₂ : List (Entry fictionet_interface_datagrams.IcmpMessage)} {x₁ x₂ : Tx}
    (first : FirstSyn (host.tcp run.length) host.conns nm₁ c₁ before₁ x₁)
    (second : FirstSyn (host.tcp run.length) host.conns nm₂ c₂ before₂ x₂)
    (ends : c₁.pair = c₂.pair ∧ x₁.seg.header.srcPort = x₂.seg.header.srcPort ∧ x₁.seg.header.dstPort = x₂.seg.header.dstPort)
    (later : ∀ made ∈ before₂, made.creates = true → x₁.t < made.time)
    (soon : ∀ made ∈ before₁, made.creates = true → x₂.t < made.time + 17179869) :
    x₁.seg.header.seq ≠ x₂.seg.header.seq :=
  first.number_moves on.reads (origin := 0) (fun _ => rfl) second ends later soon

end StackAccept.OnePair

#print axioms StackAccept.OnePair.OnRecord.number_moves
