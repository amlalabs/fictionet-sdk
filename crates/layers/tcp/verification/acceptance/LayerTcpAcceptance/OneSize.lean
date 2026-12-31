import LayerTcpAcceptance.SettleAnswers

/-! # With one size for all connections TCP's form is the one it was

`NamedConfig` lets each connection of a host have a receive buffer of its own, and `tcpForm` takes the size from the
connection's name. `OneSize.Allowed` is what `Allowed` was while a host had one `LocalConfig` for all its connections,
written out in full where the two texts differ. `OneSizeHolds.lean` proves that `tcpForm` allows the same logs
on a host whose rows all have a receive buffer of one size. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance.OneSize

variable {Message Secret : Type}

/-- `HostForm.HostReads` of a host with one configuration. -/
def HostReads (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) (cookies : Option Cookie.Tag) : Prop :=
  (∀ nm ∈ names log, RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm)
    (hostStaleOffer log cs nm) (hostHandedOff log cs nm)) ∧
    HostRules (cfgOf secret).mmsSAtOpen log cs (cfgOf secret).dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).mmsR, cfg.diffserv⟩)

/-- `HostCalls.UnmatchedIcmpOk` of a host with one configuration. -/
def UnmatchedIcmpOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (log : List (CallsEv Message)) (cookies : Option Cookie.Tag) : Prop :=
  ∀ i t e, log[i]? = some (.unmatchedIcmp t e) → e.protocol = 6 →
    ∀ p, icmpQuotedPair e = some p →
      ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (log.take i)) cs cookies →
        p ∉ (held cs (toHostLog (log.take i))).tcbs

/-- `HostCalls.hostChallengeAt` of a host with one configuration. -/
def hostChallengeAt (lcfg : LocalConfig) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) :
    HostEv Message → Option Nat
  | .conn nm x =>
    match x.ev with
    | .entry (.received y _) =>
      match current (cs nm) (subLog nm pre).length with
      | some (c, evs) => if challengeAnswered lcfg c.agreed (proj (entries evs)) y then some y.t else none
      | none => none
    | _ => none
  | _ => none

/-- `HostCalls.HostChallengeThrottleOk` of a host with one configuration. -/
def HostChallengeThrottleOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (log : List (CallsEv Message)) (cookies : Option Cookie.Tag) : Prop :=
  let hl := toHostLog log
  ∀ cs, HostReads cfgOf secret tolPpm cfg hl cs cookies →
    ∀ i nm x r m, hl[i]? = some (.conn nm x) → x.ev = .entry (.received r m) →
      r.d.hostThrottled = true →
      ∃ n ms, (cfgOf secret).hostChallengeLimit = some (n, ms) ∧
        n ≤ ((List.range i).filter fun j =>
          match hl[j]? with
          | some e =>
            match hostChallengeAt (cfgOf secret) cs (hl.take j) e with
            | some ty => decide (r.t < ty + ms)
            | none => false
          | none => false).length

/-- `HostCalls.lowersPath` of a host with one configuration. -/
def lowersPath (lcfg : LocalConfig) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat)
    (pair : Lookup.Pair Address) (limit : Nat) : Bool :=
  match current (cs nm) (subLog nm pre).length with
  | some (_, evs) =>
    decide (fixedHeaderLen + leastDeviceMss ≤ limit ∧
      limit < pathLimit (lcfg.pathVersion (pairVersion pair)) (proj (entries evs)))
  | none => false

/-- `HostCalls.sizeRefusalOk` of a host with one configuration. -/
def sizeRefusalOk (lcfg : LocalConfig) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) :
    CallsEv Message → Prop
  | .pathLimited nm pair _ limit _ _ _ => lowersPath lcfg cs pre nm pair limit = true
  | .unsentSeg nm pair _ _ (.tooLarge limit) lost => lost = true ∧ lowersPath lcfg cs pre nm pair limit = false
  | .unsentSeg _ _ _ _ reason false => reason = .refused .noRoute ∨ reason = .refused .arguments
  | _ => True

/-- `HostCalls.PathLimitOk` of a host with one configuration. -/
def PathLimitOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (log : List (CallsEv Message)) (cookies : Option Cookie.Tag) : Prop :=
  ∀ i x, log[i]? = some x →
    ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog (log.take i)) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog (log.take i)) x

/-- `HostCalls.ReleaseClosesOk` of a host with one configuration. -/
def ReleaseClosesOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (log : List (CallsEv Message)) (cookies : Option Cookie.Tag) : Prop :=
  ∀ i e t nm x, log[i]? = some e → toHostLog [e] = [.conn nm x] → x.ev = .entry (.user t .release) →
    let before := toHostLog (log.take i)
    ∀ cs, HostReads cfgOf secret tolPpm cfg before cs cookies →
      ∀ c evs, current (cs nm) (subLog nm before).length = some (c, evs) →
        connectionLive c.agreed (entries evs) c.start.isReopened = true →
          (entries evs).any Entry.closeCall = true

/-- `HostCalls.HostSackedSkipOk`, with the places `sackRuns` that each row has for runs of reported text. -/
def HostSackedSkipOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (sackRuns : Nat → Nat) (log : List (CallsEv Message)) (cookies : Option Cookie.Tag) : Prop :=
  ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
    ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, SackedSkipOk (sackRuns (nameRow nm)) c.agreed (entries c.log)

/-- What `HostCalls.formWithResolution` allowed of a host with one configuration. -/
def Allowed (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
    (sackRuns : Nat → Nat) (cookies : Option Cookie.Tag) (settled : Nat → Nat → Prop) (log : List (CallsEv Message)) :
    Prop :=
  ((∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies ∧ TimerRunsWhileKept cs log) ∧
    (∃ st, owedState log = some st) ∧
    (∃ prs, pendingReports log = some prs) ∧
    NonDecreasing log ∧
    UnmatchedIcmpOk cfgOf secret tolPpm cfg log cookies ∧
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies ∧
    PathLimitOk cfgOf secret tolPpm cfg log cookies ∧
    HostReceiveRefusedOk log settled ∧
    ReleaseClosesOk cfgOf secret tolPpm cfg log cookies) ∧
  (∃ waits, ResolutionTrace (resolutions log) waits) ∧
  HostSackedSkipOk cfgOf secret tolPpm cfg sackRuns log cookies

end TcpLayerAcceptance.OneSize
