import RfcFormTcpCalls
import RfcFormTcpUniqOwnExt

/-! # The form reads the buffers of the connections in the log only

Two configurations that differ in the buffer of a connection the log does not name allow the same log. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message Secret : Type} {a b : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag}

/-- The configurations `a` and `b` are the same but for the buffers of connections that are not in `nms`. -/
structure SameFor (nms : List Nat) (a b : Secret → NamedConfig) : Prop where
  host : ∀ secret, (a secret).host = (b secret).host
  buffer : ∀ nm ∈ nms, ∀ secret, (a secret).buffer nm = (b secret).buffer nm

namespace SameFor

theorem refl {nms : List Nat} : SameFor nms a a := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem symm {nms : List Nat} (same : SameFor nms a b) : SameFor nms b a :=
  ⟨fun secret => (same.host secret).symm, fun nm named secret => (same.buffer nm named secret).symm⟩

theorem own {nms : List Nat} (same : SameFor nms a b) {nm : Nat} (named : nm ∈ nms) :
    ownConfig a nm = ownConfig b nm := by
  funext secret
  simp only [ownConfig, NamedConfig.of, same.host secret, same.buffer nm named secret]

theorem mono {nms fewer : List Nat} (same : SameFor nms a b) (sub : ∀ nm ∈ fewer, nm ∈ nms) : SameFor fewer a b :=
  ⟨same.host, fun nm named => same.buffer nm (sub nm named)⟩

theorem take {log : List (CallsEv Message)} (same : SameFor (names (toHostLog log)) a b) (i : Nat) :
    SameFor (names (toHostLog (log.take i))) a b :=
  same.mono fun nm named => by
    rw [← List.take_append_drop i log, toHostLog_append, Uniq.names_append]
    exact List.mem_append_left _ named

theorem reads {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} (same : SameFor (names log) a b)
    (read : HostReads a secret tolPpm cfg log cs cookies) : HostReads b secret tolPpm cfg log cs cookies :=
  ⟨fun nm named => same.own named ▸ read.1 nm named, same.host secret ▸ read.2⟩

variable {log : List (CallsEv Message)}

theorem unmatchedIcmp (same : SameFor (names (toHostLog log)) a b)
    (ok : UnmatchedIcmpOk a secret tolPpm cfg log cookies) : UnmatchedIcmpOk b secret tolPpm cfg log cookies :=
  fun i t e found tcp p quoted cs read => ok i t e found tcp p quoted cs ((same.take i).symm.reads read)

theorem challengeThrottle (same : SameFor (names (toHostLog log)) a b)
    (ok : HostChallengeThrottleOk a secret tolPpm cfg log cookies) :
    HostChallengeThrottleOk b secret tolPpm cfg log cookies := by
  intro cs read i nm x r m found is throttled
  obtain ⟨n, ms, limit, enough⟩ := ok cs (same.symm.reads read) i nm x r m found is throttled
  refine ⟨n, ms, same.host secret ▸ limit, enough.trans_eq (congrArg List.length (List.filter_congr fun j _ => ?_))⟩
  cases at_ : (toHostLog log)[j]? with
  | none => rfl
  | some e =>
    cases e with
    | conn n' x' =>
      have own := congrFun (same.own (mem_names_of_conn_mem (List.mem_of_getElem? at_))) secret
      dsimp only [ownConfig] at own
      simp only [hostChallengeAt, own]
    | _ => rfl

theorem pathLimit (same : SameFor (names (toHostLog log)) a b)
    (ok : PathLimitOk a secret tolPpm cfg log cookies) : PathLimitOk b secret tolPpm cfg log cookies := by
  intro i x found cs read
  have starts (nm : Nat) (v : IpVersion) : (((a secret).of nm).pathVersion v).initialPathLimit =
      (((b secret).of nm).pathVersion v).initialPathLimit := by
    cases v <;> simp only [LocalConfig.pathVersion, NamedConfig.of, same.host secret]
    split <;> rfl
  have lowers (pre : List (HostEv Message)) : lowersPath (a secret) cs pre = lowersPath (b secret) cs pre := by
    funext nm pair limit
    unfold lowersPath
    cases current (cs nm) (subLog nm pre).length with
    | none => rfl
    | some found => exact decide_eq_decide.mpr (by simp only [TcpProtoSpec.pathLimit, starts])
  have old := ok i x found cs ((same.take i).symm.reads read)
  unfold sizeRefusalOk at old ⊢
  rwa [lowers] at old

theorem releaseCloses (same : SameFor (names (toHostLog log)) a b)
    (ok : ReleaseClosesOk a secret tolPpm cfg log cookies) : ReleaseClosesOk b secret tolPpm cfg log cookies :=
  fun i e t nm x found alone release cs read =>
    ok i e t nm x found alone release cs ((same.take i).symm.reads read)

theorem sackedSkip {runs runs' : Nat → Nat} (same : SameFor (names (toHostLog log)) a b)
    (sameRuns : ∀ nm ∈ names (toHostLog log), runs nm = runs' nm)
    (ok : HostSackedSkipOk a secret tolPpm cfg runs log cookies) :
    HostSackedSkipOk b secret tolPpm cfg runs' log cookies :=
  fun cs read nm named c member => sameRuns nm named ▸ ok cs (same.symm.reads read) nm named c member

variable {runs runs' : Nat → Nat} {settled : Nat → Nat → Prop}

theorem formAllowed (same : SameFor (names (toHostLog log)) a b)
    (ok : (form Message a secret tolPpm cfg cookies settled).Allowed log) :
    (form Message b secret tolPpm cfg cookies settled).Allowed log := by
  obtain ⟨⟨cs, read, timers⟩, owed, reports, timed, icmp, throttle, path, refused, closes⟩ := ok
  exact ⟨⟨cs, same.reads read, timers⟩, owed, reports, timed, same.unmatchedIcmp icmp, same.challengeThrottle throttle,
    same.pathLimit path, refused, same.releaseCloses closes⟩

theorem allowed (same : SameFor (names (toHostLog log)) a b)
    (sameRuns : ∀ nm ∈ names (toHostLog log), runs nm = runs' nm)
    (ok : (formWithResolution Message a secret tolPpm cfg runs cookies settled).Allowed log) :
    (formWithResolution Message b secret tolPpm cfg runs' cookies settled).Allowed log :=
  ⟨same.formAllowed ok.1, ok.2.1, same.sackedSkip sameRuns ok.2.2⟩

end SameFor

end TcpProtoSpec.HostCalls
