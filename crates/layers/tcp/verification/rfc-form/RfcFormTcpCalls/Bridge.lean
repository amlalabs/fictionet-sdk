import RfcFormTcpCalls.AtEach
import RfcFormTcpHost.Facts4
import RfcFormTcp.Theorems

open Machines

namespace TcpProtoSpec
namespace HostCalls

open HostForm

variable {Message : Type}

theorem owedFrom_append (st : OwedState) (l₁ l₂ : List (CallsEv Message)) :
    owedFrom st (l₁ ++ l₂) = (owedFrom st l₁).bind (fun st' => owedFrom st' l₂) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, owedFrom]
    cases hs : owedStep st e with
    | none => rfl
    | some st' => exact ih st'

theorem owedState_append (l suffix : List (CallsEv Message)) :
    owedState (l ++ suffix) = (owedState l).bind (fun st => owedFrom st suffix) :=
  owedFrom_append OwedState.empty l suffix

theorem pendingReportsFrom_append (prs : List (Nat × Report)) (l₁ l₂ : List (CallsEv Message)) :
    pendingReportsFrom prs (l₁ ++ l₂) =
      (pendingReportsFrom prs l₁).bind (fun prs' => pendingReportsFrom prs' l₂) := by
  induction l₁ generalizing prs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, pendingReportsFrom]
    cases hs : reportsStep prs e with
    | none => rfl
    | some prs' => exact ih prs'

theorem pendingReports_append (l suffix : List (CallsEv Message)) :
    pendingReports (l ++ suffix) =
      (pendingReports l).bind (fun prs => pendingReportsFrom prs suffix) :=
  pendingReportsFrom_append [] l suffix

theorem unmatchedIcmpOk_append {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ x ∈ d, ∀ t e, x ≠ .unmatchedIcmp t e) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg (l ++ d) cookies := by
  intro i t e hi hp p hq cs hr
  by_cases hlt : i < l.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i t e hi hp p hq cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    exact absurd rfl (hd _ (List.mem_of_getElem? hi) t e)

/-- A log with no `unmatchedIcmp` event meets `UnmatchedIcmpOk`. -/
theorem unmatchedIcmpOk_of_none {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (hd : ∀ x ∈ d, ∀ t e, x ≠ .unmatchedIcmp t e) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg d cookies := by
  have h := unmatchedIcmpOk_append (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
    (cfg := cfg) (l := []) (cookies := cookies) (fun i _ _ h => by simp at h) hd
  simpa using h

/-- RFC 9293 §3.9.2.2 (MUST-54), positive: before any connection record
exists no TCB holds any 4-tuple, so the host may set an ICMP error aside. -/
theorem rfc9293_3_9_2_2_unmatched_before_any_record {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag} (t : Nat) (e : IcmpError Message) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg [.unmatchedIcmp t e] cookies := by
  intro i t' e' hi _ p _ cs _
  match i with
  | 0 => simp [toHostLog, held, names]
  | i + 1 => simp at hi

/-- RFC 9293 §3.9.2.2 (MUST-54), negative: an ICMP error quoting a TCP
packet of a 4-tuple a TCB holds may not be set aside as unmatched; it must
go to that connection ("directing it to the connection that created the
error"). -/
theorem rfc9293_3_9_2_2_unmatched_with_tcb_rejected {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    (pre : List (CallsEv Message)) (cs : Nat → List (Inc Message)) (t : Nat)
    (e : IcmpError Message) (p : Lookup.Pair Address)
    (hr : HostReads cfgOf secret tolPpm cfg (toHostLog pre) cs cookies)
    (hp : p ∈ (held cs (toHostLog pre)).tcbs) (h6 : e.protocol = 6)
    (hq : icmpQuotedPair e = some p) :
    ¬ UnmatchedIcmpOk cfgOf secret tolPpm cfg (pre ++ [.unmatchedIcmp t e]) cookies := by
  intro h
  have hi : (pre ++ [CallsEv.unmatchedIcmp t e])[pre.length]? = some (.unmatchedIcmp t e) := by
    simp
  have htake : (pre ++ [CallsEv.unmatchedIcmp t e]).take pre.length = pre := by simp
  have := h pre.length t e hi h6 p hq cs (by rw [htake]; exact hr)
  rw [htake] at this
  exact this hp

/-- A log whose host events withhold no challenge ACK for the host's limit
meets `HostChallengeThrottleOk`. -/
theorem hostChallengeThrottleOk_of_none {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (CallsEv Message)}
    (h : ∀ (i nm : Nat) (x : Tagged Message) (r : Rx) (m : RecvMore),
      (toHostLog log)[i]? = some (HostEv.conn nm x) → x.ev = Ev.entry (Entry.received r m) →
      r.d.hostThrottled = false) {cookies : Option Cookie.Tag} :
    HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies := by
  intro _ _ i nm x r m hi hx hth
  rw [h i nm x r m hi hx] at hth
  cases hth

/-- RFC 5961 §7, the weaker direction closed at the
host: when, under a reading of the log, fewer than the host's limit of
challenge ACKs went out on all its connections within the interval, an
arrival withheld for the host's limit is rejected ("TCP MUST send an
acknowledgment", RFC 5961 §3.2 step 3). -/
theorem coldaudit_row7_host_withheld_below_host_count_rejected {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    (log : List (CallsEv Message)) (cs : Nat → List (Inc Message))
    (hr : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (i nm : Nat) (x : Tagged Message) (r : Rx) (m : RecvMore)
    (hi : (toHostLog log)[i]? = some (HostEv.conn nm x)) (hx : x.ev = Ev.entry (Entry.received r m))
    (hth : r.d.hostThrottled = true) (n ms : Nat)
    (hlim : (cfgOf secret).host.hostChallengeLimit = some (n, ms))
    (hfew : ((List.range i).filter fun j =>
        match (toHostLog log)[j]? with
        | some e =>
          match hostChallengeAt (cfgOf secret) cs ((toHostLog log).take j) e with
          | some ty => decide (r.t < ty + ms)
          | none => false
        | none => false).length < n) :
    ¬ HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies := by
  intro h
  obtain ⟨n', ms', hlim', hcount⟩ := h cs hr i nm x r m hi hx hth
  rw [hlim] at hlim'
  cases hlim'
  exact Nat.not_le_of_lt hfew hcount

/-- RFC 5961 §7: with no host-wide limit configured, no arrival may be
withheld for one, whatever the log. -/
theorem rfc5961_7_no_host_limit_no_host_withholding {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    (log : List (CallsEv Message)) (cs : Nat → List (Inc Message))
    (hr : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (i nm : Nat) (x : Tagged Message) (r : Rx) (m : RecvMore)
    (hi : (toHostLog log)[i]? = some (HostEv.conn nm x)) (hx : x.ev = Ev.entry (Entry.received r m))
    (hth : r.d.hostThrottled = true) (hnone : (cfgOf secret).host.hostChallengeLimit = none) :
    ¬ HostChallengeThrottleOk cfgOf secret tolPpm cfg log cookies := by
  intro h
  obtain ⟨n', ms', hlim', -⟩ := h cs hr i nm x r m hi hx hth
  rw [hnone] at hlim'
  cases hlim'

/-- An event that `sizeRefusalOk` allows after every log: no size refusal of a connection segment, and
no refused segment that is kept unsent. -/
def CallsEv.sizeQuiet : CallsEv Message → Bool
  | .pathLimited .. => false
  | .unsentSeg _ _ _ _ (.tooLarge _) _ => false
  | .unsentSeg _ _ _ _ _ lost => lost
  | _ => true

/-- Nor is it a refused segment that is kept. -/
theorem CallsEv.not_kept_of_quiet {e : CallsEv Message} (quiet : e.sizeQuiet = true) (nm : Nat)
    (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore) (reason : IpRefusal) :
    e ≠ .unsentSeg nm pair tx more reason false := by
  rintro rfl
  cases reason <;> cases quiet

theorem quiet_keeps_none {d : List (CallsEv Message)} (quiet : ∀ e ∈ d, e.sizeQuiet = true) (nm : Nat)
    (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore) (reason : IpRefusal) :
    .unsentSeg nm pair tx more reason false ∉ d :=
  fun inside => CallsEv.not_kept_of_quiet (quiet _ inside) _ _ _ _ _ rfl

/-- An event that takes nothing from below is no size refusal. -/
theorem CallsEv.sizeQuiet_of_below_nil {e : CallsEv Message} (h : CallsEv.below e = []) :
    e.sizeQuiet = true := by
  cases e with
  | pathLimited => simp [CallsEv.below] at h
  | unsentSeg _ _ _ _ reason _ => cases reason <;> simp [CallsEv.below, IpRefusal.below] at h
  | _ => rfl

theorem sizeRefusalOk_of_quiet {config : HostForm.NamedConfig} {cs : Nat → List (Inc Message)}
    {pre : List (HostEv Message)} {x : CallsEv Message} (hx : x.sizeQuiet = true) :
    sizeRefusalOk config cs pre x := by
  cases x with
  | pathLimited => simp [CallsEv.sizeQuiet] at hx
  | unsentSeg _ _ _ _ reason lost =>
    cases lost <;> rcases reason with (_ | _ | _ | _) | _ | _ <;> simp_all [CallsEv.sizeQuiet, sizeRefusalOk]
  | _ => trivial

/-- What `PathLimitOk` asks of one event. -/
theorem pathLimitOk_iff {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {l : List (CallsEv Message)} {cookies : Option Cookie.Tag} :
    PathLimitOk cfgOf secret tolPpm cfg l cookies ↔
      AtEach (fun pre x => ∀ cs, HostReads cfgOf secret tolPpm cfg pre cs cookies →
        sizeRefusalOk (cfgOf secret) cs pre x) l :=
  Iff.rfl

/-- `PathLimitOk` extends by events each of which is a lawful size refusal
under every reading of every log before it. -/
theorem pathLimitOk_append_sized {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ x ∈ d, ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk (cfgOf secret) cs pre x) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies :=
  pathLimitOk_iff.mpr ((pathLimitOk_iff.mp h).append fun x inside pre cs _ => hd x inside cs pre)

theorem pathLimitOk_append {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ x ∈ d, x.sizeQuiet = true) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies :=
  pathLimitOk_append_sized h fun x hx _ _ => sizeRefusalOk_of_quiet (hd x hx)

/-- A call event that is no RECEIVE the host refused by itself. -/
def CallsEv.receiveQuiet : CallsEv Message → Bool
  | .hostRefused _ (.call _ .receive) _ => false
  | _ => true

/-- `HostReceiveRefusedOk` holds on when what is added refuses no RECEIVE. -/
theorem hostReceiveRefusedOk_append {l d : List (CallsEv Message)}
    {settled : Nat → Nat → Prop}
    (h : HostReceiveRefusedOk l settled)
    (hd : ∀ x ∈ d, x.receiveQuiet = true) :
    HostReceiveRefusedOk (l ++ d) settled := by
  intro i t nm why hi
  by_cases hlt : i < l.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact h i t nm why hi
  · rw [List.getElem?_append_right (by omega)] at hi
    cases hd _ (List.mem_of_getElem? hi)

/-- `HostReceiveRefusedOk` of a log holds of each prefix. -/
theorem hostReceiveRefusedOk_prefix {l d : List (CallsEv Message)}
    {settled : Nat → Nat → Prop}
    (h : HostReceiveRefusedOk (l ++ d) settled) :
    HostReceiveRefusedOk l settled := by
  intro i t nm why hi
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  have := h i t nm why (by rw [List.getElem?_append_left hlt]; exact hi)
  rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this

/-- With every name settled, a RECEIVE the host refuses is told that the connection does not exist. -/
theorem hostReceiveRefusedOk_iff {l : List (CallsEv Message)} :
    HostReceiveRefusedOk l (fun _ _ => True) ↔ AtEach (fun _ e =>
      ∀ t nm why, e = .hostRefused t (.call nm .receive) why → why = .connectionDoesNotExist) l :=
  ⟨fun h i _ found t nm why is => (h i t nm why (is ▸ found)).1,
    fun h i t nm why found => ⟨h i _ found t nm why rfl, .inl trivial⟩⟩

theorem hostReceiveRefusedOk_nil {settled : Nat → Nat → Prop} :
    HostReceiveRefusedOk (Message := Message) [] settled :=
  fun i _ _ _ hi => by simp at hi

theorem releaseClosesOk_iff {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Message)} {cookies : Option Cookie.Tag} :
    ReleaseClosesOk cfgOf secret tolPpm cfg l cookies ↔ AtEach (fun before e =>
      ∀ t nm x, toHostLog [e] = [.conn nm x] → x.ev = .entry (.user t .release) →
        ∀ cs, HostReads cfgOf secret tolPpm cfg before cs cookies →
          ∀ c evs, current (cs nm) (subLog nm before).length = some (c, evs) →
            connectionLive c.agreed (entries evs) c.start.isReopened = true →
              (entries evs).any Entry.closeCall = true) l :=
  ⟨fun h i e hi t nm x => h i e t nm x hi, fun h i e t nm x hi => h i e hi t nm x⟩

theorem releaseClosesOk_nil {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} :
    ReleaseClosesOk (Message := Message) cfgOf secret tolPpm cfg [] cookies :=
  fun _ _ _ _ _ h => by simp at h

/-- `ReleaseClosesOk` holds on when what is added puts no RELEASE
without its CLOSE in the host log. -/
theorem releaseClosesOk_append {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {l d : List (CallsEv Message)}
    (h : ReleaseClosesOk cfgOf secret tolPpm cfg l cookies)
    (hd : ∀ e ∈ d, ∀ t nm x, toHostLog [e] = [.conn nm x] → x.ev ≠ .entry (.user t .release)) :
    ReleaseClosesOk cfgOf secret tolPpm cfg (l ++ d) cookies :=
  releaseClosesOk_iff.mpr ((releaseClosesOk_iff.mp h).append fun e he _ t nm x alone release =>
    (hd e he t nm x alone release).elim)

/-- An event with nothing for the program above holds no RELEASE. -/
theorem CallsEv.no_release_of_above_nil {e : CallsEv Message} (own : CallsEv.above e = []) {t nm : Nat}
    {x : Tagged Message} (alone : toHostLog [e] = [.conn nm x]) : x.ev ≠ .entry (.user t .release) := by
  intro release
  obtain ⟨_, _, _⟩ := x
  cases release
  cases e with
  | unsentSeg _ _ _ _ _ lost => cases lost <;> simp [toHostLog] at alone
  | _ => simp_all [toHostLog, CallsEv.above, HostEv.above, Tagged.above, Ev.above]

/-- `PathLimitOk` of a log holds of each prefix. -/
theorem pathLimitOk_prefix {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies) :
    PathLimitOk cfgOf secret tolPpm cfg l cookies :=
  pathLimitOk_iff.mpr (pathLimitOk_iff.mp h).of_prefix

/-- `sizeRefusalOk` reads the log before the event only record by record. -/
theorem sizeRefusalOk_congr {config : HostForm.NamedConfig} {cs : Nat → List (Inc Message)}
    {p q : List (HostEv Message)} {x : CallsEv Message} (h : ∀ nm, subLog nm p = subLog nm q) :
    sizeRefusalOk config cs p x ↔ sizeRefusalOk config cs q x := by
  unfold sizeRefusalOk
  simp only [lowersPath, h]

/-- An event whose one host event is not a connection's is no size refusal. -/
theorem CallsEv.sizeQuiet_of_hostLog_nonConn {e : CallsEv Message} {he : HostEv Message}
    (h : toHostLog [e] = [he]) (hnc : ∀ nm x, he ≠ .conn nm x) : e.sizeQuiet = true := by
  cases e with
  | pathLimited _ _ _ _ _ _ lost =>
    exfalso
    cases lost <;> simp [toHostLog] at h
  | unsentSeg _ _ _ _ _ lost =>
    exfalso
    cases lost <;> simp [toHostLog] at h
    exact hnc _ _ h.symm
  | _ => rfl

/-- `PathLimitOk` holds without an event that has no host event, whatever the event is. -/
theorem pathLimitOk_drop_hostless {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l m : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    {e : CallsEv Message} (hostless : toHostLog [e] = [])
    (h : PathLimitOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ m) cookies :=
  pathLimitOk_iff.mpr ((pathLimitOk_iff.mp h).drop_hostless hostless)

/-- `PathLimitOk` holds across an event with no host event that is no size refusal. -/
theorem pathLimitOk_insert_hostless {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l m : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    {e : CallsEv Message} (hostless : toHostLog [e] = []) (sized : e.sizeQuiet = true := by rfl) :
    PathLimitOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies ↔
      PathLimitOk cfgOf secret tolPpm cfg (l ++ m) cookies := by
  rw [pathLimitOk_iff, pathLimitOk_iff]
  exact ⟨.drop_hostless hostless, .insert_hostless hostless fun _ _ _ => sizeRefusalOk_of_quiet sized⟩

/-- Each event of `d` is no size refusal, for a concrete `d`. -/
macro "size_quiet" : tactic =>
  `(tactic| first
    | (simp (config := { zetaDelta := true, decide := true })
        [CallsEv.sizeQuiet, apply_ite CallsEv.sizeQuiet]; done)
    | (intro x hx; cases x <;> first | rfl | (simp_all [CallsEv.sizeQuiet]; done) |
        (rename_i reason _; cases reason <;> first | rfl | (simp_all [CallsEv.sizeQuiet]; done))))

/-- Events none of which is a size refusal are lawful under every reading. -/
theorem sized_of_quiet {config : HostForm.NamedConfig} {es : List (CallsEv Message)}
    (h : ∀ e ∈ es, e.sizeQuiet = true) :
    ∀ e ∈ es, ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk config cs pre e :=
  fun e he _ _ => sizeRefusalOk_of_quiet (h e he)

macro "size_ok" : tactic => `(tactic| (apply sized_of_quiet; size_quiet))

/-- A log with no size refusal meets `PathLimitOk`. -/
theorem pathLimitOk_of_quiet {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {d : List (CallsEv Message)} {cookies : Option Cookie.Tag}
    (hd : ∀ x ∈ d, x.sizeQuiet = true) :
    PathLimitOk cfgOf secret tolPpm cfg d cookies := by
  have h := pathLimitOk_append (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
    (cfg := cfg) (l := []) (cookies := cookies) (fun i _ h => by simp at h) hd
  simpa using h

/-! ## Bridge theorems back to `HostForm.form` -/

section Bridge

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

variable {settled : Nat → Nat → Prop}

theorem controlOnly_of_listenSynNeedsReset {cookies : Option Cookie.Tag} {log : List (CallsEv Message)}
    {cs : Nat → List (Inc Message)} {src dst : Address} {input : SegmentIn}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (needsReset : listenSynNeedsReset (cfgOf secret).host.mmsSAtOpen cs (toHostLog log) src dst input) :
    MayOweReset cfgOf secret tolPpm cfg cookies log (.host (.segment src dst input)) :=
  ⟨cs, reads, Or.inr (Or.inl (Or.inr (Or.inl needsReset)))⟩

theorem controlOnly_of_synSentSynNeedsReset {cookies : Option Cookie.Tag} {log : List (CallsEv Message)}
    {cs : Nat → List (Inc Message)} {src dst : Address} {input : SegmentIn}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (needsReset : synSentSynNeedsReset (cfgOf secret).host.mmsSAtOpen cs (toHostLog log) src dst input) :
    MayOweReset cfgOf secret tolPpm cfg cookies log (.host (.segment src dst input)) :=
  ⟨cs, reads, Or.inr (Or.inl (Or.inr (Or.inr needsReset)))⟩

/-- The host's own events keep no refused segment: IP refuses it from below. -/
theorem own_keeps_none {cookies : Option Cookie.Tag} {d : List (CallsEv Message)}
    (own : ∀ e ∈ d, (form Message cfgOf secret tolPpm cfg cookies settled).Own e) (nm : Nat)
    (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore) (reason : IpRefusal) :
    .unsentSeg nm pair tx more reason false ∉ d :=
  quiet_keeps_none (fun e inside => CallsEv.sizeQuiet_of_below_nil (own e inside).1) nm pair tx more reason

/-- Every `Allowed` log of `HostCalls.form` projects directly to an `Allowed`
log of `HostForm.form`. -/
theorem calls_allowed_projects_to_hostForm {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Allowed log) :
    (HostForm.form Message cfgOf secret tolPpm cfg).Allowed (toHostLog log) :=
  let ⟨⟨cs, reads, _⟩, _⟩ := h
  ⟨cs, reads⟩

private theorem incFinishedCalls_to_hostForm {cfgOf : Secret → LocalConfig} {log : List (CallsEv Message)} {nm : Nat}
    {c : Inc Message} {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hnodef : ∀ t, CallsEv.deferred t nm ∉ log)
    (hfin : IncFinishedCalls cfgOf secret tolPpm cfg log nm c staleOffer handedOff) :
    Inc.Finished cfgOf secret tolPpm cfg c staleOffer handedOff := by
  obtain ⟨net, hnet, hunt, hack, howed, hpab, hfinAck, htw, hnop, hcl, hab, hret, hprobe, hact⟩ := hfin
  have hack' : AckDeadlinesOk c.agreed c.proto := by
    intro i j r hij hri hneeds hge
    rcases hack i j r hij hri hneeds hge with h | ⟨t_def, hmem, -⟩
    · exact h
    · exact absurd hmem (hnodef t_def)
  have htrace : EndpointTrace cfgOf secret net tolPpm cfg c.agreed (entries c.log)
      c.start.isReopened staleOffer handedOff (c.own.any Ev.isRebuilt) :=
    (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg c.agreed
      (entries c.log) c.start.isReopened staleOffer handedOff (c.own.any Ev.isRebuilt)).mpr
      ⟨hunt, hack'⟩
  have hvalid : ValidTrace cfgOf secret net tolPpm c.agreed c.proto := htrace.2.2.2.2.1
  have hfinAck' : ∀ i r, c.proto[i]? = some (.received r) →
      needsAck c.agreed (c.proto.take i) r = true →
      (∃ k t, i < k ∧ c.proto[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx c.agreed (c.proto.take i) r t = true) ∨
      (∃ k e, i < k ∧ c.proto[k]? = some e ∧ e.time < r.t + ackDelayMs ∧
        ended (c.proto.take (k + 1)) = true) := by
    intro i r hri hneeds
    rcases hfinAck i r hri hneeds with ⟨k, t, hik, htk, htime, hacks⟩ | ⟨k, e, hik, hek, htime, hend⟩
    · rcases htime with hlt | ⟨t_def, hmem, -⟩
      · exact Or.inl ⟨k, t, hik, htk, hlt, hacks⟩
      · exact absurd hmem (hnodef t_def)
    · rcases htime with hlt | ⟨t_def, hmem, -⟩
      · exact Or.inr ⟨k, e, hik, hek, hlt, hend⟩
      · exact absurd hmem (hnodef t_def)
  exact ⟨net, hnet, htrace, ⟨hvalid, howed, hpab, hfinAck', htw⟩, hnop, hcl, hab, hret, hprobe, hact⟩

private theorem incFinished_to_calls {cfgOf : Secret → LocalConfig} {log : List (CallsEv Message)} {nm : Nat}
    {c : Inc Message} {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hfin : Inc.Finished cfgOf secret tolPpm cfg c staleOffer handedOff) :
    IncFinishedCalls cfgOf secret tolPpm cfg log nm c staleOffer handedOff := by
  obtain ⟨net, hnet, htrace, ⟨hvalid, howed, hpab, hfinAck, htw⟩, hnop, hcl, hab, hret, hprobe, hact⟩ := hfin
  obtain ⟨hunt, hack⟩ :=
    (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg c.agreed
      (entries c.log) c.start.isReopened staleOffer handedOff (c.own.any Ev.isRebuilt)).mp htrace
  refine ⟨net, hnet, hunt, fun i j r hij hri hneeds hge => Or.inl (hack i j r hij hri hneeds hge),
    howed, hpab, ?_, htw, hnop, hcl, hab, hret, hprobe, hact⟩
  intro i r hri hneeds
  rcases hfinAck i r hri hneeds with ⟨k, t, hik, htk, hlt, hacks⟩ | ⟨k, e, hik, hek, hlt, hend⟩
  · exact Or.inl ⟨k, t, hik, htk, Or.inl hlt, hacks⟩
  · exact Or.inr ⟨k, e, hik, hek, Or.inl hlt, hend⟩

/-- Every deferral-free `Finished` log of `HostCalls.form` projects directly to
a `Finished` log of `HostForm.form` with all owed resets and pending reports
drained. -/
theorem calls_finished_no_defer_projects_to_hostForm {log : List (CallsEv Message)}
    (hnodef : ∀ t nm, CallsEv.deferred t nm ∉ log)
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (HostForm.form Message cfgOf secret tolPpm cfg).Finished (toHostLog log) ∧
      owedState log = some OwedState.empty ∧
      pendingReports log = some [] := by
  obtain ⟨⟨cs, hreads, -, hack, hlive⟩, howed, hprs, -, -, -⟩ := h
  refine ⟨⟨cs, hreads, ?_, ?_⟩, howed, hprs⟩
  · intro nm hnm c hc i j r hij hri hneeds hge
    rcases hack nm hnm c hc i j r hij hri hneeds hge with ok | ⟨t_def, hmem, -⟩
    · exact ok
    · exact absurd hmem (hnodef t_def nm)
  · intro nm hnm
    have hmap : ∀ l : List (Inc Message),
        IncLive (fun c => IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg log nm c
          (hostStaleOffer (toHostLog log) cs nm c) (hostHandedOff (toHostLog log) cs nm c)) l →
        IncLive (fun c => Inc.Finished (ownConfig cfgOf nm) secret tolPpm cfg c
          (hostStaleOffer (toHostLog log) cs nm c) (hostHandedOff (toHostLog log) cs nm c)) l := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons c rest ih =>
        rintro ⟨hc, hrest⟩
        exact ⟨fun hns => incFinishedCalls_to_hostForm (fun t => hnodef t nm) (hc hns), ih hrest⟩
    exact hmap (cs nm) (hlive nm hnm)

/-- Every `Finished` log of `HostCalls.form` is `Allowed`. -/
theorem form_finished_allowed {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (form Message cfgOf secret tolPpm cfg).Allowed log := by
  obtain ⟨⟨cs, hreads, timers, -, -⟩, howed, hprs, hnd, hicmp, hch⟩ := h
  exact ⟨⟨cs, hreads, timers⟩, ⟨OwedState.empty, howed⟩, ⟨[], hprs⟩, hnd, hicmp, hch⟩

/-- A log whose pending reset state steps through has every `droppedReply` at
the clock's ceiling `2^64 - 2`. -/
theorem owedFrom_droppedReply_at_ceiling {st st' : OwedState} {log : List (CallsEv Message)}
    (h : owedFrom st log = some st') {t : Nat} (hm : CallsEv.droppedReply t ∈ log) :
    t = 18446744073709551614 := by
  induction log generalizing st with
  | nil => cases hm
  | cons e rest ih =>
    simp only [owedFrom] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · by_contra hne
      simp [owedStep, hne] at h
    · cases hs : owedStep st e with
      | none => simp [hs] at h
      | some st1 => rw [hs] at h; exact ih h hm'

/-- Every `Allowed` log drops a queued reply only at the clock's ceiling:
`∀ t, CallsEv.droppedReply t ∈ log → t = 2^64 - 2`. -/
theorem allowed_droppedReply_at_ceiling {cookies : Option Cookie.Tag} {log : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg cookies settled).Allowed log) :
    ∀ t, CallsEv.droppedReply t ∈ log → t = 18446744073709551614 := by
  obtain ⟨-, ⟨st, hst⟩, -⟩ := h
  intro t hm
  exact owedFrom_droppedReply_at_ceiling hst hm

/-- The empty log is `Allowed`. -/
theorem form_allowed_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies settled).Allowed [] :=
  let ⟨cs, reads⟩ := HostForm.form_allowed_nil
  ⟨⟨cs, reads, .nil⟩, ⟨OwedState.empty, rfl⟩, ⟨[], rfl⟩, List.Pairwise.nil,
    fun i _ _ h => by simp at h, fun _ _ i _ _ _ _ h => by simp [toHostLog] at h,
    pathLimitOk_of_quiet (by simp), hostReceiveRefusedOk_nil, releaseClosesOk_nil⟩

/-- The empty log is `Finished`. -/
theorem form_finished_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies settled).Finished [] := by
  obtain ⟨cs, hreads, -, -⟩ := (HostForm.form_finished_nil :
    (HostForm.form Message cfgOf secret tolPpm cfg cookies).Finished [])
  exact ⟨⟨cs, hreads, .nil, fun _ hm => by simp [toHostLog, names] at hm,
    fun _ hm => by simp [toHostLog, names] at hm⟩, rfl, rfl, List.Pairwise.nil,
    fun i _ _ h => by simp at h, fun _ _ i _ _ _ _ h => by simp [toHostLog] at h,
    pathLimitOk_of_quiet (by simp), hostReceiveRefusedOk_nil, releaseClosesOk_nil⟩

/-- The empty log is `Recoverable` from time 0, matching
`Machines.Calls.OnTimeAt.start`. -/
theorem tcp_recoverable_empty {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies settled).Recoverable [] 0 := by
  refine ⟨[], ?_, ?_, form_finished_nil⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Draining a list of queued resets in `OwedState.replies` via `Own` events. -/
def drainReplies (t : Nat) (q : List QueuedReply) : List (CallsEv Message) :=
  q.map fun
    | .reply a diffserv r bs => .sendReply t a diffserv r bs
    | .conn src dst tx more => .sendConnReply t src dst tx more

/-- Draining per-row abort resets in `OwedState.aborts` (each flushed then sent)
via `Own` events. -/
def drainAborts (t : Nat) : List (Nat × QueuedReply) → List (CallsEv Message)
  | [] => []
  | (nm, item) :: rest =>
    let sendEv := match item with
      | .reply a diffserv r bs => CallsEv.sendReply t a diffserv r bs
      | .conn src dst tx more => CallsEv.sendConnReply t src dst tx more
    .flushAbort t nm :: sendEv :: drainAborts t rest

/-- Draining pending upward reports via `pullReport` (`Own` events). -/
def drainReports (t : Nat) (prs : List (Nat × Report)) : List (CallsEv Message) :=
  prs.map fun (nm, r) => .pullReport t nm r

/-- Draining all owed resets (`replies` + `aborts`) and pending upward reports
at time `t`. -/
def drainAll (t : Nat) (st : OwedState) (prs : List (Nat × Report)) : List (CallsEv Message) :=
  drainReplies t st.replies ++ drainAborts t st.aborts ++ drainReports t prs

theorem drainReplies_toHostLog (t : Nat) (q : List QueuedReply) :
    toHostLog (drainReplies (Message := Message) t q) = [] := by
  induction q with
  | nil => rfl
  | cons x rest ih => cases x <;> exact ih

theorem drainAborts_toHostLog (t : Nat) (ab : List (Nat × QueuedReply)) :
    toHostLog (drainAborts (Message := Message) t ab) = [] := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    cases item <;> exact ih

theorem drainReports_toHostLog (t : Nat) (prs : List (Nat × Report)) :
    toHostLog (drainReports (Message := Message) t prs) = [] := by
  induction prs with
  | nil => rfl
  | cons p rest ih => exact ih

theorem drainAll_toHostLog (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    toHostLog (drainAll (Message := Message) t st prs) = [] := by
  unfold drainAll
  rw [toHostLog_append, toHostLog_append, drainReplies_toHostLog,
    drainAborts_toHostLog, drainReports_toHostLog]
  rfl

private theorem drainAborts_own (t : Nat) (ab : List (Nat × QueuedReply)) :
    ∀ e ∈ drainAborts (Message := Message) t ab,
      (form Message cfgOf secret tolPpm cfg).Own e := by
  induction ab with
  | nil => intro _ he; cases he
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    intro e he
    simp only [drainAborts, List.mem_cons] at he
    rcases he with rfl | rfl | hr
    · exact ⟨rfl, rfl⟩
    · cases item <;> exact ⟨rfl, rfl⟩
    · exact ih e hr

theorem drainAll_own (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    ∀ e ∈ drainAll (Message := Message) t st prs,
      (form Message cfgOf secret tolPpm cfg).Own e := by
  intro e he
  unfold drainAll at he
  rcases List.mem_append.mp he with h1 | h3
  · rcases List.mem_append.mp h1 with h1a | h1b
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1a
      cases x <;> exact ⟨rfl, rfl⟩
    · exact drainAborts_own t st.aborts e h1b
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h3
    exact ⟨rfl, rfl⟩

private theorem drainAborts_time (t : Nat) (ab : List (Nat × QueuedReply)) :
    ∀ e ∈ drainAborts (Message := Message) t ab, e.time = some t := by
  induction ab with
  | nil => intro _ he; cases he
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    intro e he
    simp only [drainAborts, List.mem_cons] at he
    rcases he with rfl | rfl | hr
    · rfl
    · cases item <;> rfl
    · exact ih e hr

theorem drainAll_time (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    ∀ e ∈ drainAll (Message := Message) t st prs, e.time = some t := by
  intro e he
  unfold drainAll at he
  rcases List.mem_append.mp he with h1 | h3
  · rcases List.mem_append.mp h1 with h1a | h1b
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1a
      cases x <;> rfl
    · exact drainAborts_time t st.aborts e h1b
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h3
    rfl

theorem drainReplies_owedFrom (t : Nat) (q : List QueuedReply) (ab : List (Nat × QueuedReply)) :
    owedFrom ⟨q, ab⟩ (drainReplies (Message := Message) t q) = some ⟨[], ab⟩ := by
  induction q with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [drainReplies, List.map_cons, owedFrom, owedStep, takeOldestTo, QueuedReply.way,
      and_self, ↓reduceIte] <;> exact ih

theorem drainAborts_owedFrom (t : Nat) (ab : List (Nat × QueuedReply)) :
    owedFrom ⟨[], ab⟩ (drainAborts (Message := Message) t ab) = some OwedState.empty := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    cases item <;>
      simp only [drainAborts, owedFrom, owedStep, takeOldestTo, QueuedReply.way, List.find?,
        beq_self_eq_true, ↓reduceIte, eraseFirstAbort, List.nil_append, and_self] <;>
      exact ih

theorem drainReports_owedFrom (t : Nat) (st : OwedState) (prs : List (Nat × Report)) :
    owedFrom st (drainReports (Message := Message) t prs) = some st := by
  induction prs with
  | nil => rfl
  | cons p rest ih => exact ih

theorem drainReplies_pendingReports (t : Nat) (q : List QueuedReply) (prs : List (Nat × Report)) :
    pendingReportsFrom prs (drainReplies (Message := Message) t q) = some prs := by
  induction q with
  | nil => rfl
  | cons x rest ih => cases x <;> exact ih

theorem drainAborts_pendingReports (t : Nat) (ab : List (Nat × QueuedReply)) (prs : List (Nat × Report)) :
    pendingReportsFrom prs (drainAborts (Message := Message) t ab) = some prs := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, item⟩
    cases item <;> exact ih

theorem drainReports_pendingReports (t : Nat) (prs : List (Nat × Report)) :
    pendingReportsFrom prs (drainReports (Message := Message) t prs) = some [] := by
  induction prs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨nm, r⟩
    simp only [drainReports, List.map_cons, pendingReportsFrom, reportsStep, removeReport,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact ih

theorem latest_ge_of_mem {l : List (CallsEv Message)} {e : CallsEv Message} {t : Nat}
    {cookies : Option Cookie.Tag} (he : e ∈ l) (ht : e.time = some t) :
    t ≤ (form Message cfgOf secret tolPpm cfg cookies settled).latest l := by
  induction l with
  | nil => cases he
  | cons x xs ih =>
    simp only [Rfc.latest, form]
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [ht]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- The latest time of a log does not depend on the cookie tag: the form
reads each event's own time. -/
theorem latest_any_tag {cookies : Option Cookie.Tag} (l : List (CallsEv Message)) :
    (form Message cfgOf secret tolPpm cfg cookies settled).latest l =
      (form Message cfgOf secret tolPpm cfg).latest l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [Rfc.latest] at ih ⊢
    rw [ih]
    rfl

theorem nonDecreasing_append_const {cookies : Option Cookie.Tag} {l extra : List (CallsEv Message)} {t : Nat}
    (hnd : NonDecreasing l)
    (ht : (form Message cfgOf secret tolPpm cfg cookies settled).latest l ≤ t)
    (hex : ∀ e ∈ extra, e.time = some t) :
    NonDecreasing (l ++ extra) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · induction extra with
    | nil => exact List.Pairwise.nil
    | cons x rest ih =>
      refine List.Pairwise.cons ?_ (ih (fun e he => hex e (List.mem_cons_of_mem _ he)))
      intro b hb ta tb hta htb
      have h1 := hex x List.mem_cons_self
      have h2 := hex b (List.mem_cons_of_mem _ hb)
      rw [h1] at hta; rw [h2] at htb
      cases hta; cases htb; exact Nat.le_refl _
  · intro a ha b hb ta tb hta htb
    have h2 := hex b hb
    rw [h2] at htb; cases htb
    exact Nat.le_trans (latest_ge_of_mem (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
      (cfg := cfg) ha hta) ht

/-- Whenever a reading finishes `toHostLog l` as `HostForm.form` asks and has the timer of each kept segment run,
`owedState l = some st`,
`pendingReports l = some prs`, and `NonDecreasing l`, the call-layer log `l` is
`Recoverable` from ANY time `t`: draining `st` and `prs` at `max t (latest l)`
finishes the log via `Own` events. -/
theorem recoverable_of_hostFinished {cookies : Option Cookie.Tag} {l : List (CallsEv Message)} {st : OwedState}
    {prs : List (Nat × Report)}
    (hfin : ∃ cs, HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies ∧ TimerRunsWhileKept cs l ∧
      (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
      ∀ nm ∈ names (toHostLog l), IncLive (fun c => Inc.Finished (ownConfig cfgOf nm) secret tolPpm cfg c
        (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c)) (cs nm))
    (hst : owedState l = some st) (hprs : pendingReports l = some prs)
    (hnd : NonDecreasing l) (hicmp : UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies)
    (hch : HostChallengeThrottleOk cfgOf secret tolPpm cfg l cookies)
    (hpath : PathLimitOk cfgOf secret tolPpm cfg l cookies)
    (hrecv : HostReceiveRefusedOk l settled)
    (hrel : ReleaseClosesOk cfgOf secret tolPpm cfg l cookies) (t : Nat) :
    (form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t := by
  let t' := max t ((form Message cfgOf secret tolPpm cfg cookies settled).latest l)
  let dr := drainAll (Message := Message) t' st prs
  refine ⟨dr, drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
    t' st prs, ?_, ?_⟩
  · intro e he ta hta
    change e.time = some ta at hta
    have hte : e.time = some t' := drainAll_time t' st prs e he
    rw [hte] at hta
    cases hta; exact Nat.le_max_left _ _
  have hlog_eq : toHostLog (l ++ dr) = toHostLog l := by
    rw [toHostLog_append, drainAll_toHostLog, List.append_nil]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨cs, hreads, timers, hack, hlive⟩ := hfin
      rw [hlog_eq]
      refine ⟨cs, hreads, timers.append (own_keeps_none (drainAll_own (cfgOf := cfgOf) (secret := secret)
        (tolPpm := tolPpm) (cfg := cfg) t' st prs)), ?_, ?_⟩
      · intro nm hnm c hc i j r hij hri hneeds hge
        exact Or.inl (hack nm hnm c hc i j r hij hri hneeds hge)
      · intro nm hnm
        have hmap : ∀ xs : List (Inc Message),
            IncLive (fun c => Inc.Finished (ownConfig cfgOf nm) secret tolPpm cfg c
              (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c)) xs →
            IncLive (fun c => IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ dr) nm c
              (hostStaleOffer (toHostLog l) cs nm c) (hostHandedOff (toHostLog l) cs nm c)) xs := by
          intro xs
          induction xs with
          | nil => intro _; trivial
          | cons c rest ih =>
            rintro ⟨hc, hrest⟩
            exact ⟨fun hns => incFinished_to_calls (hc hns), ih hrest⟩
        exact hmap (cs nm) (hlive nm hnm)
    · unfold owedState at hst ⊢
      rw [owedFrom_append, hst, Option.bind_some]
      unfold dr drainAll
      rw [owedFrom_append, owedFrom_append,
        drainReplies_owedFrom, Option.bind_some,
        drainAborts_owedFrom, Option.bind_some,
        drainReports_owedFrom]
    · unfold pendingReports at hprs ⊢
      rw [pendingReportsFrom_append, hprs, Option.bind_some]
      unfold dr drainAll
      rw [pendingReportsFrom_append, pendingReportsFrom_append,
        drainReplies_pendingReports, Option.bind_some,
        drainAborts_pendingReports, Option.bind_some,
        drainReports_pendingReports]
    · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) (t := t') hnd
        (show _ ≤ max t _ by rw [latest_any_tag (cookies := cookies)]; exact Nat.le_max_right _ _)
        (drainAll_time t' st prs)
    · refine unmatchedIcmpOk_append hicmp fun x hx t e hxe => ?_
      have hown := drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) t' st prs x hx
      subst hxe
      have hb := hown.1
      simp [form, CallsEv.below] at hb
    · unfold HostChallengeThrottleOk at hch ⊢
      rw [hlog_eq]
      exact hch
    · exact pathLimitOk_append hpath fun x hx => CallsEv.sizeQuiet_of_below_nil
        (drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg) t' st prs x hx).1
    · have own : ∀ x ∈ dr, x.above = [] := fun x hx =>
        (drainAll_own (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg) t' st prs x hx).2
      refine ⟨hostReceiveRefusedOk_append hrecv fun x hx => ?_,
        releaseClosesOk_append hrel fun x hx _ _ _ => CallsEv.no_release_of_above_nil (own x hx)⟩
      have hown := own x hx
      cases x <;> first | rfl | simp [CallsEv.above] at hown

end Bridge

end HostCalls
end TcpProtoSpec
